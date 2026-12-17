//! Symbolic Reverse-Mode (VJP) and Forward-Mode (JVP) Automatic Differentiation on
//! [`ComputeGraph`].
//!
//! Both [`differentiate_reverse`] and [`differentiate_forward`] operate purely on structured compute
//! nodes (`#![no_std]`, `#![forbid(unsafe_code)]`, explicit [`Alloc`]) and return a self-contained,
//! verified [`ComputeGraph`] with algebraic simplification (`0 * x -> 0`, `1 * x -> x`,
//! `x + 0 -> x`, `x - x -> 0`, scale constant folding).
//!
//! Because every differentiated graph is itself a valid [`ComputeGraph`], higher-order symbolic
//! differentiation (e.g. reverse-over-reverse 2nd derivatives and forward-over-reverse exact
//! Hessian-vector products) composes directly, evaluates via [`crate::eval::eval_f32`], and lowers
//! directly to Metal MSL / WGSL via [`crate::compute_gpu::emit_compute_msl`].

use core::fmt;

use crate::gpu::{
    BoundaryMode, ComputeGraph, ComputeGraphError, ComputeNode, ComputeNodeId, ComputeOp, ElemOp,
    MonoidOp, NumericPolicy, ScalarTy, Shape, VerifiedGraph,
};
use blaze_own::{Alloc, DropWith, LinearGuard};
use blaze_own::cap::{BTreeMap, Vec};

use crate::numeric::{u32_to_f32, u32_to_usize};

use crate::eval::{EvalError, EvalOutputs, eval_f32_verified};

/// Symbolic differentiation direction on [`ComputeGraph`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum DiffMode {
    /// Reverse-mode vector-Jacobian product (VJP): one backward pass yields gradients with respect
    /// to every primal input.
    Reverse,
    /// Forward-mode Jacobian-vector product (JVP): propagates symbolic tangents alongside primals.
    Forward,
}

/// Typed error returned by [`differentiate_reverse`] and [`differentiate_forward`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DiffError {
    /// Referenced output or dependency node is out of bounds or marked dead.
    InvalidNode,
    /// Encountered a non-differentiable operation (e.g. integer/bool cast or sparse worklist).
    NonDifferentiableOp,
    /// Shape mismatch detected while verifying or differentiating a graph.
    ShapeMismatch,
    /// Input graph has no live nodes or no registered outputs.
    EmptyGraph,
    /// Valid compute operation whose exact symbolic derivative requires an op not yet in `ComputeOp`.
    UnsupportedOp(&'static str),
}

impl fmt::Display for DiffError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            Self::InvalidNode => f.write_str("compute diff: invalid or dead node reference"),
            Self::NonDifferentiableOp => f.write_str("compute diff: non-differentiable operation"),
            Self::ShapeMismatch => f.write_str("compute diff: shape mismatch"),
            Self::EmptyGraph => f.write_str("compute diff: empty graph or no outputs"),
            Self::UnsupportedOp(msg) => write!(f, "compute diff: unsupported operation ({msg})"),
        }
    }
}

/// Controls how the upstream cotangent `d_out` is seeded in [`differentiate_reverse`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum CotangentSeed {
    /// Uniform unit cotangent (`d_out = 1.0` everywhere), computing `d/dx sum(out)` (or `d/dx out`
    /// for scalar outputs) with zero extra runtime cotangent inputs.
    Unit,
    /// Binds a dedicated runtime [`ComputeOp::Input`] slot for arbitrary cotangent vectors `v`
    /// (full VJP `v^T J`).
    ExplicitInput,
}

/// Constant auxiliary matrix kind bound as an extra input slot when a differentiated compute graph
/// needs matrix transposition (`I_k @ A^T = A^T`) or non-square row-sum broadcasting
/// (`W @ 1_{c x c}`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum AuxInputKind {
    /// Square `dim x dim` identity matrix (`1` on diagonal, `0` off-diagonal).
    Identity { dim: u32 },
    /// `rows x cols` all-ones matrix (`1.0` everywhere).
    Ones { rows: u32, cols: u32 },
}

impl AuxInputKind {
    #[inline]
    pub const fn shape(self) -> Shape {
        match self {
            Self::Identity { dim } => Shape::d2(dim, dim),
            Self::Ones { rows, cols } => Shape::d2(rows, cols),
        }
    }
}

/// Auxiliary constant input slot registered inside a differentiated [`ComputeGraph`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct AuxInput {
    pub slot: u16,
    pub shape: Shape,
    pub kind: AuxInputKind,
}

/// Allocates and populates the flat row-major `f32` buffer for an [`AuxInputKind`].
pub fn fill_aux_matrix(kind: AuxInputKind) -> Result<Vec<f32>, EvalError> using alloc: Alloc<'_> {
    let shape = kind.shape();
    let len = crate::eval::tensor_len(shape).ok_or(EvalError::AuxSizeOverflow { shape })?;
    match kind {
        AuxInputKind::Identity { dim } => {
            let mut buf = Vec::try_from_elem(0.0_f32, len).map_err(EvalError::Allocation)?;
            if dim != 0 {
                for (i, row) in buf.chunks_exact_mut(u32_to_usize(dim)).enumerate() {
                    // The checked square has exactly dim rows of dim elements.
                    row[i] = 1.0;
                }
            }
            Ok(buf)
        }
        AuxInputKind::Ones { .. } => Vec::try_from_elem(1.0_f32, len).map_err(EvalError::Allocation),
    }
}

/// Mapping from a primal graph input [`ComputeNodeId`] to its symbolic gradient [`ComputeNodeId`] inside a
/// [`ReverseDiffResult`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct GradEntry {
    /// Original [`ComputeNodeId`] in the input primal graph.
    pub primal_input: ComputeNodeId,
    /// Cloned primal [`ComputeNodeId`] inside [`ReverseDiffResult::graph`].
    pub cloned_input: ComputeNodeId,
    /// Runtime input slot number of this primal input.
    pub primal_slot: u16,
    /// Symbolic gradient [`ComputeNodeId`] inside [`ReverseDiffResult::graph`].
    pub grad_node: ComputeNodeId,
    /// Index into `graph.outputs()` corresponding to `grad_node`.
    pub output_index: usize,
}

/// Result of reverse-mode symbolic differentiation ([`differentiate_reverse`]).
#[derive(Debug)]
#[blaze::linear]
pub struct ReverseDiffResult {
    /// Self-contained, verified compute graph computing symbolic gradients for every primal input.
    /// `graph.outputs()` is ordered identically to `input_grads`.
    pub graph: ComputeGraph,
    /// Verification proof token for `self.graph`.
    pub verified: VerifiedGraph,
    /// Primal output [`ComputeNodeId`] inside `self.graph`.
    pub primal_output: ComputeNodeId,
    /// Optional runtime input slot for the explicit upstream cotangent `d_out`.
    pub cotangent_slot: Option<u16>,
    /// Mapping from each primal input to its symbolic gradient [`ComputeNodeId`].
    pub input_grads: Vec<GradEntry>,
    /// Constant auxiliary matrix inputs (if any) required by `self.graph`.
    pub aux_inputs: Vec<AuxInput>,
    /// Number of symbolic algebraic simplifications applied during differentiation.
    pub simplifications: u32,
}

impl<'a> DropWith<Alloc<'a>> for ReverseDiffResult {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'a>) {
        self.graph.drop_with(alloc);
        self.input_grads.drop_with(alloc);
        self.aux_inputs.drop_with(alloc);
    }
}

impl ReverseDiffResult {
    #[blaze::consumes]
    pub fn free(self) using alloc: Alloc<'_> {
        self.drop_with(alloc);
    }

    /// Returns the symbolic gradient [`ComputeNodeId`] for original primal input `primal_input`.
    #[inline]
    pub fn grad_of(&self, primal_input: ComputeNodeId) -> Option<ComputeNodeId> {
        self.input_grads.iter().find(|e| e.primal_input == primal_input).map(|e| e.grad_node)
    }

    /// Returns the symbolic gradient [`ComputeNodeId`] for primal input slot `slot`.
    #[inline]
    pub fn grad_of_slot(&self, slot: u16) -> Option<ComputeNodeId> {
        self.input_grads.iter().find(|e| e.primal_slot == slot).map(|e| e.grad_node)
    }

    /// Evaluates the reverse-mode gradient graph on `primal_inputs`, automatically filling any
    /// required auxiliary constant matrices and optional `cotangent` (defaulting to unit `1.0`s if
    /// `cotangent` is `None`).
    pub fn eval_f32(
        &self,
        primal_inputs: &[&[f32]],
        cotangent: Option<&[f32]>,
    ) -> Result<EvalOutputs, EvalError> using alloc: Alloc<'_> {
        let total_slots = max_input_slot_plus_one(&self.graph)
            .ok_or(EvalError::ProofGraphMismatch)?;
        let mut aux_bufs = LinearGuard::new(
            Vec::try_with_capacity(self.aux_inputs.len()).map_err(EvalError::Allocation)?,
            move |v: Vec<Vec<f32>>| v.drop_with_alloc_elems(alloc),
        );
        for aux in self.aux_inputs.iter() {
            aux_bufs.push(fill_aux_matrix(aux.kind)?);
        }

        let unit = if self.cotangent_slot.is_some() && cotangent.is_none() {
            let node = self.graph.node(self.primal_output).ok_or(EvalError::ProofGraphMismatch)?;
            let len = crate::eval::tensor_len(node.shape)
                .ok_or(EvalError::SizeOverflow { node: self.primal_output })?;
            Vec::try_from_elem(1.0_f32, len).map_err(EvalError::Allocation)?
        } else {
            Vec::new()
        };

        let unit_cotangent = LinearGuard::new(unit, move |v: Vec<f32>| v.drop_with(alloc));
        let mut all_inputs = Vec::<&[f32]>::try_from_elem(&[], total_slots)
            .map_err(EvalError::Allocation)?;
        for (slot, &slice) in primal_inputs.iter().enumerate() {
            if slot < total_slots {
                all_inputs[slot] = slice;
            }
        }
        if let Some(cslot) = self.cotangent_slot {
            let idx = usize::from(cslot);
            if idx < total_slots {
                all_inputs[idx] = cotangent.unwrap_or_else(|| unit_cotangent.as_slice());
            }
        }
        for (aux, buf) in self.aux_inputs.iter().zip(aux_bufs.iter()) {
            let idx = usize::from(aux.slot);
            if idx < total_slots {
                all_inputs[idx] = buf.as_slice();
            }
        }

        let result = eval_f32_verified(&self.graph, &self.verified, all_inputs.as_slice());
        all_inputs.free();
        result
    }
}

/// Mapping from a primal input to its paired tangent input slot in [`ForwardDiffResult`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TangentInputEntry {
    pub primal_input: ComputeNodeId,
    pub cloned_input: ComputeNodeId,
    pub primal_slot: u16,
    pub tangent_node: ComputeNodeId,
    pub tangent_slot: u16,
}

/// Mapping from an original primal output to its primal and tangent [`ComputeNodeId`]s in
/// [`ForwardDiffResult`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ForwardOutputEntry {
    pub original_output: ComputeNodeId,
    pub primal_node: ComputeNodeId,
    pub tangent_node: ComputeNodeId,
    pub primal_output_index: usize,
    pub tangent_output_index: usize,
}

/// Result of forward-mode symbolic differentiation ([`differentiate_forward`]).
#[derive(Debug)]
#[blaze::linear]
pub struct ForwardDiffResult {
    /// Self-contained, verified compute graph computing both primal and tangent outputs.
    /// `graph.outputs()` stores `[primal_0, tangent_0, primal_1, tangent_1, ...]`.
    pub graph: ComputeGraph,
    /// Verification proof token for `self.graph`.
    pub verified: VerifiedGraph,
    /// Primal input -> tangent input slot bindings.
    pub tangent_inputs: Vec<TangentInputEntry>,
    /// Primal & tangent output [`ComputeNodeId`] pairs.
    pub outputs: Vec<ForwardOutputEntry>,
    /// Constant auxiliary matrix inputs (if any) required by `self.graph`.
    pub aux_inputs: Vec<AuxInput>,
    /// Number of symbolic algebraic simplifications applied during differentiation.
    pub simplifications: u32,
}

impl<'a> DropWith<Alloc<'a>> for ForwardDiffResult {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'a>) {
        self.graph.drop_with(alloc);
        self.tangent_inputs.drop_with(alloc);
        self.outputs.drop_with(alloc);
        self.aux_inputs.drop_with(alloc);
    }
}

impl ForwardDiffResult {
    #[blaze::consumes]
    pub fn free(self) using alloc: Alloc<'_> {
        self.drop_with(alloc);
    }

    /// Returns the tangent input slot paired with primal input slot `primal_slot`.
    #[inline]
    pub fn tangent_slot_of(&self, primal_slot: u16) -> Option<u16> {
        self.tangent_inputs.iter().find(|e| e.primal_slot == primal_slot).map(|e| e.tangent_slot)
    }

    /// Evaluates the forward-mode JVP graph given `primal_inputs` and `tangent_inputs` (indexed
    /// parallel to `primal_inputs`, one tangent slice per primal input slot), automatically filling
    /// any auxiliary constant matrices.
    pub fn eval_f32(
        &self,
        primal_inputs: &[&[f32]],
        tangent_inputs: &[&[f32]],
    ) -> Result<EvalOutputs, EvalError> using alloc: Alloc<'_> {
        let total_slots = max_input_slot_plus_one(&self.graph)
            .ok_or(EvalError::ProofGraphMismatch)?;
        let mut aux_bufs = LinearGuard::new(
            Vec::try_with_capacity(self.aux_inputs.len()).map_err(EvalError::Allocation)?,
            move |v: Vec<Vec<f32>>| v.drop_with_alloc_elems(alloc),
        );
        for aux in self.aux_inputs.iter() {
            aux_bufs.push(fill_aux_matrix(aux.kind)?);
        }

        let mut all_inputs = Vec::<&[f32]>::try_from_elem(&[], total_slots)
            .map_err(EvalError::Allocation)?;
        for (slot, &slice) in primal_inputs.iter().enumerate() {
            if slot < total_slots {
                all_inputs[slot] = slice;
            }
        }
        for entry in self.tangent_inputs.iter() {
            let p_idx = usize::from(entry.primal_slot);
            let t_idx = usize::from(entry.tangent_slot);
            if t_idx < total_slots {
                if let Some(&t_slice) = tangent_inputs.get(p_idx) {
                    all_inputs[t_idx] = t_slice;
                }
            }
        }
        for (aux, buf) in self.aux_inputs.iter().zip(aux_bufs.iter()) {
            let idx = usize::from(aux.slot);
            if idx < total_slots {
                all_inputs[idx] = buf.as_slice();
            }
        }

        let result = eval_f32_verified(&self.graph, &self.verified, all_inputs.as_slice());
        all_inputs.free();
        result
    }
}

fn max_input_slot_plus_one(graph: &ComputeGraph) -> Option<usize> {
    let mut max_plus_one = 0usize;
    for (idx, node) in graph.nodes().iter().enumerate() {
        let Ok(raw) = u32::try_from(idx) else { return None };
        if graph.is_dead(ComputeNodeId(raw)) {
            continue;
        }
        if let ComputeOp::Input { slot, .. } = node.op {
            max_plus_one = max_plus_one.max(usize::from(slot) + 1);
        }
    }
    Some(max_plus_one)
}

fn map_graph_error(err: ComputeGraphError) -> DiffError {
    match err {
        ComputeGraphError::EmptyOutputs => DiffError::EmptyGraph,
        ComputeGraphError::InvalidNodeRef { .. } | ComputeGraphError::DeadNodeRef { .. } => {
            DiffError::InvalidNode
        }
        ComputeGraphError::ShapeMismatch { .. }
        | ComputeGraphError::InvalidRank { .. }
        | ComputeGraphError::InvalidAxis { .. } => DiffError::ShapeMismatch,
        ComputeGraphError::InvalidArity { .. }
        | ComputeGraphError::InputTypeMismatch { .. }
        | ComputeGraphError::InvalidTileRank { .. }
        | ComputeGraphError::PolicyViolation { .. }
        | ComputeGraphError::InvalidBound { .. } => {
            DiffError::UnsupportedOp("invalid compute node semantics")
        }
    }
}

// ============================================================================
// Symbolic Value Representation & Algebraic Simplifier
// ============================================================================

#[derive(Clone, Copy, Debug)]
enum SymVal {
    /// Exact algebraic zero of the given shape/type (no compute node emitted until forced).
    Zero { shape: Shape, ty: ScalarTy, policy: NumericPolicy },
    /// Uniform constant tensor holding `val` at every element (free rank/axis broadcast;
    /// materialized on demand via `scale(exp(scale(anchor, 0.0)), val)`).
    Uniform { val: f32, shape: Shape, ty: ScalarTy, policy: NumericPolicy },
    /// Materialized compute node inside the builder's `ComputeGraph`.
    Node(ComputeNodeId),
}

impl SymVal {
    #[inline]
    fn zero(shape: Shape, ty: ScalarTy, policy: NumericPolicy) -> Self {
        Self::Zero { shape, ty, policy }
    }

    #[inline]
    fn uniform(val: f32, shape: Shape, ty: ScalarTy, policy: NumericPolicy) -> Self {
        if val == 0.0 {
            Self::Zero { shape, ty, policy }
        } else {
            Self::Uniform { val, shape, ty, policy }
        }
    }

    #[inline]
    fn is_zero(&self) -> bool {
        matches!(self, Self::Zero { .. })
    }
}

#[blaze::linear]
struct SymBuilder {
    graph: ComputeGraph,
    aux_inputs: Vec<AuxInput>,
    aux_nodes: BTreeMap<(AuxInputKind, ScalarTy), ComputeNodeId>,
    next_slot: u16,
    simplifications: u64,
}

impl<'a> DropWith<Alloc<'a>> for SymBuilder {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'a>) {
        self.graph.drop_with(alloc);
        self.aux_inputs.drop_with(alloc);
        self.aux_nodes.drop_with(alloc);
    }
}

impl SymBuilder {
    fn new(next_slot: u16) -> Self {
        Self {
            graph: ComputeGraph::new(),
            aux_inputs: Vec::new(),
            aux_nodes: BTreeMap::new(),
            next_slot,
            simplifications: 0,
        }
    }

    fn alloc_slot(&mut self) -> Result<u16, DiffError> {
        let slot = self.next_slot;
        self.next_slot =
            self.next_slot.checked_add(1).ok_or(DiffError::UnsupportedOp("input slot overflow"))?;
        Ok(slot)
    }

    fn sym_meta(&self, v: SymVal) -> Result<(Shape, ScalarTy, NumericPolicy), DiffError> {
        Ok(match v {
            SymVal::Zero { shape, ty, policy } | SymVal::Uniform { shape, ty, policy, .. } => {
                (shape, ty, policy)
            }
            SymVal::Node(id) => {
                let n = self.graph.node(id).ok_or(DiffError::InvalidNode)?;
                (n.shape, n.ty, n.policy)
            }
        })
    }

    /// Extracts `(scale_factor, base_node)` if `id` is `ElemOp::Scale(s)` applied to `base_node`,
    /// otherwise `(1.0, id)`.
    fn decompose_scale(&self, id: ComputeNodeId) -> (f32, ComputeNodeId) {
        if let Some(ComputeOp::Map {
            inputs: [inner, _], arity: 1, kind: ElemOp::Scale(bits), ..
        }) = self.graph.node(id).map(|node| node.op)
        {
            return (f32::from_bits(bits), inner);
        }
        (1.0, id)
    }

    /// Materializes any [`SymVal`] as a concrete [`ComputeNodeId`] in `self.graph`, using `anchor`
    /// (which MUST have the same `Shape`) to derive zero/ones tensors without extra input slots.
    fn materialize(&mut self, v: SymVal, anchor: ComputeNodeId) -> Result<ComputeNodeId, DiffError> using alloc: Alloc<'_> {
        Ok(match v {
            SymVal::Node(id) => id,
            SymVal::Zero { ty, policy, .. } => {
                let zero = self.graph.scale(anchor, 0.0, policy);
                let anchor_ty = self.graph.node(anchor).ok_or(DiffError::InvalidNode)?.ty;
                if anchor_ty != ty { self.graph.cast(zero, ty, policy) } else { zero }
            }
            SymVal::Uniform { val, ty, policy, .. } => {
                let zero = self.graph.scale(anchor, 0.0, policy);
                let anchor_ty = self.graph.node(anchor).ok_or(DiffError::InvalidNode)?.ty;
                let zero_typed =
                    if anchor_ty != ty { self.graph.cast(zero, ty, policy) } else { zero };
                if val == 0.0 {
                    return Ok(zero_typed);
                }
                let ones = self.graph.exp(zero_typed, policy);
                if val == 1.0 { ones } else { self.graph.scale(ones, val, policy) }
            }
        })
    }

    /// Returns a cached auxiliary matrix input node (`Identity { dim }` or `Ones { rows, cols }`).
    fn get_or_add_aux(
        &mut self,
        kind: AuxInputKind,
        ty: ScalarTy,
        policy: NumericPolicy,
    ) -> Result<ComputeNodeId, DiffError> using alloc: Alloc<'_> {
        if let Some(&node_id) = self.aux_nodes.get(&(kind, ty)) {
            return Ok(node_id);
        }
        let slot = self.alloc_slot()?;
        let shape = kind.shape();
        let id = self.graph.input(slot, shape, ty, policy);
        self.aux_inputs.push(AuxInput { slot, shape, kind });
        if self.aux_nodes.insert((kind, ty), id).is_some() {
            return Err(DiffError::InvalidNode);
        }
        Ok(id)
    }

    /// Symbolic scaling with constant folding (`0 * x -> 0`, `1 * x -> x`,
    /// `s2 * (s1 * x) -> (s2 * s1) * x`).
    fn scale(&mut self, v: SymVal, factor: f32, policy: NumericPolicy) -> Result<SymVal, DiffError> using alloc: Alloc<'_> {
        let (shape, ty, v_policy) = self.sym_meta(v)?;
        if factor == 0.0 {
            self.simplifications += 1;
            return Ok(SymVal::zero(shape, ty, policy));
        }
        if factor == 1.0 {
            self.simplifications += 1;
            return Ok(v);
        }
        Ok(match v {
            SymVal::Zero { .. } => {
                self.simplifications += 1;
                SymVal::zero(shape, ty, policy)
            }
            SymVal::Uniform { val, .. } => {
                self.simplifications += 1;
                SymVal::uniform(val * factor, shape, ty, policy)
            }
            SymVal::Node(id) => {
                let (s0, base) = self.decompose_scale(id);
                if base != id {
                    let combined = s0 * factor;
                    self.simplifications += 1;
                    if combined == 0.0 {
                        return Ok(SymVal::zero(shape, ty, v_policy));
                    }
                    if combined == 1.0 {
                        return Ok(SymVal::Node(base));
                    }
                    return Ok(SymVal::Node(self.graph.scale(base, combined, policy)));
                }
                SymVal::Node(self.graph.scale(id, factor, policy))
            }
        })
    }

    /// Symbolic negation (`-v`).
    #[inline]
    fn neg(&mut self, v: SymVal, policy: NumericPolicy) -> Result<SymVal, DiffError> using alloc: Alloc<'_> {
        self.scale(v, -1.0, policy)
    }

    /// Symbolic addition with algebraic simplification (`0 + b -> b`, `a + 0 -> a`,
    /// `c1 + c2 -> c1+c2`, `s1*x + s2*x -> (s1+s2)*x`, `x + (-x) -> 0`).
    fn add(&mut self, a: SymVal, b: SymVal, policy: NumericPolicy) -> Result<SymVal, DiffError> using alloc: Alloc<'_> {
        Ok(match (a, b) {
            (SymVal::Zero { .. }, other) | (other, SymVal::Zero { .. }) => {
                self.simplifications += 1;
                other
            }
            (SymVal::Uniform { val: va, shape, ty, .. }, SymVal::Uniform { val: vb, .. }) => {
                self.simplifications += 1;
                SymVal::uniform(va + vb, shape, ty, policy)
            }
            (SymVal::Uniform { .. }, SymVal::Node(nb)) => {
                let na = self.materialize(a, nb)?;
                SymVal::Node(self.graph.map_binary(na, nb, ElemOp::Add, policy))
            }
            (SymVal::Node(na), SymVal::Uniform { .. }) => {
                let nb = self.materialize(b, na)?;
                SymVal::Node(self.graph.map_binary(na, nb, ElemOp::Add, policy))
            }
            (SymVal::Node(na), SymVal::Node(nb)) => {
                let (sa, ba) = self.decompose_scale(na);
                let (sb, bb) = self.decompose_scale(nb);
                if ba == bb {
                    self.simplifications += 1;
                    return self.scale(SymVal::Node(ba), sa + sb, policy);
                }
                SymVal::Node(self.graph.map_binary(na, nb, ElemOp::Add, policy))
            }
        })
    }

    /// Symbolic subtraction with algebraic simplification (`a - 0 -> a`, `0 - b -> -b`,
    /// `x - x -> 0`, `s1*x - s2*x -> (s1-s2)*x`).
    fn sub(&mut self, a: SymVal, b: SymVal, policy: NumericPolicy) -> Result<SymVal, DiffError> using alloc: Alloc<'_> {
        Ok(match (a, b) {
            (other, SymVal::Zero { .. }) => {
                self.simplifications += 1;
                other
            }
            (SymVal::Zero { .. }, other) => {
                self.simplifications += 1;
                self.neg(other, policy)?
            }
            (SymVal::Uniform { val: va, shape, ty, .. }, SymVal::Uniform { val: vb, .. }) => {
                self.simplifications += 1;
                SymVal::uniform(va - vb, shape, ty, policy)
            }
            (SymVal::Uniform { .. }, SymVal::Node(nb)) => {
                let na = self.materialize(a, nb)?;
                SymVal::Node(self.graph.map_binary(na, nb, ElemOp::Sub, policy))
            }
            (SymVal::Node(na), SymVal::Uniform { .. }) => {
                let nb = self.materialize(b, na)?;
                SymVal::Node(self.graph.map_binary(na, nb, ElemOp::Sub, policy))
            }
            (SymVal::Node(na), SymVal::Node(nb)) => {
                let (sa, ba) = self.decompose_scale(na);
                let (sb, bb) = self.decompose_scale(nb);
                if ba == bb {
                    self.simplifications += 1;
                    return self.scale(SymVal::Node(ba), sa - sb, policy);
                }
                SymVal::Node(self.graph.map_binary(na, nb, ElemOp::Sub, policy))
            }
        })
    }

    /// Symbolic elementwise multiplication with algebraic simplification (`0 * x -> 0`,
    /// `c * x -> scale(x, c)`, `1 * x -> x`).
    fn mul(&mut self, a: SymVal, b: SymVal, policy: NumericPolicy) -> Result<SymVal, DiffError> using alloc: Alloc<'_> {
        let (shape, ty, _) = self.sym_meta(a)?;
        Ok(match (a, b) {
            (SymVal::Zero { .. }, _) | (_, SymVal::Zero { .. }) => {
                self.simplifications += 1;
                SymVal::zero(shape, ty, policy)
            }
            (SymVal::Uniform { val: va, .. }, SymVal::Uniform { val: vb, .. }) => {
                self.simplifications += 1;
                SymVal::uniform(va * vb, shape, ty, policy)
            }
            (SymVal::Uniform { val, .. }, SymVal::Node(nb)) => {
                self.simplifications += 1;
                self.scale(SymVal::Node(nb), val, policy)?
            }
            (SymVal::Node(na), SymVal::Uniform { val, .. }) => {
                self.simplifications += 1;
                self.scale(SymVal::Node(na), val, policy)?
            }
            (SymVal::Node(na), SymVal::Node(nb)) => {
                SymVal::Node(self.graph.map_binary(na, nb, ElemOp::Mul, policy))
            }
        })
    }

    /// Symbolic matrix multiplication (`Zero @ B -> Zero`, `A @ Zero -> Zero`).
    fn matmul(
        &mut self,
        lhs: SymVal,
        rhs: SymVal,
        transpose_rhs: bool,
        lhs_anchor: ComputeNodeId,
        rhs_anchor: ComputeNodeId,
        out_shape: Shape,
        ty: ScalarTy,
        policy: NumericPolicy,
    ) -> Result<SymVal, DiffError> using alloc: Alloc<'_> {
        if lhs.is_zero() || rhs.is_zero() {
            self.simplifications += 1;
            return Ok(SymVal::zero(out_shape, ty, policy));
        }
        let nl = self.materialize(lhs, lhs_anchor)?;
        let nr = self.materialize(rhs, rhs_anchor)?;
        Ok(SymVal::Node(self.graph.matmul(nl, nr, transpose_rhs, policy)))
    }

    /// Exact `{0.0, 1.0}` lower-triangular mask (`col <= row => 1.0`, `col > row => 0.0`) built
    /// purely from existing compute ops: `exp(causal_mask(scale(anchor, 0.0)))`.
    fn lower_tri_mask(&mut self, anchor: ComputeNodeId, policy: NumericPolicy) -> ComputeNodeId using alloc: Alloc<'_> {
        let zeros = self.graph.scale(anchor, 0.0, policy);
        let masked = self.graph.causal_mask(zeros, policy);
        self.graph.exp(masked, policy)
    }

    /// Transposes a 2D matrix `x` of shape `[rows, cols]` to `[cols, rows]` via `I_cols @ x^T`.
    /// Always returns either `SymVal::Zero` or a materialized `SymVal::Node` of exact shape
    /// `[cols, rows]` so callers never need a shape-matched anchor for the transposed result.
    fn transpose_2d(
        &mut self,
        x: SymVal,
        x_anchor: ComputeNodeId,
        rows: u32,
        cols: u32,
        ty: ScalarTy,
        policy: NumericPolicy,
    ) -> Result<SymVal, DiffError> using alloc: Alloc<'_> {
        let out_shape = Shape::d2(cols, rows);
        if x.is_zero() {
            self.simplifications += 1;
            return Ok(SymVal::zero(out_shape, ty, policy));
        }
        let eye = self.get_or_add_aux(AuxInputKind::Identity { dim: cols }, ty, policy)?;
        let nx = self.materialize(x, x_anchor)?;
        Ok(SymVal::Node(self.graph.matmul(eye, nx, true, policy)))
    }

    /// Exact 2D Softmax Jacobian-vector / vector-Jacobian product (the Softmax Jacobian is
    /// symmetric: `J^T v = J v = y * (v - sum_axis(y * v))`):
    /// - If `v` is `Zero` or `Uniform` along the softmax axis, `y * (c - c) == 0` -> exact `Zero`!
    /// - For square `[N, N]` tensors (`rows == cols`), uses `exp(scale(y, 0.0))` as the all-ones
    ///   matrix with ZERO auxiliary inputs.
    /// - For rectangular `[rows, cols]` tensors, uses a cached `AuxInputKind::Ones` matrix.
    fn softmax_deriv_2d(
        &mut self,
        y: ComputeNodeId,
        v: SymVal,
        axis: u8,
        rows: u32,
        cols: u32,
        ty: ScalarTy,
        policy: NumericPolicy,
    ) -> Result<SymVal, DiffError> using alloc: Alloc<'_> {
        let shape = self.graph.node(y).ok_or(DiffError::InvalidNode)?.shape;
        if shape.rank != 2 {
            // If `v` is uniform or zero, even 1D softmax derivative is identically zero because
            // sum_j softmax(x)_j = 1 is constant.
            if matches!(v, SymVal::Zero { .. } | SymVal::Uniform { .. }) {
                self.simplifications += 1;
                return Ok(SymVal::zero(shape, ty, policy));
            }
            return Err(DiffError::UnsupportedOp(
                "non-uniform 1D Softmax derivative requires Broadcast op",
            ));
        }

        if matches!(v, SymVal::Zero { .. } | SymVal::Uniform { .. }) {
            self.simplifications += 1;
            return Ok(SymVal::zero(shape, ty, policy));
        }

        let nv = self.materialize(v, y)?;
        let prod = self.graph.map_binary(y, nv, ElemOp::Mul, policy);
        let dot_bcast = if axis == 1 {
            // Row-wise sum broadcast: `prod [rows, cols] @ ones [cols, cols] -> [rows, cols]`.
            let ones_cc = if rows == cols {
                let z = self.graph.scale(y, 0.0, policy);
                self.graph.exp(z, policy)
            } else {
                self.get_or_add_aux(AuxInputKind::Ones { rows: cols, cols }, ty, policy)?
            };
            self.graph.matmul(prod, ones_cc, false, policy)
        } else {
            // Column-wise sum broadcast: `ones [rows, rows] @ prod [rows, cols] -> [rows, cols]`.
            let ones_rr = if rows == cols {
                let z = self.graph.scale(y, 0.0, policy);
                self.graph.exp(z, policy)
            } else {
                self.get_or_add_aux(AuxInputKind::Ones { rows, cols: rows }, ty, policy)?
            };
            self.graph.matmul(ones_rr, prod, false, policy)
        };
        let diff = self.graph.map_binary(nv, dot_bcast, ElemOp::Sub, policy);
        Ok(SymVal::Node(self.graph.map_binary(y, diff, ElemOp::Mul, policy)))
    }
}

/// Clones a single live primal node into `builder.graph`, remapping its operands through
/// `primal_map`. For `FusedFlashAttention`, unrolls its exact attention equation into primal
/// compute nodes so both forward and reverse differentiation have direct access to `P` and `S`.
struct UnrolledFlash {
    s_scaled: ComputeNodeId,
    p: ComputeNodeId,
    o: ComputeNodeId,
    scale: f32,
    causal: bool,
}

fn clone_primal_node(
    builder: &mut SymBuilder,
    node: &ComputeNode,
    primal_map: &[Option<ComputeNodeId>],
) -> Result<(ComputeNodeId, Option<UnrolledFlash>), DiffError> using alloc: Alloc<'_> {
    let remap = |id: ComputeNodeId| -> Result<ComputeNodeId, DiffError> {
        primal_map.get(id.index()).and_then(|&m| m).ok_or(DiffError::InvalidNode)
    };

    match node.op {
        ComputeOp::Input { slot, shape, ty } => {
            Ok((builder.graph.input(slot, shape, ty, node.policy), None))
        }
        ComputeOp::Map { inputs: [a, b], arity, kind, space } => {
            let ma = remap(a)?;
            let mb = if arity == 2 { remap(b)? } else { ma };
            let id = builder.graph.push_node(ComputeNode {
                op: ComputeOp::Map { inputs: [ma, mb], arity, kind, space },
                shape: node.shape,
                ty: node.ty,
                policy: node.policy,
            });
            Ok((id, None))
        }
        ComputeOp::MatMul { lhs, rhs, transpose_rhs, .. } => {
            let ml = remap(lhs)?;
            let mr = remap(rhs)?;
            Ok((builder.graph.matmul(ml, mr, transpose_rhs, node.policy), None))
        }
        ComputeOp::Softmax { input, axis, .. } => {
            let mi = remap(input)?;
            Ok((builder.graph.softmax(mi, axis, node.policy), None))
        }
        ComputeOp::Reduce { input, op, axis } => {
            let mi = remap(input)?;
            Ok((builder.graph.reduce(mi, op, axis, node.policy), None))
        }
        ComputeOp::FusedMapReduce { input, map_op, reduce_op, axis } => {
            let mi = remap(input)?;
            let id = builder.graph.push_node(ComputeNode {
                op: ComputeOp::FusedMapReduce { input: mi, map_op, reduce_op, axis },
                shape: node.shape,
                ty: node.ty,
                policy: node.policy,
            });
            Ok((id, None))
        }
        ComputeOp::FusedFlashAttention { q, k, v, causal, scale_bits, .. } => {
            let mq = remap(q)?;
            let mk = remap(k)?;
            let mv = remap(v)?;
            let scale = f32::from_bits(scale_bits);
            let s = builder.graph.matmul(mq, mk, true, node.policy);
            let s_scaled = builder.graph.scale(s, scale, node.policy);
            let logits =
                if causal { builder.graph.causal_mask(s_scaled, node.policy) } else { s_scaled };
            let p = builder.graph.softmax(logits, 1, node.policy);
            let o = builder.graph.matmul(p, mv, false, node.policy);
            Ok((o, Some(UnrolledFlash { s_scaled, p, o, scale, causal })))
        }
        ComputeOp::Worklist { initial, max_waves, capacity } => {
            let mi = remap(initial)?;
            Ok((builder.graph.worklist(mi, max_waves, capacity, node.policy), None))
        }
        ComputeOp::Fft2d { input, width, height, inverse } => {
            let mi = remap(input)?;
            let id = builder.graph.push_node(ComputeNode {
                op: ComputeOp::Fft2d { input: mi, width, height, inverse },
                shape: node.shape,
                ty: node.ty,
                policy: node.policy,
            });
            Ok((id, None))
        }
        ComputeOp::Stencil2d { input, width, height, radius, boundary } => {
            let mi = remap(input)?;
            let id = builder.graph.push_node(ComputeNode {
                op: ComputeOp::Stencil2d { input: mi, width, height, radius, boundary },
                shape: node.shape,
                ty: node.ty,
                policy: node.policy,
            });
            Ok((id, None))
        }
        ComputeOp::FusedMapStencil { input, map_op, width, height, radius, boundary } => {
            let mi = remap(input)?;
            let id = builder.graph.push_node(ComputeNode {
                op: ComputeOp::FusedMapStencil {
                    input: mi,
                    map_op,
                    width,
                    height,
                    radius,
                    boundary,
                },
                shape: node.shape,
                ty: node.ty,
                policy: node.policy,
            });
            Ok((id, None))
        }
    }
}

// ============================================================================
// Reverse-Mode Symbolic Differentiation (VJP)
// ============================================================================

/// Performs full reverse-mode symbolic differentiation (VJP) of `output` inside `graph`,
/// returning a self-contained, verified [`ComputeGraph`] with gradients for every live primal
/// [`ComputeOp::Input`].
///
/// - Pass `CotangentSeed::Unit` for scalar or summed objectives (`d_out = 1.0`, zero extra input).
/// - Pass `CotangentSeed::ExplicitInput` to bind an arbitrary upstream cotangent `d_out` at
///   [`ReverseDiffResult::cotangent_slot`].
pub fn differentiate_reverse(
    graph: &ComputeGraph,
    output: ComputeNodeId,
    seed: CotangentSeed,
) -> Result<ReverseDiffResult, DiffError> using alloc: Alloc<'_> {
    if graph.nodes().is_empty() {
        return Err(DiffError::EmptyGraph);
    }
    graph.verify().map_err(map_graph_error)?;
    if output.index() >= graph.nodes().len() || graph.is_dead(output) {
        return Err(DiffError::InvalidNode);
    }

    let num_nodes = graph.nodes().len();

    // Mark nodes reachable backwards from `output` so dead/unrelated branches are skipped.
    let mut active = LinearGuard::new(
        Vec::from_elem(false, num_nodes),
        move |v: Vec<bool>| v.drop_with(alloc),
    );
    active[output.index()] = true;
    for idx in (0..num_nodes).rev() {
        if !active[idx] {
            continue;
        }
        graph.nodes()[idx].op.for_each_input(|dep| {
            if dep.index() < num_nodes {
                active[dep.index()] = true;
            }
        });
    }

    let next_slot = u16::try_from(max_input_slot_plus_one(graph).ok_or(DiffError::InvalidNode)?)
        .map_err(|_| DiffError::UnsupportedOp("too many input slots"))?;
    let mut builder = LinearGuard::new(
        SymBuilder::new(next_slot),
        move |b: SymBuilder| b.drop_with(alloc),
    );

    // 1. Forward pass: clone all live primal inputs and active primal nodes.
    let mut primal_map = LinearGuard::new(
        Vec::from_elem(None, num_nodes),
        move |v: Vec<Option<ComputeNodeId>>| v.drop_with(alloc),
    );
    let mut flash_map = LinearGuard::new(
        Vec::with_capacity(num_nodes),
        move |v: Vec<Option<UnrolledFlash>>| v.drop_with(alloc),
    );
    for _ in 0..num_nodes {
        flash_map.push(None);
    }
    let mut primal_inputs = LinearGuard::new(
        Vec::new(),
        move |v: Vec<(ComputeNodeId, ComputeNodeId, u16)>| v.drop_with(alloc),
    );

    for (idx, node) in graph.nodes().iter().enumerate() {
        let orig_id = ComputeNodeId(u32::try_from(idx).map_err(|_| DiffError::InvalidNode)?);
        if graph.is_dead(orig_id) {
            continue;
        }
        let is_input = matches!(node.op, ComputeOp::Input { .. });
        if !active[idx] && !is_input {
            continue;
        }
        let (cloned_id, flash_info) = clone_primal_node(&mut builder, node, &primal_map)?;
        primal_map[idx] = Some(cloned_id);
        flash_map[idx] = flash_info;
        if let ComputeOp::Input { slot, .. } = node.op {
            primal_inputs.push((orig_id, cloned_id, slot));
        }
    }

    let primal_output = primal_map[output.index()].ok_or(DiffError::InvalidNode)?;
    let out_node = graph.nodes()[output.index()];

    // 2. Seed adjoint table in reverse topological order.
    let mut adjoints = LinearGuard::new(
        Vec::with_capacity(num_nodes),
        move |v: Vec<SymVal>| v.drop_with(alloc),
    );
    for node in graph.nodes() {
        adjoints.push(SymVal::zero(node.shape, node.ty, node.policy));
    }

    let cotangent_slot = match seed {
        CotangentSeed::Unit => {
            adjoints[output.index()] =
                SymVal::uniform(1.0, out_node.shape, out_node.ty, out_node.policy);
            None
        }
        CotangentSeed::ExplicitInput => {
            let cslot = builder.alloc_slot()?;
            let cnode = builder.graph.input(cslot, out_node.shape, out_node.ty, out_node.policy);
            adjoints[output.index()] = SymVal::Node(cnode);
            Some(cslot)
        }
    };

    // 3. Reverse topological VJP sweep.
    for idx in (0..num_nodes).rev() {
        if !active[idx] {
            continue;
        }
        let dy = adjoints[idx];
        if dy.is_zero() {
            continue;
        }
        let node = graph.nodes()[idx];
        let policy = node.policy;
        let cloned_y = primal_map[idx].ok_or(DiffError::InvalidNode)?;

        match node.op {
            ComputeOp::Input { .. } => {}
            ComputeOp::Map { inputs: [a, b], arity, kind, .. } => {
                let pa = primal_map[a.index()].ok_or(DiffError::InvalidNode)?;
                match kind {
                    ElemOp::Add => {
                        adjoints[a.index()] = builder.add(adjoints[a.index()], dy, policy)?;
                        if arity == 2 {
                            adjoints[b.index()] = builder.add(adjoints[b.index()], dy, policy)?;
                        }
                    }
                    ElemOp::Sub => {
                        adjoints[a.index()] = builder.add(adjoints[a.index()], dy, policy)?;
                        if arity == 2 {
                            let neg_dy = builder.neg(dy, policy)?;
                            adjoints[b.index()] = builder.add(adjoints[b.index()], neg_dy, policy)?;
                        }
                    }
                    ElemOp::Mul => {
                        let pb = primal_map[b.index()].ok_or(DiffError::InvalidNode)?;
                        let contrib_a = builder.mul(dy, SymVal::Node(pb), policy)?;
                        adjoints[a.index()] = builder.add(adjoints[a.index()], contrib_a, policy)?;
                        let contrib_b = builder.mul(dy, SymVal::Node(pa), policy)?;
                        adjoints[b.index()] = builder.add(adjoints[b.index()], contrib_b, policy)?;
                    }
                    ElemOp::Scale(bits) => {
                        let contrib = builder.scale(dy, f32::from_bits(bits), policy)?;
                        adjoints[a.index()] = builder.add(adjoints[a.index()], contrib, policy)?;
                    }
                    ElemOp::Exp => {
                        // `d/da exp(a) = exp(a)` = `cloned_y`.
                        let contrib = builder.mul(dy, SymVal::Node(cloned_y), policy)?;
                        adjoints[a.index()] = builder.add(adjoints[a.index()], contrib, policy)?;
                    }
                    ElemOp::NegInfMask => {
                        let mask = builder.lower_tri_mask(pa, policy);
                        let contrib = builder.mul(dy, SymVal::Node(mask), policy)?;
                        adjoints[a.index()] = builder.add(adjoints[a.index()], contrib, policy)?;
                    }
                    ElemOp::Cast => {
                        let src_ty = graph.nodes()[a.index()].ty;
                        if !node.ty.is_float() || !src_ty.is_float() {
                            return Err(DiffError::NonDifferentiableOp);
                        }
                        let contrib = if src_ty == node.ty {
                            dy
                        } else {
                            match dy {
                                SymVal::Zero { shape, .. } => SymVal::zero(shape, src_ty, policy),
                                SymVal::Uniform { val, shape, .. } => {
                                    SymVal::uniform(val, shape, src_ty, policy)
                                }
                                SymVal::Node(ndy) => {
                                    SymVal::Node(builder.graph.cast(ndy, src_ty, policy))
                                }
                            }
                        };
                        adjoints[a.index()] = builder.add(adjoints[a.index()], contrib, policy)?;
                    }
                }
            }
            ComputeOp::MatMul { lhs, rhs, m, n, k, transpose_rhs } => {
                let pa = primal_map[lhs.index()].ok_or(DiffError::InvalidNode)?;
                let pb = primal_map[rhs.index()].ok_or(DiffError::InvalidNode)?;
                let a_shape = graph.nodes()[lhs.index()].shape;
                let b_shape = graph.nodes()[rhs.index()].shape;
                let a_ty = graph.nodes()[lhs.index()].ty;
                let b_ty = graph.nodes()[rhs.index()].ty;

                if !transpose_rhs {
                    // `C = A [m, k] @ B [k, n]`:
                    // `dA = dC [m, n] @ B^T [n, k]` (`transpose_rhs = true`)
                    let da = builder.matmul(
                        dy,
                        SymVal::Node(pb),
                        true,
                        cloned_y,
                        pb,
                        a_shape,
                        a_ty,
                        policy,
                    )?;
                    adjoints[lhs.index()] = builder.add(adjoints[lhs.index()], da, policy)?;

                    // `dB = A^T [k, m] @ dC [m, n]` where `A^T = I_k @ A^T`.
                    let at = builder.transpose_2d(SymVal::Node(pa), pa, m, k, a_ty, policy)?;
                    let db = builder.matmul(at, dy, false, pa, cloned_y, b_shape, b_ty, policy)?;
                    adjoints[rhs.index()] = builder.add(adjoints[rhs.index()], db, policy)?;
                } else {
                    // `C = A [m, k] @ B^T [k, n]` where `B` is `[n, k]`:
                    // `dA = dC [m, n] @ B [n, k]` (`transpose_rhs = false`)
                    let da = builder.matmul(
                        dy,
                        SymVal::Node(pb),
                        false,
                        cloned_y,
                        pb,
                        a_shape,
                        a_ty,
                        policy,
                    )?;
                    adjoints[lhs.index()] = builder.add(adjoints[lhs.index()], da, policy)?;

                    // `dB = dC^T [n, m] @ A [m, k]` where `dC^T = I_n @ dC^T`.
                    let dct = builder.transpose_2d(dy, cloned_y, m, n, node.ty, policy)?;
                    let db = builder.matmul(
                        dct,
                        SymVal::Node(pa),
                        false,
                        cloned_y,
                        pa,
                        b_shape,
                        b_ty,
                        policy,
                    )?;
                    adjoints[rhs.index()] = builder.add(adjoints[rhs.index()], db, policy)?;
                }
            }
            ComputeOp::Softmax { input, axis, rows, cols } => {
                let dx =
                    builder.softmax_deriv_2d(cloned_y, dy, axis, rows, cols, node.ty, policy)?;
                adjoints[input.index()] = builder.add(adjoints[input.index()], dx, policy)?;
            }
            ComputeOp::Reduce { input, op, .. } => {
                let in_node = graph.nodes()[input.index()];
                match op {
                    MonoidOp::Add => match dy {
                        SymVal::Uniform { val, .. } => {
                            let bcast = SymVal::uniform(val, in_node.shape, in_node.ty, policy);
                            adjoints[input.index()] =
                                builder.add(adjoints[input.index()], bcast, policy)?;
                        }
                        SymVal::Zero { .. } => {}
                        SymVal::Node(_) => {
                            return Err(DiffError::UnsupportedOp(
                                "non-uniform cotangent broadcast for Reduce(Add) requires Broadcast op",
                            ));
                        }
                    },
                    MonoidOp::Mul => {
                        return Err(DiffError::UnsupportedOp(
                            "Reduce(Mul) reverse derivative requires Div and Broadcast ops",
                        ));
                    }
                    MonoidOp::Min | MonoidOp::Max => {
                        return Err(DiffError::UnsupportedOp(
                            "Reduce(Min/Max) reverse derivative requires ArgMax mask op",
                        ));
                    }
                }
            }
            ComputeOp::FusedMapReduce { input, map_op, reduce_op, .. } => {
                let in_node = graph.nodes()[input.index()];
                let px = primal_map[input.index()].ok_or(DiffError::InvalidNode)?;
                if reduce_op != MonoidOp::Add {
                    return Err(DiffError::UnsupportedOp(
                        "FusedMapReduce reverse derivative supports MonoidOp::Add",
                    ));
                }
                let SymVal::Uniform { val: c, .. } = dy else {
                    return Err(DiffError::UnsupportedOp(
                        "non-uniform cotangent broadcast for FusedMapReduce requires Broadcast op",
                    ));
                };
                // Remember `eval_fused_map_reduce` applies binary `ElemOp` as self-binary (`x op x`).
                let contrib = match map_op {
                    ElemOp::Add => SymVal::uniform(2.0 * c, in_node.shape, in_node.ty, policy),
                    ElemOp::Sub => SymVal::zero(in_node.shape, in_node.ty, policy),
                    ElemOp::Mul => builder.scale(SymVal::Node(px), 2.0 * c, policy)?,
                    ElemOp::Scale(bits) => {
                        SymVal::uniform(c * f32::from_bits(bits), in_node.shape, in_node.ty, policy)
                    }
                    ElemOp::Exp => {
                        let ex = builder.graph.exp(px, policy);
                        builder.scale(SymVal::Node(ex), c, policy)?
                    }
                    ElemOp::NegInfMask => {
                        let mask = builder.lower_tri_mask(px, policy);
                        builder.scale(SymVal::Node(mask), c, policy)?
                    }
                    ElemOp::Cast => {
                        if !node.ty.is_float() || !in_node.ty.is_float() {
                            return Err(DiffError::NonDifferentiableOp);
                        }
                        SymVal::uniform(c, in_node.shape, in_node.ty, policy)
                    }
                };
                adjoints[input.index()] = builder.add(adjoints[input.index()], contrib, policy)?;
            }
            ComputeOp::FusedFlashAttention { q, k, v, seq_len, head_dim, .. } => {
                let flash = flash_map[idx].as_ref().ok_or(DiffError::InvalidNode)?;
                let pq = primal_map[q.index()].ok_or(DiffError::InvalidNode)?;
                let pk = primal_map[k.index()].ok_or(DiffError::InvalidNode)?;
                let pv = primal_map[v.index()].ok_or(DiffError::InvalidNode)?;
                let nd_shape = Shape::d2(seq_len, head_dim);
                let nn_shape = Shape::d2(seq_len, seq_len);

                // `O = P @ V` -> `dP = dO @ V^T`, `dV = P^T @ dO`.
                let dp = builder.matmul(
                    dy,
                    SymVal::Node(pv),
                    true,
                    flash.o,
                    pv,
                    nn_shape,
                    node.ty,
                    policy,
                )?;
                let pt = builder.transpose_2d(
                    SymVal::Node(flash.p),
                    flash.p,
                    seq_len,
                    seq_len,
                    node.ty,
                    policy,
                )?;
                let dv = builder.matmul(pt, dy, false, flash.p, flash.o, nd_shape, node.ty, policy)?;
                adjoints[v.index()] = builder.add(adjoints[v.index()], dv, policy)?;

                // `P = softmax(logits)` -> `d_logits = P * (dP - rowsum(P * dP))`.
                let d_logits =
                    builder.softmax_deriv_2d(flash.p, dp, 1, seq_len, seq_len, node.ty, policy)?;

                // Causal mask (`P` is already zero on upper triangle, so `d_logits` is zero there,
                // and applying `lower_tri_mask` guarantees exact zeroing even for degenerate inputs).
                let d_s_scaled = if flash.causal {
                    let mask = builder.lower_tri_mask(flash.s_scaled, policy);
                    builder.mul(d_logits, SymVal::Node(mask), policy)?
                } else {
                    d_logits
                };

                // `S_scaled = scale * S` -> `dS = scale * d_s_scaled`.
                let ds = builder.scale(d_s_scaled, flash.scale, policy)?;

                // `S = Q @ K^T` -> `dQ = dS @ K`, `dK = dS^T @ Q`.
                let dq = builder.matmul(
                    ds,
                    SymVal::Node(pk),
                    false,
                    flash.s_scaled,
                    pk,
                    nd_shape,
                    node.ty,
                    policy,
                )?;
                adjoints[q.index()] = builder.add(adjoints[q.index()], dq, policy)?;

                let dst =
                    builder.transpose_2d(ds, flash.s_scaled, seq_len, seq_len, node.ty, policy)?;
                let dk = builder.matmul(
                    dst,
                    SymVal::Node(pq),
                    false,
                    flash.s_scaled,
                    pq,
                    nd_shape,
                    node.ty,
                    policy,
                )?;
                adjoints[k.index()] = builder.add(adjoints[k.index()], dk, policy)?;
            }
            ComputeOp::Worklist { .. } => {
                return Err(DiffError::NonDifferentiableOp);
            }
            ComputeOp::Fft2d { input, width, height, inverse } => {
                // Exact real-inner-product adjoint of the 2D DFT:
                //   F^T(dy) = (W * H) * F^{-1}(dy)
                //   (F^{-1})^T(dy) = (1 / (W * H)) * F(dy)
                let ndy = builder.materialize(dy, cloned_y)?;
                let adj_fft = builder.graph.fft2d(ndy, !inverse, policy);
                let n_elems = u32_to_f32(width) * u32_to_f32(height);
                let scale = if inverse { 1.0_f32 / n_elems } else { n_elems };
                let contrib = builder.scale(SymVal::Node(adj_fft), scale, policy)?;
                adjoints[input.index()] = builder.add(adjoints[input.index()], contrib, policy)?;
            }
            ComputeOp::Stencil2d { input, radius, boundary, .. } => {
                // Symmetric linear stencil operator: adjoint S^T = S.
                let contrib = match dy {
                    SymVal::Uniform { .. }
                        if matches!(boundary, BoundaryMode::Wrap | BoundaryMode::Neumann)
                            || radius == 1 =>
                    {
                        builder.simplifications += 1;
                        dy
                    }
                    SymVal::Zero { .. } | SymVal::Uniform { .. } | SymVal::Node(_) => {
                        let ndy = builder.materialize(dy, cloned_y)?;
                        SymVal::Node(builder.graph.stencil2d(ndy, radius, boundary, policy))
                    }
                };
                adjoints[input.index()] = builder.add(adjoints[input.index()], contrib, policy)?;
            }
            ComputeOp::FusedMapStencil { input, map_op, radius, boundary, .. } => {
                let in_node = graph.nodes()[input.index()];
                let px = primal_map[input.index()].ok_or(DiffError::InvalidNode)?;
                let d_mapped = match dy {
                    SymVal::Uniform { .. }
                        if matches!(boundary, BoundaryMode::Wrap | BoundaryMode::Neumann)
                            || radius == 1 =>
                    {
                        builder.simplifications += 1;
                        dy
                    }
                    SymVal::Zero { .. } | SymVal::Uniform { .. } | SymVal::Node(_) => {
                        let ndy = builder.materialize(dy, cloned_y)?;
                        SymVal::Node(builder.graph.stencil2d(ndy, radius, boundary, policy))
                    }
                };
                let contrib = match map_op {
                    ElemOp::Add => builder.scale(d_mapped, 2.0, policy)?,
                    ElemOp::Sub => SymVal::zero(in_node.shape, in_node.ty, policy),
                    ElemOp::Mul => {
                        let x_dm = builder.mul(SymVal::Node(px), d_mapped, policy)?;
                        builder.scale(x_dm, 2.0, policy)?
                    }
                    ElemOp::Scale(bits) => builder.scale(d_mapped, f32::from_bits(bits), policy)?,
                    ElemOp::Exp => {
                        let ex = builder.graph.exp(px, policy);
                        builder.mul(SymVal::Node(ex), d_mapped, policy)?
                    }
                    ElemOp::NegInfMask => {
                        let mask = builder.lower_tri_mask(px, policy);
                        builder.mul(d_mapped, SymVal::Node(mask), policy)?
                    }
                    ElemOp::Cast => {
                        if !node.ty.is_float() || !in_node.ty.is_float() {
                            return Err(DiffError::NonDifferentiableOp);
                        }
                        d_mapped
                    }
                };
                adjoints[input.index()] = builder.add(adjoints[input.index()], contrib, policy)?;
            }
        }
    }

    // 4. Materialize one gradient output per primal input and verify the resulting graph.
    let mut input_grads = LinearGuard::new(
        Vec::with_capacity(primal_inputs.len()),
        move |v: Vec<GradEntry>| v.drop_with(alloc),
    );
    for &(orig_id, cloned_input, primal_slot) in primal_inputs.iter() {
        let grad_sym = adjoints[orig_id.index()];
        let grad_node = builder.materialize(grad_sym, cloned_input)?;
        let output_index = builder.graph.outputs().len();
        builder.graph.add_output(grad_node);
        input_grads.push(GradEntry {
            primal_input: orig_id,
            cloned_input,
            primal_slot,
            grad_node,
            output_index,
        });
    }

    if input_grads.is_empty() {
        return Err(DiffError::EmptyGraph);
    }

    let verified = builder.graph.verify().map_err(map_graph_error)?;
    let simplifications = u32::try_from(builder.simplifications)
        .map_err(|_| DiffError::UnsupportedOp("simplification count overflow"))?;
    let builder = LinearGuard::dismiss(builder);
    builder.aux_nodes.free();
    Ok(ReverseDiffResult {
        graph: builder.graph,
        verified,
        primal_output,
        cotangent_slot,
        input_grads: LinearGuard::dismiss(input_grads),
        aux_inputs: builder.aux_inputs,
        simplifications,
    })
}

// ============================================================================
// Forward-Mode Symbolic Differentiation (JVP)
// ============================================================================

/// Performs forward-mode symbolic differentiation (JVP / dual-number graph transform) of `graph`,
/// returning a verified [`ComputeGraph`] whose outputs are `[primal_0, tangent_0, ...]` for every
/// output of `graph`.
///
/// Composes directly with [`differentiate_reverse`] (forward-over-reverse gives exact symbolic
/// Hessian-vector products `H(x) v` with zero numerical approximation).
pub fn differentiate_forward(
    graph: &ComputeGraph,
) -> Result<ForwardDiffResult, DiffError> using alloc: Alloc<'_> {
    if graph.nodes().is_empty() || graph.outputs().is_empty() {
        return Err(DiffError::EmptyGraph);
    }
    graph.verify().map_err(map_graph_error)?;

    let num_nodes = graph.nodes().len();
    let next_slot = u16::try_from(max_input_slot_plus_one(graph).ok_or(DiffError::InvalidNode)?)
        .map_err(|_| DiffError::UnsupportedOp("too many input slots"))?;
    let mut builder = LinearGuard::new(
        SymBuilder::new(next_slot),
        move |b: SymBuilder| b.drop_with(alloc),
    );

    let mut primal_map = LinearGuard::new(
        Vec::from_elem(None, num_nodes),
        move |v: Vec<Option<ComputeNodeId>>| v.drop_with(alloc),
    );
    let mut tangents = LinearGuard::new(
        Vec::with_capacity(num_nodes),
        move |v: Vec<SymVal>| v.drop_with(alloc),
    );
    for node in graph.nodes() {
        tangents.push(SymVal::zero(node.shape, node.ty, node.policy));
    }
    let mut tangent_inputs = LinearGuard::new(
        Vec::new(),
        move |v: Vec<TangentInputEntry>| v.drop_with(alloc),
    );

    for (idx, node) in graph.nodes().iter().enumerate() {
        let orig_id = ComputeNodeId(u32::try_from(idx).map_err(|_| DiffError::InvalidNode)?);
        if graph.is_dead(orig_id) {
            continue;
        }
        let policy = node.policy;
        let (primal_id, flash_info) = clone_primal_node(&mut builder, node, &primal_map)?;
        primal_map[idx] = Some(primal_id);

        let d_out = match node.op {
            ComputeOp::Input { slot, shape, ty } => {
                if ty.is_float() {
                    let t_slot = builder.alloc_slot()?;
                    let t_node = builder.graph.input(t_slot, shape, ty, policy);
                    tangent_inputs.push(TangentInputEntry {
                        primal_input: orig_id,
                        cloned_input: primal_id,
                        primal_slot: slot,
                        tangent_node: t_node,
                        tangent_slot: t_slot,
                    });
                    SymVal::Node(t_node)
                } else {
                    SymVal::zero(shape, ty, policy)
                }
            }
            ComputeOp::Map { inputs: [a, b], arity, kind, .. } => {
                let da = tangents[a.index()];
                let db = if arity == 2 { tangents[b.index()] } else { da };
                let pa = primal_map[a.index()].ok_or(DiffError::InvalidNode)?;
                match kind {
                    ElemOp::Add => builder.add(da, db, policy)?,
                    ElemOp::Sub => builder.sub(da, db, policy)?,
                    ElemOp::Mul => {
                        let pb = primal_map[b.index()].ok_or(DiffError::InvalidNode)?;
                        let t1 = builder.mul(da, SymVal::Node(pb), policy)?;
                        let t2 = builder.mul(SymVal::Node(pa), db, policy)?;
                        builder.add(t1, t2, policy)?
                    }
                    ElemOp::Scale(bits) => builder.scale(da, f32::from_bits(bits), policy)?,
                    ElemOp::Exp => builder.mul(SymVal::Node(primal_id), da, policy)?,
                    ElemOp::NegInfMask => {
                        let mask = builder.lower_tri_mask(pa, policy);
                        builder.mul(da, SymVal::Node(mask), policy)?
                    }
                    ElemOp::Cast => {
                        let src_ty = graph.nodes()[a.index()].ty;
                        if !node.ty.is_float() || !src_ty.is_float() {
                            return Err(DiffError::NonDifferentiableOp);
                        }
                        if node.ty == src_ty {
                            da
                        } else {
                            match da {
                                SymVal::Zero { shape, .. } => SymVal::zero(shape, node.ty, policy),
                                SymVal::Uniform { val, shape, .. } => {
                                    SymVal::uniform(val, shape, node.ty, policy)
                                }
                                SymVal::Node(nda) => {
                                    SymVal::Node(builder.graph.cast(nda, node.ty, policy))
                                }
                            }
                        }
                    }
                }
            }
            ComputeOp::MatMul { lhs, rhs, transpose_rhs, .. } => {
                let pa = primal_map[lhs.index()].ok_or(DiffError::InvalidNode)?;
                let pb = primal_map[rhs.index()].ok_or(DiffError::InvalidNode)?;
                let da = tangents[lhs.index()];
                let db = tangents[rhs.index()];
                // `d(A @ B) = dA @ B + A @ dB` (same `transpose_rhs` for both terms!).
                let t1 = builder.matmul(
                    da,
                    SymVal::Node(pb),
                    transpose_rhs,
                    pa,
                    pb,
                    node.shape,
                    node.ty,
                    policy,
                )?;
                let t2 = builder.matmul(
                    SymVal::Node(pa),
                    db,
                    transpose_rhs,
                    pa,
                    pb,
                    node.shape,
                    node.ty,
                    policy,
                )?;
                builder.add(t1, t2, policy)?
            }
            ComputeOp::Softmax { input, axis, rows, cols } => {
                let dx = tangents[input.index()];
                builder.softmax_deriv_2d(primal_id, dx, axis, rows, cols, node.ty, policy)?
            }
            ComputeOp::Reduce { input, op, axis } => {
                let dx = tangents[input.index()];
                let px = primal_map[input.index()].ok_or(DiffError::InvalidNode)?;
                match op {
                    MonoidOp::Add => {
                        if dx.is_zero() {
                            builder.simplifications += 1;
                            SymVal::zero(node.shape, node.ty, policy)
                        } else if let SymVal::Uniform { val, .. } = dx {
                            let axis_len =
                                u32_to_f32(graph.nodes()[input.index()].shape.dim(axis)
                                    .ok_or(DiffError::ShapeMismatch)?);
                            builder.simplifications += 1;
                            SymVal::uniform(val * axis_len, node.shape, node.ty, policy)
                        } else {
                            let ndx = builder.materialize(dx, px)?;
                            SymVal::Node(builder.graph.reduce(ndx, MonoidOp::Add, axis, policy))
                        }
                    }
                    MonoidOp::Mul => {
                        return Err(DiffError::UnsupportedOp(
                            "Reduce(Mul) forward derivative requires Div and Broadcast ops",
                        ));
                    }
                    MonoidOp::Min | MonoidOp::Max => {
                        return Err(DiffError::UnsupportedOp(
                            "Reduce(Min/Max) forward derivative requires ArgMax mask op",
                        ));
                    }
                }
            }
            ComputeOp::FusedMapReduce { input, map_op, reduce_op, axis } => {
                if reduce_op != MonoidOp::Add {
                    return Err(DiffError::UnsupportedOp(
                        "FusedMapReduce forward derivative supports MonoidOp::Add",
                    ));
                }
                let dx = tangents[input.index()];
                let px = primal_map[input.index()].ok_or(DiffError::InvalidNode)?;
                let mapped_tangent = match map_op {
                    ElemOp::Add => builder.scale(dx, 2.0, policy)?,
                    ElemOp::Sub => {
                        SymVal::zero(graph.nodes()[input.index()].shape, node.ty, policy)
                    }
                    ElemOp::Mul => {
                        let x_dx = builder.mul(SymVal::Node(px), dx, policy)?;
                        builder.scale(x_dx, 2.0, policy)?
                    }
                    ElemOp::Scale(bits) => builder.scale(dx, f32::from_bits(bits), policy)?,
                    ElemOp::Exp => {
                        let ex = builder.graph.exp(px, policy);
                        builder.mul(SymVal::Node(ex), dx, policy)?
                    }
                    ElemOp::NegInfMask => {
                        let mask = builder.lower_tri_mask(px, policy);
                        builder.mul(dx, SymVal::Node(mask), policy)?
                    }
                    ElemOp::Cast => {
                        if !node.ty.is_float() || !graph.nodes()[input.index()].ty.is_float() {
                            return Err(DiffError::NonDifferentiableOp);
                        }
                        dx
                    }
                };
                if mapped_tangent.is_zero() {
                    builder.simplifications += 1;
                    SymVal::zero(node.shape, node.ty, policy)
                } else {
                    let nmt = builder.materialize(mapped_tangent, px)?;
                    SymVal::Node(builder.graph.reduce(nmt, MonoidOp::Add, axis, policy))
                }
            }
            ComputeOp::FusedFlashAttention { q, k, v, seq_len, head_dim, .. } => {
                let flash = flash_info.as_ref().ok_or(DiffError::InvalidNode)?;
                let pq = primal_map[q.index()].ok_or(DiffError::InvalidNode)?;
                let pk = primal_map[k.index()].ok_or(DiffError::InvalidNode)?;
                let pv = primal_map[v.index()].ok_or(DiffError::InvalidNode)?;
                let dq = tangents[q.index()];
                let dk = tangents[k.index()];
                let dv = tangents[v.index()];
                let nn_shape = Shape::d2(seq_len, seq_len);
                let nd_shape = Shape::d2(seq_len, head_dim);

                // `dS = dQ @ K^T + Q @ dK^T`
                let ds1 =
                    builder.matmul(dq, SymVal::Node(pk), true, pq, pk, nn_shape, node.ty, policy)?;
                let ds2 =
                    builder.matmul(SymVal::Node(pq), dk, true, pq, pk, nn_shape, node.ty, policy)?;
                let ds = builder.add(ds1, ds2, policy)?;
                let ds_scaled = builder.scale(ds, flash.scale, policy)?;
                let d_logits = if flash.causal {
                    let mask = builder.lower_tri_mask(flash.s_scaled, policy);
                    builder.mul(ds_scaled, SymVal::Node(mask), policy)?
                } else {
                    ds_scaled
                };

                // `dP = softmax_jvp(P, d_logits)`
                let dp = builder
                    .softmax_deriv_2d(flash.p, d_logits, 1, seq_len, seq_len, node.ty, policy)?;

                // `dO = dP @ V + P @ dV`
                let do1 = builder.matmul(
                    dp,
                    SymVal::Node(pv),
                    false,
                    flash.p,
                    pv,
                    nd_shape,
                    node.ty,
                    policy,
                )?;
                let do2 = builder.matmul(
                    SymVal::Node(flash.p),
                    dv,
                    false,
                    flash.p,
                    pv,
                    nd_shape,
                    node.ty,
                    policy,
                )?;
                builder.add(do1, do2, policy)?
            }
            ComputeOp::Worklist { .. } => {
                return Err(DiffError::NonDifferentiableOp);
            }
            ComputeOp::Fft2d { input, inverse, .. } => {
                // Linear spectral operator: JVP(F(x)) = F(dx).
                let dx = tangents[input.index()];
                let px = primal_map[input.index()].ok_or(DiffError::InvalidNode)?;
                if dx.is_zero() {
                    builder.simplifications += 1;
                    SymVal::zero(node.shape, node.ty, policy)
                } else {
                    let ndx = builder.materialize(dx, px)?;
                    SymVal::Node(builder.graph.fft2d(ndx, inverse, policy))
                }
            }
            ComputeOp::Stencil2d { input, radius, boundary, .. } => {
                // Linear stencil operator: JVP(S(x)) = S(dx), and S(c * 1) = c * 1.
                let dx = tangents[input.index()];
                let px = primal_map[input.index()].ok_or(DiffError::InvalidNode)?;
                match dx {
                    SymVal::Zero { .. } => {
                        builder.simplifications += 1;
                        SymVal::zero(node.shape, node.ty, policy)
                    }
                    SymVal::Uniform { .. } => {
                        builder.simplifications += 1;
                        dx
                    }
                    SymVal::Node(_) => {
                        let ndx = builder.materialize(dx, px)?;
                        SymVal::Node(builder.graph.stencil2d(ndx, radius, boundary, policy))
                    }
                }
            }
            ComputeOp::FusedMapStencil { input, map_op, radius, boundary, .. } => {
                let dx = tangents[input.index()];
                let px = primal_map[input.index()].ok_or(DiffError::InvalidNode)?;
                let mapped_tangent = match map_op {
                    ElemOp::Add => builder.scale(dx, 2.0, policy)?,
                    ElemOp::Sub => {
                        SymVal::zero(graph.nodes()[input.index()].shape, node.ty, policy)
                    }
                    ElemOp::Mul => {
                        let x_dx = builder.mul(SymVal::Node(px), dx, policy)?;
                        builder.scale(x_dx, 2.0, policy)?
                    }
                    ElemOp::Scale(bits) => builder.scale(dx, f32::from_bits(bits), policy)?,
                    ElemOp::Exp => {
                        let ex = builder.graph.exp(px, policy);
                        builder.mul(SymVal::Node(ex), dx, policy)?
                    }
                    ElemOp::NegInfMask => {
                        let mask = builder.lower_tri_mask(px, policy);
                        builder.mul(dx, SymVal::Node(mask), policy)?
                    }
                    ElemOp::Cast => {
                        if !node.ty.is_float() || !graph.nodes()[input.index()].ty.is_float() {
                            return Err(DiffError::NonDifferentiableOp);
                        }
                        dx
                    }
                };
                match mapped_tangent {
                    SymVal::Zero { .. } => {
                        builder.simplifications += 1;
                        SymVal::zero(node.shape, node.ty, policy)
                    }
                    SymVal::Uniform { .. } => {
                        builder.simplifications += 1;
                        mapped_tangent
                    }
                    SymVal::Node(_) => {
                        let nmt = builder.materialize(mapped_tangent, px)?;
                        SymVal::Node(builder.graph.stencil2d(nmt, radius, boundary, policy))
                    }
                }
            }
        };

        tangents[idx] = d_out;
    }

    let mut outputs = LinearGuard::new(
        Vec::with_capacity(graph.outputs().len()),
        move |v: Vec<ForwardOutputEntry>| v.drop_with(alloc),
    );
    for &orig_out in graph.outputs() {
        let primal_node = primal_map[orig_out.index()].ok_or(DiffError::InvalidNode)?;
        let tangent_node = builder.materialize(tangents[orig_out.index()], primal_node)?;
        let primal_output_index = builder.graph.outputs().len();
        builder.graph.add_output(primal_node);
        let tangent_output_index = builder.graph.outputs().len();
        builder.graph.add_output(tangent_node);
        outputs.push(ForwardOutputEntry {
            original_output: orig_out,
            primal_node,
            tangent_node,
            primal_output_index,
            tangent_output_index,
        });
    }

    let verified = builder.graph.verify().map_err(map_graph_error)?;
    let simplifications = u32::try_from(builder.simplifications)
        .map_err(|_| DiffError::UnsupportedOp("simplification count overflow"))?;
    let builder = LinearGuard::dismiss(builder);
    builder.aux_nodes.free();
    Ok(ForwardDiffResult {
        graph: builder.graph,
        verified,
        tangent_inputs: LinearGuard::dismiss(tangent_inputs),
        outputs: LinearGuard::dismiss(outputs),
        aux_inputs: builder.aux_inputs,
        simplifications,
    })
}

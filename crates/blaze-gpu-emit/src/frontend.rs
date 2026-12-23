//! `#![no_std]` frontend lowering Blaze's compute surface syntax into a
//! verified [`ComputeGraph`], running bounded e-graph fusion, hardware schedule synthesis, and
//! automatic CPU/GPU placement.

use core::fmt;

use crate::gpu::{
    BoundaryMode, ComputeGraph, ComputeGraphError, ComputeNode, ComputeNodeId, ComputeOp, ElemOp,
    MonoidOp, NumericPolicy, ScalarTy, Shape,
};
use blaze_hw_probe::{
    HardwareProfile, ProblemSpec, SynthError, SynthGoal, SynthesizedSchedule, synthesize_schedule,
};
use blaze_own::cap::Vec;
use blaze_own::{Alloc, DropWith, LinearGuard};

use crate::diff::{CotangentSeed, DiffError, ReverseDiffResult, differentiate_reverse};
use crate::egraph::{RewriteStats, optimize_graph};
use crate::placement::{DeviceCostModel, Placement, PlacementDecision, choose_placement};

/// Fixed stack capacity for tensor variable bindings during parsing.
const MAX_BINDINGS: usize = 64;
/// Fixed stack capacity for dimension and scalar constant definitions during parsing.
const MAX_CONSTANTS: usize = 64;

/// Output of end-to-end compilation from surface compute syntax through e-graph fusion,
/// schedule synthesis, and device placement.
#[cfg_attr(not(blaze), derive(Debug))]
#[blaze::linear]
pub struct CompiledCompute {
    pub graph: ComputeGraph,
    pub policy: NumericPolicy,
    pub rewrite_stats: RewriteStats,
    pub schedule: Option<SynthesizedSchedule>,
    pub placement: PlacementDecision,
}

impl<'a> DropWith<Alloc<'a>> for CompiledCompute {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'a>) {
        self.graph.drop_with(alloc);
    }
}

impl CompiledCompute {
    #[blaze::consumes]
    pub fn free(self) using alloc: Alloc<'_> {
        self.drop_with(alloc);
    }
}

/// Typed frontend parse, lowering, or verification error.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FrontendError {
    /// Parser or gradient remapping scratch storage could not be allocated.
    Allocation(blaze_own::AllocFailure),
    /// Encountered unexpected syntax at `line`.
    UnexpectedToken { line: usize, expected: &'static str },
    /// Referenced an undeclared tensor, loop variable, or constant at `line`.
    UnknownIdentifier { line: usize },
    /// Encountered an unrecognized clause inside `with numeric(...)` at `line`.
    UnknownNumericOption { line: usize },
    /// Failed to parse an integer or floating-point literal at `line`.
    InvalidNumber { line: usize },
    /// Encountered an unrecognized scalar type name at `line`.
    UnknownScalarType { line: usize },
    /// Loop extents, indexing order, or rank did not match a supported compute op at `line`.
    UnsupportedShape { line: usize },
    /// Exceeded the fixed parser tensor-binding limit.
    TooManyBindings { max: usize },
    /// Exceeded the fixed parser constant-binding limit.
    TooManyConstants { max: usize },
    /// Source contained no lowered bindings or output.
    EmptyKernel,
    /// Lowered graph failed compute verification.
    InvalidGraph(ComputeGraphError),
    /// Symbolic autodiff lowering (`grad(out, inp)`) failed at `line`.
    DiffFailed { line: usize, error: DiffError },
}

impl fmt::Display for FrontendError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            Self::Allocation(error) => write!(f, "compute frontend allocation failed: {error}"),
            Self::UnexpectedToken { line, expected } => {
                write!(f, "compute frontend error on line {line}: expected {expected}")
            }
            Self::UnknownIdentifier { line } => {
                write!(f, "compute frontend error on line {line}: unknown identifier")
            }
            Self::UnknownNumericOption { line } => {
                write!(
                    f,
                    "compute frontend error on line {line}: unknown `with numeric(...)` option"
                )
            }
            Self::InvalidNumber { line } => {
                write!(f, "compute frontend error on line {line}: invalid numeric literal")
            }
            Self::UnknownScalarType { line } => {
                write!(f, "compute frontend error on line {line}: unknown scalar type")
            }
            Self::UnsupportedShape { line } => {
                write!(
                    f,
                    "compute frontend error on line {line}: unsupported shape or index pattern"
                )
            }
            Self::TooManyBindings { max } => {
                write!(f, "compute frontend error: exceeded max {max} tensor bindings")
            }
            Self::TooManyConstants { max } => {
                write!(f, "compute frontend error: exceeded max {max} constant bindings")
            }
            Self::EmptyKernel => f.write_str("compute frontend error: kernel produced no output"),
            Self::InvalidGraph(err) => {
                write!(f, "compute frontend graph verification failed: {err}")
            }
            Self::DiffFailed { line, error } => {
                write!(f, "compute frontend `grad(...)` failed on line {line}: {error}")
            }
        }
    }
}

impl core::error::Error for FrontendError {}

/// Parses Blaze's structured compute surface syntax directly into a verified [`ComputeGraph`].
///
/// Recognizes:
/// - Lexical `with numeric(acc = f32, reassociate, contract_fma, fast_exp = ulp(2), deterministic)`
///   contract headers (block-scoped `{ ... }` or flat header; defaults to [`NumericPolicy::STRICT`])
/// - Dimension and scalar constants (`N = 16, D = 8`, `scale = 0.35355338`)
/// - Tensor input declarations (`input q: [N, D] f32`, `input x: [16, 8] f32`)
/// - Parallel comprehensions (`for [i: N, j: N] { sum[d: D](q[i, d] * k[j, d]) * scale }`,
///   `for [i: M, j: N] { x[i, j] * scale }`, `for [i: M] { sum[j: N](y[i, j]) }`)
/// - Structured tensor builtins (`causal_mask(s)`, `softmax(s)`, `exp(x)`, `scale(x, c)`)
/// - Explicit `output <name>` or implicit last `let` binding as graph output.
pub fn parse_and_lower_compute(src: &str) -> Result<ComputeGraph, FrontendError>
    using alloc: Alloc<'_> {
    let mut graph = LinearGuard::new(ComputeGraph::new(), |g: ComputeGraph| g.drop_with(alloc));
    let mut ctx = LowerCtx::new(&mut graph);
    let mut parser = Parser::new(src);

    parse_block_items(&mut parser, &mut ctx, NumericPolicy::STRICT)?;

    let out_id = ctx.explicit_output.or(ctx.last_binding).ok_or(FrontendError::EmptyKernel)?;
    ctx.graph.set_output(out_id);
    ctx.graph.verify().map_err(FrontendError::InvalidGraph)?;
    Ok(LinearGuard::dismiss(graph))
}

/// Converts a probed [`HardwareProfile`] into a [`DeviceCostModel`] for CPU/GPU placement.
pub fn cost_model_from_profile(name: &'static str, profile: &HardwareProfile) -> DeviceCostModel {
    let peak_gflops = u32::try_from(profile.peak_compute_gflops()).unwrap_or(u32::MAX);
    let mem_bw_gb_s = profile.main_mem().map_or(0, |m| m.bandwidth_gb_s);
    let transfer_bw_gb_s = if profile.unified_memory { 0 } else { 32 };
    DeviceCostModel {
        name,
        launch_overhead_ns: profile.launch_overhead_ns,
        peak_gflops,
        mem_bw_gb_s,
        transfer_bw_gb_s,
        unified_memory: profile.unified_memory,
    }
}

/// Extracts the primary schedulable matrix/tiling [`ProblemSpec`] from a [`ComputeGraph`].
pub fn problem_spec_for_graph(graph: &ComputeGraph) -> Option<ProblemSpec> {
    // Prefer the graph's primary output node, then scan backward for the dominant tiled op.
    if let Some(&out_id) = graph.outputs().first() {
        if let Some(spec) = problem_spec_for_node(graph, out_id) {
            return Some(spec);
        }
    }
    let nodes = graph.nodes();
    for idx in (0..nodes.len()).rev() {
        let Ok(raw_id) = u32::try_from(idx) else { return None };
        let id = ComputeNodeId(raw_id);
        if graph.is_dead(id) {
            continue;
        }
        if let Some(spec) = problem_spec_for_node(graph, id) {
            return Some(spec);
        }
    }
    None
}

fn problem_spec_for_node(graph: &ComputeGraph, id: ComputeNodeId) -> Option<ProblemSpec> {
    let node = graph.node(id)?;
    let Ok(elem_bytes) = u8::try_from(node.ty.byte_width().clamp(1, 16)) else {
        return None;
    };
    match node.op {
        ComputeOp::FusedFlashAttention { seq_len, head_dim, .. } => {
            let goal = if seq_len <= 64 { SynthGoal::MinLatency } else { SynthGoal::MaxThroughput };
            Some(ProblemSpec {
                m: seq_len.max(1),
                n: seq_len.max(1),
                k: head_dim.max(1),
                elem_bytes,
                goal,
            })
        }
        ComputeOp::MatMul { m, n, k, .. } => {
            let goal = if m <= 64 { SynthGoal::MinLatency } else { SynthGoal::MaxThroughput };
            Some(ProblemSpec { m: m.max(1), n: n.max(1), k: k.max(1), elem_bytes, goal })
        }
        ComputeOp::FusedMapReduce { input, axis, .. } | ComputeOp::Reduce { input, axis, .. } => {
            let in_shape = graph.node(input)?.shape;
            let k = in_shape.dim(axis)?.max(1);
            let Ok(outer) = u32::try_from((in_shape.elem_count().strict_div(u64::from(k))).max(1)) else {
                return None;
            };
            Some(ProblemSpec { m: outer, n: 1, k, elem_bytes, goal: SynthGoal::MaxThroughput })
        }
        ComputeOp::Softmax { rows, cols, .. } => Some(ProblemSpec {
            m: rows.max(1),
            n: cols.max(1),
            k: cols.max(1),
            elem_bytes,
            goal: SynthGoal::MaxThroughput,
        }),
        ComputeOp::Map { .. } => {
            let [rows, cols, ..] = node.shape.dims;
            let m = rows.max(1);
            let n = if node.shape.rank >= 2 { cols.max(1) } else { 1 };
            Some(ProblemSpec { m, n, k: 1, elem_bytes, goal: SynthGoal::MaxThroughput })
        }
        ComputeOp::Fft2d { width, height, .. } => Some(ProblemSpec {
            m: height.max(1),
            n: width.max(1),
            k: width.max(height).max(1),
            elem_bytes,
            goal: SynthGoal::MaxThroughput,
        }),
        ComputeOp::Stencil2d { width, height, radius, .. }
        | ComputeOp::FusedMapStencil { width, height, radius, .. } => {
            let diam = crate::numeric::stencil_diameter(radius);
            Some(ProblemSpec {
                m: height.max(1),
                n: width.max(1),
                k: diam.pow(2),
                elem_bytes,
                goal: SynthGoal::MaxThroughput,
            })
        }
        ComputeOp::Input { .. } | ComputeOp::Worklist { .. } => None,
    }
}

/// Synthesizes a constraint-verified [`SynthesizedSchedule`] for `graph` on `profile`.
pub fn synthesize_graph_schedule(
    graph: &ComputeGraph,
    profile: &HardwareProfile,
) -> Result<SynthesizedSchedule, SynthError> {
    let spec = problem_spec_for_graph(graph).ok_or(SynthError::InvalidProblem)?;
    synthesize_schedule(spec, profile)
}

/// Compiles compute surface syntax end-to-end:
/// 1. Parses and lowers `src` into a verified [`ComputeGraph`]
/// 2. Runs bounded algebraic e-graph fusion ([`optimize_graph`])
/// 3. Computes CPU-vs-GPU placement ([`choose_placement`]) from calibrated profiles
/// 4. Synthesizes a constraint-verified hardware schedule ([`synthesize_schedule`]) for the chosen
///    target profile.
pub fn compile_end_to_end(
    src: &str,
    cpu_profile: &HardwareProfile,
    gpu_profile: &HardwareProfile,
) -> Result<CompiledCompute, FrontendError> using alloc: Alloc<'_> {
    let mut graph = LinearGuard::new(parse_and_lower_compute(src)?, |g: ComputeGraph| {
        g.drop_with(alloc);
    });
    let rewrite_stats = optimize_graph(&mut graph);
    graph.verify().map_err(FrontendError::InvalidGraph)?;

    let policy = graph
        .outputs()
        .first()
        .and_then(|&id| graph.node(id))
        .map_or(NumericPolicy::STRICT, |n| n.policy);

    let cpu_cost = cost_model_from_profile("probed-cpu", cpu_profile);
    let gpu_cost = cost_model_from_profile("probed-gpu", gpu_profile);
    let placement = choose_placement(&graph, &cpu_cost, &gpu_cost);

    let target_profile = match placement.chosen {
        Placement::Gpu | Placement::Npu => gpu_profile,
        Placement::Cpu => cpu_profile,
    };
    // Scheduling is optional. Call synthesize_graph_schedule for the specific
    // constraint that prevented a verified schedule on this profile.
    let schedule = match synthesize_graph_schedule(&graph, target_profile) {
        Ok(schedule) => Some(schedule),
        Err(SynthError::InvalidProblem
            | SynthError::MissingFastSram
            | SynthError::MissingMainMemory
            | SynthError::InvalidProfile
            | SynthError::NoFeasibleSchedule) => None,
    };

    Ok(CompiledCompute {
        graph: LinearGuard::dismiss(graph),
        policy,
        rewrite_stats,
        schedule,
        placement,
    })
}

// ============================================================================
// Fixed-capacity stack symbol tables & lowering state (zero parser allocations)
// ============================================================================

#[derive(Clone, Copy)]
enum ConstVal {
    Int(u32),
    Float(f32),
}

struct LowerCtx<'g, 'src> {
    graph: &'g mut ComputeGraph,
    bindings: [(&'src str, ComputeNodeId); MAX_BINDINGS],
    binding_len: usize,
    consts: [(&'src str, ConstVal); MAX_CONSTANTS],
    const_len: usize,
    next_slot: u16,
    last_binding: Option<ComputeNodeId>,
    explicit_output: Option<ComputeNodeId>,
}

impl<'g, 'src> LowerCtx<'g, 'src> {
    fn new(graph: &'g mut ComputeGraph) -> Self {
        Self {
            graph,
            bindings: [("", ComputeNodeId(0)); MAX_BINDINGS],
            binding_len: 0,
            consts: [("", ConstVal::Int(0)); MAX_CONSTANTS],
            const_len: 0,
            next_slot: 0,
            last_binding: None,
            explicit_output: None,
        }
    }

    fn take_slot(&mut self) -> Result<u16, FrontendError> {
        let slot = self.next_slot;
        self.next_slot = slot.checked_add(1).ok_or(FrontendError::TooManyBindings {
            max: usize::from(u16::MAX),
        })?;
        Ok(slot)
    }

    fn bind_node(&mut self, name: &'src str, id: ComputeNodeId) -> Result<(), FrontendError> {
        for slot in self.bindings.iter_mut().take(self.binding_len) {
            if slot.0 == name {
                slot.1 = id;
                return Ok(());
            }
        }
        let slot = self.bindings.get_mut(self.binding_len)
            .ok_or(FrontendError::TooManyBindings { max: MAX_BINDINGS })?;
        *slot = (name, id);
        self.binding_len = self.binding_len.strict_add(1);
        Ok(())
    }

    fn lookup_node(&self, name: &str) -> Option<ComputeNodeId> {
        self.bindings.iter().take(self.binding_len).rev()
            .find(|(k, _)| *k == name)
            .map(|(_, id)| *id)
    }

    fn bind_const(&mut self, name: &'src str, val: ConstVal) -> Result<(), FrontendError> {
        for slot in self.consts.iter_mut().take(self.const_len) {
            if slot.0 == name {
                slot.1 = val;
                return Ok(());
            }
        }
        let slot = self.consts.get_mut(self.const_len)
            .ok_or(FrontendError::TooManyConstants { max: MAX_CONSTANTS })?;
        *slot = (name, val);
        self.const_len = self.const_len.strict_add(1);
        Ok(())
    }

    fn lookup_int_const(&self, name: &str) -> Option<u32> {
        self.consts.iter().take(self.const_len).rev().find_map(|(k, v)| {
            if *k == name {
                match *v {
                    ConstVal::Int(n) => Some(n),
                    ConstVal::Float(_) => None,
                }
            } else {
                None
            }
        })
    }

    fn lookup_float_const(&self, name: &str) -> Option<f32> {
        self.consts.iter().take(self.const_len).rev().find_map(|(k, v)| {
            if *k == name {
                match *v {
                    ConstVal::Float(f) => Some(f),
                    ConstVal::Int(n) => Some(crate::numeric::u32_to_f32(n)),
                }
            } else {
                None
            }
        })
    }
}

// ============================================================================
// Token cursor over `&str`
// ============================================================================

fn number_at<T, E>(parsed: Result<T, E>, line: usize) -> Result<T, FrontendError> {
    let Ok(value) = parsed else { return Err(FrontendError::InvalidNumber { line }) };
    Ok(value)
}

#[derive(Clone, Copy)]
struct Parser<'src> {
    src: &'src str,
    pos: usize,
    line: usize,
}

impl<'src> Parser<'src> {
    const fn new(src: &'src str) -> Self {
        Self { src, pos: 0, line: 1 }
    }

    #[inline]
    fn bytes(&self) -> &'src [u8] {
        self.src.as_bytes()
    }

    #[inline]
    fn is_eof(&self) -> bool {
        self.pos >= self.src.len()
    }

    #[inline]
    fn peek(&self) -> Option<u8> {
        self.bytes().get(self.pos).copied()
    }

    // Every advance consumes a matched prefix of src. The byte offset and
    // one-based line number are at most isize::MAX and isize::MAX + 1.
    fn skip_ws(&mut self) {
        let bytes = self.bytes();
        loop {
            while let Some(byte) = self.peek() {
                match byte {
                    b' ' | b'\t' | b'\r' => self.pos = self.pos.strict_add(1),
                    b'\n' => {
                        self.pos = self.pos.strict_add(1);
                        self.line = self.line.strict_add(1);
                    }
                    _ => break,
                }
            }
            if bytes.get(self.pos..).is_some_and(|tail| tail.starts_with(b"//")) {
                self.pos = self.pos.strict_add(2);
                while self.peek().is_some_and(|b| b != b'\n') {
                    self.pos = self.pos.strict_add(1);
                }
                continue;
            }
            break;
        }
    }

    fn eat_byte(&mut self, expected: u8) -> bool {
        self.skip_ws();
        if self.peek() == Some(expected) {
            self.pos = self.pos.strict_add(1);
            true
        } else {
            false
        }
    }

    fn expect_byte(&mut self, byte: u8, expected: &'static str) -> Result<(), FrontendError> {
        if self.eat_byte(byte) {
            Ok(())
        } else {
            Err(FrontendError::UnexpectedToken { line: self.line, expected })
        }
    }

    fn starts_with_kw(&mut self, kw: &str) -> bool {
        self.skip_ws();
        let Some(rest) = self.src.get(self.pos..) else { return false };
        if !rest.starts_with(kw) {
            return false;
        }
        match rest.as_bytes().get(kw.len()).copied() {
            Some(b) if is_ident_continue(b) => false,
            Some(_) | None => true,
        }
    }

    fn eat_kw(&mut self, kw: &str) -> bool {
        if self.starts_with_kw(kw) {
            self.pos = self.pos.strict_add(kw.len());
            true
        } else {
            false
        }
    }

    fn expect_kw(&mut self, kw: &'static str) -> Result<(), FrontendError> {
        if self.eat_kw(kw) {
            Ok(())
        } else {
            Err(FrontendError::UnexpectedToken { line: self.line, expected: kw })
        }
    }

    fn parse_ident(&mut self) -> Result<&'src str, FrontendError> {
        self.skip_ws();
        let start = self.pos;
        let bytes = self.bytes();
        let Some(&first) = bytes.get(start) else {
            return Err(FrontendError::UnexpectedToken { line: self.line, expected: "identifier" });
        };
        if !is_ident_start(first) {
            return Err(FrontendError::UnexpectedToken { line: self.line, expected: "identifier" });
        }
        self.pos = self.pos.strict_add(1);
        while self.peek().is_some_and(is_ident_continue) {
            self.pos = self.pos.strict_add(1);
        }
        self.src.get(start..self.pos).ok_or(FrontendError::UnexpectedToken {
            line: self.line,
            expected: "identifier",
        })
    }

    fn peek_number_start(&mut self) -> bool {
        self.skip_ws();
        let bytes = self.bytes();
        match bytes.get(self.pos).copied() {
            Some(b'0'..=b'9') => true,
            Some(b'-' | b'+') => matches!(bytes.get(self.pos.strict_add(1)).copied(), Some(b'0'..=b'9')),
            Some(_) | None => false,
        }
    }

    fn parse_number_token(&mut self) -> Result<(&'src str, bool), FrontendError> {
        self.skip_ws();
        let start = self.pos;
        let bytes = self.bytes();
        let mut is_float = false;

        if matches!(bytes.get(self.pos).copied(), Some(b'-' | b'+')) {
            is_float = true;
            self.pos = self.pos.strict_add(1);
        }
        let digits_start = self.pos;
        while self.peek().is_some_and(|b| b.is_ascii_digit()) {
            self.pos = self.pos.strict_add(1);
        }
        if self.pos == digits_start {
            return Err(FrontendError::InvalidNumber { line: self.line });
        }
        if self.peek() == Some(b'.') {
            is_float = true;
            self.pos = self.pos.strict_add(1);
            while self.peek().is_some_and(|b| b.is_ascii_digit()) {
                self.pos = self.pos.strict_add(1);
            }
        }
        if matches!(self.peek(), Some(b'e' | b'E')) {
            is_float = true;
            self.pos = self.pos.strict_add(1);
            if matches!(self.peek(), Some(b'-' | b'+')) {
                self.pos = self.pos.strict_add(1);
            }
            let exp_start = self.pos;
            while self.peek().is_some_and(|b| b.is_ascii_digit()) {
                self.pos = self.pos.strict_add(1);
            }
            if self.pos == exp_start {
                return Err(FrontendError::InvalidNumber { line: self.line });
            }
        }
        let token = self.src.get(start..self.pos)
            .ok_or(FrontendError::InvalidNumber { line: self.line })?;
        Ok((token, is_float))
    }

    fn parse_u32(&mut self) -> Result<u32, FrontendError> {
        let line = self.line;
        let (tok, is_float) = self.parse_number_token()?;
        if is_float {
            return Err(FrontendError::InvalidNumber { line });
        }
        number_at(tok.parse::<u32>(), line)
    }

    fn parse_f32(&mut self) -> Result<f32, FrontendError> {
        let line = self.line;
        let (tok, _) = self.parse_number_token()?;
        number_at(tok.parse::<f32>(), line)
    }

    fn parse_dim(&mut self, ctx: &LowerCtx<'_, 'src>) -> Result<u32, FrontendError> {
        let line = self.line;
        if self.peek_number_start() {
            self.parse_u32()
        } else {
            let name = self.parse_ident()?;
            ctx.lookup_int_const(name).ok_or(FrontendError::UnknownIdentifier { line })
        }
    }

    fn parse_scalar_f32(&mut self, ctx: &LowerCtx<'_, 'src>) -> Result<f32, FrontendError> {
        let line = self.line;
        if self.peek_number_start() {
            self.parse_f32()
        } else {
            let name = self.parse_ident()?;
            ctx.lookup_float_const(name).ok_or(FrontendError::UnknownIdentifier { line })
        }
    }

    fn parse_scalar_ty(&mut self) -> Result<ScalarTy, FrontendError> {
        let line = self.line;
        let name = self.parse_ident()?;
        match name {
            "f16" => Ok(ScalarTy::F16),
            "bf16" => Ok(ScalarTy::Bf16),
            "fp8" => Ok(ScalarTy::Fp8),
            "f32" => Ok(ScalarTy::F32),
            "f64" => Ok(ScalarTy::F64),
            "i8" => Ok(ScalarTy::I8),
            "i16" => Ok(ScalarTy::I16),
            "i32" => Ok(ScalarTy::I32),
            "i64" => Ok(ScalarTy::I64),
            "u8" => Ok(ScalarTy::U8),
            "u16" => Ok(ScalarTy::U16),
            "u32" => Ok(ScalarTy::U32),
            "u64" => Ok(ScalarTy::U64),
            "bool" => Ok(ScalarTy::Bool),
            _ => Err(FrontendError::UnknownScalarType { line }),
        }
    }

    fn parse_bool(&mut self) -> Result<bool, FrontendError> {
        let line = self.line;
        match self.parse_ident()? {
            "true" => Ok(true),
            "false" => Ok(false),
            _ => Err(FrontendError::UnexpectedToken { line, expected: "`true` or `false`" }),
        }
    }
}

#[inline]
const fn is_ident_start(b: u8) -> bool {
    b.is_ascii_alphabetic() || b == b'_'
}

#[inline]
const fn is_ident_continue(b: u8) -> bool {
    b.is_ascii_alphanumeric() || b == b'_'
}

// ============================================================================
// Statement & Numeric Contract parsing
// ============================================================================

fn parse_block_items<'src>(
    p: &mut Parser<'src>,
    ctx: &mut LowerCtx<'_, 'src>,
    mut policy: NumericPolicy,
) -> Result<(), FrontendError> using alloc: Alloc<'_> {
    let mut scopes = LinearGuard::new(Vec::new(), |v: Vec<NumericPolicy>| v.drop_with(alloc));
    loop {
        p.skip_ws();
        while p.eat_byte(b';') {
            p.skip_ws();
        }
        if p.is_eof() {
            if !scopes.is_empty() {
                return Err(FrontendError::UnexpectedToken { line: p.line, expected: "`}`" });
            }
            return Ok(());
        }
        if p.eat_byte(b'}') {
            policy = scopes.pop().ok_or(FrontendError::UnexpectedToken {
                line: p.line,
                expected: "statement",
            })?;
        } else if p.eat_kw("with") {
            let new_policy = parse_with_numeric(p)?;
            if p.eat_byte(b'{') {
                scopes.try_push(policy).map_err(|err| FrontendError::Allocation(err.why))?;
            }
            policy = new_policy;
        } else if p.eat_kw("input") {
            parse_input_decl(p, ctx, policy)?;
        } else if p.eat_kw("let") {
            let name = p.parse_ident()?;
            p.expect_byte(b'=', "`=`")?;
            let id = parse_expr(p, ctx, policy)?;
            ctx.bind_node(name, id)?;
            ctx.last_binding = Some(id);
        } else if p.eat_kw("output") {
            let line = p.line;
            let name = p.parse_ident()?;
            let id = ctx.lookup_node(name).ok_or(FrontendError::UnknownIdentifier { line })?;
            ctx.explicit_output = Some(id);
        } else if p.eat_kw("const") {
            parse_const_decls(p, ctx)?;
        } else {
            // Bare constant definition(s): `N = 16, D = 8` or `scale = 0.35355338`.
            parse_const_decls(p, ctx)?;
        }
    }
}

fn parse_with_numeric(p: &mut Parser<'_>) -> Result<NumericPolicy, FrontendError> {
    p.expect_kw("numeric")?;
    p.expect_byte(b'(', "`(`")?;

    let mut reassociate = false;
    let mut contract_fma = false;
    let mut fast_exp_ulp: u8 = 0;
    let mut accum = ScalarTy::F32;
    let mut deterministic_explicit: Option<bool> = None;

    p.skip_ws();
    while !p.eat_byte(b')') {
        let line = p.line;
        let opt = p.parse_ident()?;
        match opt {
            "reassociate" => {
                reassociate = if p.eat_byte(b'=') { p.parse_bool()? } else { true };
            }
            "contract_fma" => {
                contract_fma = if p.eat_byte(b'=') { p.parse_bool()? } else { true };
            }
            "deterministic" => {
                let val = if p.eat_byte(b'=') { p.parse_bool()? } else { true };
                deterministic_explicit = Some(val);
            }
            "non_deterministic" => {
                deterministic_explicit = Some(false);
            }
            "acc" | "accum" => {
                p.expect_byte(b'=', "`=`")?;
                accum = p.parse_scalar_ty()?;
            }
            "fast_exp" => {
                p.expect_byte(b'=', "`=`")?;
                let ulp_val = if p.eat_kw("ulp") {
                    p.expect_byte(b'(', "`(`")?;
                    let v = p.parse_u32()?;
                    p.expect_byte(b')', "`)`")?;
                    v
                } else {
                    p.parse_u32()?
                };
                fast_exp_ulp = number_at(u8::try_from(ulp_val), line)?;
            }
            _ => return Err(FrontendError::UnknownNumericOption { line }),
        }
        p.skip_ws();
        if !p.eat_byte(b',') {
            p.expect_byte(b')', "`)` or `,`")?;
            break;
        }
    }

    let deterministic = match deterministic_explicit {
        Some(v) => v,
        None => !reassociate,
    };

    Ok(NumericPolicy { reassociate, contract_fma, fast_exp_ulp, deterministic, accum })
}

fn parse_const_decls<'src>(
    p: &mut Parser<'src>,
    ctx: &mut LowerCtx<'_, 'src>,
) -> Result<(), FrontendError> {
    loop {
        let name = p.parse_ident()?;
        p.expect_byte(b'=', "`=`")?;
        let line = p.line;
        let (tok, is_float) = p.parse_number_token()?;
        let val = if is_float {
            ConstVal::Float(number_at(tok.parse::<f32>(), line)?)
        } else {
            ConstVal::Int(number_at(tok.parse::<u32>(), line)?)
        };
        ctx.bind_const(name, val)?;
        if !p.eat_byte(b',') {
            break;
        }
    }
    Ok(())
}

fn parse_input_decl<'src>(
    p: &mut Parser<'src>,
    ctx: &mut LowerCtx<'_, 'src>,
    policy: NumericPolicy,
) -> Result<(), FrontendError> using alloc: Alloc<'_> {
    let name = p.parse_ident()?;
    p.expect_byte(b':', "`:`")?;
    let shape = if p.eat_byte(b'[') {
        let mut dims = [1u32; 4];
        let mut rank = 0usize;
        let line = p.line;
        loop {
            let slot = dims.get_mut(rank).ok_or(FrontendError::UnsupportedShape { line })?;
            *slot = p.parse_dim(ctx)?;
            rank = rank.strict_add(1);
            if !p.eat_byte(b',') {
                break;
            }
        }
        p.expect_byte(b']', "`]`")?;
        let Ok(rank) = u8::try_from(rank) else {
            return Err(FrontendError::UnsupportedShape { line });
        };
        Shape { dims, rank }
    } else {
        Shape::scalar()
    };
    let ty = p.parse_scalar_ty()?;
    let slot = ctx.take_slot()?;
    let id = ctx.graph.input(slot, shape, ty, policy);
    ctx.bind_node(name, id)?;
    Ok(())
}

// ============================================================================
// Expression & Parallel Comprehension lowering
// ============================================================================

fn parse_expr<'src>(
    p: &mut Parser<'src>,
    ctx: &mut LowerCtx<'_, 'src>,
    policy: NumericPolicy,
) -> Result<ComputeNodeId, FrontendError> using alloc: Alloc<'_> {
    if p.eat_kw("for") {
        return parse_for_comprehension(p, ctx, policy);
    }

    let line = p.line;
    let ident = p.parse_ident()?;
    let mut node_id = if p.eat_byte(b'(') {
        parse_builtin_call(p, ctx, policy, ident, line)?
    } else {
        ctx.lookup_node(ident).ok_or(FrontendError::UnknownIdentifier { line })?
    };

    // Optional infix scaling or elementwise binary op (`s * 0.35355338`, `a + b`, etc.).
    p.skip_ws();
    if let Some(op_byte @ (b'*' | b'+' | b'-')) = p.peek() {
        // Peek ahead only when not followed by newline starting a new statement.
        p.pos = p.pos.strict_add(1);
        node_id = lower_infix_tensor_op(p, ctx, policy, node_id, op_byte)?;
    }

    Ok(node_id)
}

fn lower_infix_tensor_op<'src>(
    p: &mut Parser<'src>,
    ctx: &mut LowerCtx<'_, 'src>,
    policy: NumericPolicy,
    lhs: ComputeNodeId,
    op_byte: u8,
) -> Result<ComputeNodeId, FrontendError> using alloc: Alloc<'_> {
    let line = p.line;
    if op_byte == b'*' {
        if p.peek_number_start() {
            let factor = p.parse_f32()?;
            return Ok(ctx.graph.scale(lhs, factor, policy));
        }
        let rhs_name = p.parse_ident()?;
        if let Some(factor) = ctx.lookup_float_const(rhs_name) {
            return Ok(ctx.graph.scale(lhs, factor, policy));
        }
        let rhs = ctx.lookup_node(rhs_name).ok_or(FrontendError::UnknownIdentifier { line })?;
        return Ok(ctx.graph.map_binary(lhs, rhs, ElemOp::Mul, policy));
    }

    let rhs_name = p.parse_ident()?;
    let rhs = ctx.lookup_node(rhs_name).ok_or(FrontendError::UnknownIdentifier { line })?;
    let elem_op = match op_byte {
        b'+' => ElemOp::Add,
        b'-' => ElemOp::Sub,
        _ => return Err(FrontendError::UnexpectedToken { line, expected: "`+`, `-`, or `*`" }),
    };
    Ok(ctx.graph.map_binary(lhs, rhs, elem_op, policy))
}

fn parse_builtin_call<'src>(
    p: &mut Parser<'src>,
    ctx: &mut LowerCtx<'_, 'src>,
    policy: NumericPolicy,
    name: &'src str,
    line: usize,
) -> Result<ComputeNodeId, FrontendError> using alloc: Alloc<'_> {
    match name {
        "causal_mask" => {
            let arg = parse_arg_node(p, ctx)?;
            p.expect_byte(b')', "`)`")?;
            Ok(ctx.graph.causal_mask(arg, policy))
        }
        "exp" => {
            let arg = parse_arg_node(p, ctx)?;
            p.expect_byte(b')', "`)`")?;
            Ok(ctx.graph.exp(arg, policy))
        }
        "scale" => {
            let arg = parse_arg_node(p, ctx)?;
            p.expect_byte(b',', "`,`")?;
            let factor = p.parse_scalar_f32(ctx)?;
            p.expect_byte(b')', "`)`")?;
            Ok(ctx.graph.scale(arg, factor, policy))
        }
        "softmax" => {
            let arg = parse_arg_node(p, ctx)?;
            let default_axis = ctx.graph.node(arg).map_or(0, |n| n.shape.rank.saturating_sub(1));
            let axis = if p.eat_byte(b',') {
                if p.eat_kw("axis") {
                    p.expect_byte(b'=', "`=`")?;
                }
                number_at(u8::try_from(p.parse_u32()?), line)?
            } else {
                default_axis
            };
            p.expect_byte(b')', "`)`")?;
            Ok(ctx.graph.softmax(arg, axis, policy))
        }
        "matmul" | "matmul_t" => {
            let lhs = parse_arg_node(p, ctx)?;
            p.expect_byte(b',', "`,`")?;
            let rhs = parse_arg_node(p, ctx)?;
            p.expect_byte(b')', "`)`")?;
            Ok(ctx.graph.matmul(lhs, rhs, name == "matmul_t", policy))
        }
        "sum" | "max" | "min" | "mul" | "prod" => {
            let monoid =
                parse_monoid_name(name).ok_or(FrontendError::UnknownIdentifier { line })?;
            let arg = parse_arg_node(p, ctx)?;
            let default_axis = ctx.graph.node(arg).map_or(0, |n| n.shape.rank.saturating_sub(1));
            let axis = if p.eat_byte(b',') {
                if p.eat_kw("axis") {
                    p.expect_byte(b'=', "`=`")?;
                }
                number_at(u8::try_from(p.parse_u32()?), line)?
            } else {
                default_axis
            };
            p.expect_byte(b')', "`)`")?;
            Ok(ctx.graph.reduce(arg, monoid, axis, policy))
        }
        "fft2d" | "ifft2d" => {
            let arg = parse_arg_node(p, ctx)?;
            p.expect_byte(b')', "`)`")?;
            Ok(ctx.graph.fft2d(arg, name == "ifft2d", policy))
        }
        "stencil2d" => {
            let arg = parse_arg_node(p, ctx)?;
            let mut radius: u8 = 1;
            let mut boundary = BoundaryMode::Neumann;
            let mut pos_idx = 0u8;
            while p.eat_byte(b',') {
                p.skip_ws();
                if p.peek() == Some(b')') {
                    break;
                }
                if p.eat_kw("radius") {
                    p.expect_byte(b'=', "`=`")?;
                    radius = number_at(u8::try_from(p.parse_u32()?), line)?;
                } else if p.eat_kw("boundary") {
                    p.expect_byte(b'=', "`=`")?;
                    boundary = parse_boundary_mode(p)?;
                } else if pos_idx == 0 && p.peek_number_start() {
                    radius = number_at(u8::try_from(p.parse_u32()?), line)?;
                } else {
                    boundary = parse_boundary_mode(p)?;
                }
                pos_idx = pos_idx.saturating_add(1);
            }
            p.expect_byte(b')', "`)`")?;
            Ok(ctx.graph.stencil2d(arg, radius, boundary, policy))
        }
        "grad" => {
            let out_id = parse_arg_node(p, ctx)?;
            p.expect_byte(b',', "`,`")?;
            let inp_id = parse_arg_node(p, ctx)?;
            p.expect_byte(b')', "`)`")?;
            lower_grad_builtin(ctx, out_id, inp_id, line)
        }
        _ => Err(FrontendError::UnknownIdentifier { line }),
    }
}

fn parse_boundary_mode(p: &mut Parser<'_>) -> Result<BoundaryMode, FrontendError> {
    let line = p.line;
    match p.parse_ident()? {
        "clamp" => Ok(BoundaryMode::Clamp),
        "wrap" => Ok(BoundaryMode::Wrap),
        "neumann" => Ok(BoundaryMode::Neumann),
        _ => {
            Err(FrontendError::UnexpectedToken { line, expected: "`clamp`, `wrap`, or `neumann`" })
        }
    }
}

fn remap_compute_op(op: ComputeOp, remap: &[Option<ComputeNodeId>]) -> Option<ComputeOp> {
    let r = |id: ComputeNodeId| remap.get(id.index()).copied().flatten();
    Some(match op {
        ComputeOp::Input { .. } => op,
        ComputeOp::Map { inputs: [a, b], arity, kind, space } => ComputeOp::Map {
            inputs: [r(a)?, if arity == 2 { r(b)? } else { r(a)? }],
            arity,
            kind,
            space,
        },
        ComputeOp::MatMul { lhs, rhs, m, n, k, transpose_rhs } => {
            ComputeOp::MatMul { lhs: r(lhs)?, rhs: r(rhs)?, m, n, k, transpose_rhs }
        }
        ComputeOp::Softmax { input, axis, rows, cols } => {
            ComputeOp::Softmax { input: r(input)?, axis, rows, cols }
        }
        ComputeOp::Reduce { input, op, axis } => ComputeOp::Reduce { input: r(input)?, op, axis },
        ComputeOp::FusedFlashAttention {
            q,
            k,
            v,
            seq_len,
            head_dim,
            causal,
            tile_k,
            scale_bits,
        } => ComputeOp::FusedFlashAttention {
            q: r(q)?,
            k: r(k)?,
            v: r(v)?,
            seq_len,
            head_dim,
            causal,
            tile_k,
            scale_bits,
        },
        ComputeOp::FusedMapReduce { input, map_op, reduce_op, axis } => {
            ComputeOp::FusedMapReduce { input: r(input)?, map_op, reduce_op, axis }
        }
        ComputeOp::Worklist { initial, max_waves, capacity } => {
            ComputeOp::Worklist { initial: r(initial)?, max_waves, capacity }
        }
        ComputeOp::Fft2d { input, width, height, inverse } => {
            ComputeOp::Fft2d { input: r(input)?, width, height, inverse }
        }
        ComputeOp::Stencil2d { input, width, height, radius, boundary } => {
            ComputeOp::Stencil2d { input: r(input)?, width, height, radius, boundary }
        }
        ComputeOp::FusedMapStencil { input, map_op, width, height, radius, boundary } => {
            ComputeOp::FusedMapStencil { input: r(input)?, map_op, width, height, radius, boundary }
        }
    })
}

fn lower_grad_builtin(
    ctx: &mut LowerCtx<'_, '_>,
    out_id: ComputeNodeId,
    inp_id: ComputeNodeId,
    line: usize,
) -> Result<ComputeNodeId, FrontendError> using alloc: Alloc<'_> {
    ctx.graph.set_output(out_id);
    let rev = differentiate_reverse(ctx.graph, out_id, CotangentSeed::Unit)
        .map_err(|error| FrontendError::DiffFailed { line, error })?;
    let rev = LinearGuard::new(rev, |r: ReverseDiffResult| r.drop_with(alloc));
    let grad_in_rev = rev
        .grad_of(inp_id)
        .ok_or(FrontendError::DiffFailed { line, error: DiffError::InvalidNode })?;

    let invalid = FrontendError::DiffFailed { line, error: DiffError::InvalidNode };
    let mut slot_to_existing = LinearGuard::new(
        Vec::try_from_elem(None, usize::from(ctx.next_slot)).map_err(FrontendError::Allocation)?,
        |v: Vec<Option<ComputeNodeId>>| v.drop_with(alloc),
    );
    for (idx, node) in ctx.graph.nodes().iter().enumerate() {
        if let ComputeOp::Input { slot, .. } = node.op {
            let s = usize::from(slot);
            let entry = slot_to_existing.as_mut_slice().get_mut(s).ok_or(invalid)?;
            let Ok(index) = u32::try_from(idx) else { return Err(invalid) };
            *entry = Some(ComputeNodeId(index));
        }
    }

    let rev_nodes = rev.graph.nodes();
    let mut remap = LinearGuard::new(
        Vec::try_from_elem(None, rev_nodes.len()).map_err(FrontendError::Allocation)?,
        |v: Vec<Option<ComputeNodeId>>| v.drop_with(alloc),
    );
    // Reverse differentiation produces every input's gradient. Mark the requested
    // gradient's ancestors in verified topological order so auxiliary constants
    // used only by other gradients cannot cause a spurious refusal.
    *remap.as_mut_slice().get_mut(grad_in_rev.index()).ok_or(invalid)? = Some(grad_in_rev);
    for (idx, node) in rev_nodes.iter().enumerate().rev() {
        if remap.get(idx).ok_or(invalid)?.is_some() {
            let mut marked = Ok(());
            node.op.for_each_input(|input| {
                match remap.as_mut_slice().get_mut(input.index()) {
                    Some(entry) => *entry = Some(input),
                    None => marked = Err(invalid),
                }
            });
            marked?;
        }
    }
    for (idx, node) in rev_nodes.iter().enumerate() {
        if remap.get(idx).ok_or(invalid)?.is_none() {
            continue;
        }
        let mapped = match node.op {
            ComputeOp::Input { slot, .. } => {
                let s = usize::from(slot);
                if let Some(&Some(existing)) = slot_to_existing.get(s) {
                    existing
                } else {
                    // The frontend returns a bare graph without auxiliary initializers.
                    return Err(FrontendError::DiffFailed {
                        line,
                        error: DiffError::UnsupportedOp("grad requires an auxiliary input"),
                    });
                }
            }
            ComputeOp::Map { .. }
            | ComputeOp::MatMul { .. }
            | ComputeOp::Softmax { .. }
            | ComputeOp::Reduce { .. }
            | ComputeOp::FusedFlashAttention { .. }
            | ComputeOp::FusedMapReduce { .. }
            | ComputeOp::Worklist { .. }
            | ComputeOp::Fft2d { .. }
            | ComputeOp::Stencil2d { .. }
            | ComputeOp::FusedMapStencil { .. } => {
                let remapped_op = remap_compute_op(node.op, remap.as_slice()).ok_or(invalid)?;
                ctx.graph.push_node(ComputeNode {
                    op: remapped_op,
                    shape: node.shape,
                    ty: node.ty,
                    policy: node.policy,
                })
            }
        };
        *remap.as_mut_slice().get_mut(idx).ok_or(invalid)? = Some(mapped);
    }

    remap.get(grad_in_rev.index()).copied().flatten().ok_or(invalid)
}

fn parse_arg_node<'src>(
    p: &mut Parser<'src>,
    ctx: &LowerCtx<'_, 'src>,
) -> Result<ComputeNodeId, FrontendError> {
    let line = p.line;
    let name = p.parse_ident()?;
    ctx.lookup_node(name).ok_or(FrontendError::UnknownIdentifier { line })
}

#[derive(Clone, Copy)]
struct LoopDim<'src> {
    var: &'src str,
    extent: u32,
}

#[derive(Clone, Copy)]
struct IndexedRef<'src> {
    node: ComputeNodeId,
    indices: [&'src str; 4],
    rank: usize,
}

fn parse_indexed_ref<'src>(
    p: &mut Parser<'src>,
    ctx: &LowerCtx<'_, 'src>,
) -> Result<IndexedRef<'src>, FrontendError> {
    let line = p.line;
    let name = p.parse_ident()?;
    let node = ctx.lookup_node(name).ok_or(FrontendError::UnknownIdentifier { line })?;
    p.expect_byte(b'[', "`[`")?;
    let mut indices = [""; 4];
    let mut rank = 0usize;
    loop {
        let slot = indices.get_mut(rank).ok_or(FrontendError::UnsupportedShape { line })?;
        *slot = p.parse_ident()?;
        rank = rank.strict_add(1);
        if !p.eat_byte(b',') {
            break;
        }
    }
    p.expect_byte(b']', "`]`")?;
    Ok(IndexedRef { node, indices, rank })
}

fn parse_monoid_name(name: &str) -> Option<MonoidOp> {
    match name {
        "sum" | "add" => Some(MonoidOp::Add),
        "mul" | "prod" => Some(MonoidOp::Mul),
        "min" => Some(MonoidOp::Min),
        "max" => Some(MonoidOp::Max),
        _ => None,
    }
}

fn parse_for_comprehension<'src>(
    p: &mut Parser<'src>,
    ctx: &mut LowerCtx<'_, 'src>,
    policy: NumericPolicy,
) -> Result<ComputeNodeId, FrontendError> using alloc: Alloc<'_> {
    let line = p.line;
    p.expect_byte(b'[', "`[`")?;
    let mut outer = [LoopDim { var: "", extent: 0 }; 4];
    let mut outer_len = 0usize;
    loop {
        let slot = outer.get_mut(outer_len).ok_or(FrontendError::UnsupportedShape { line })?;
        let var = p.parse_ident()?;
        p.expect_byte(b':', "`:`")?;
        let extent = p.parse_dim(ctx)?;
        *slot = LoopDim { var, extent };
        outer_len = outer_len.strict_add(1);
        if !p.eat_byte(b',') {
            break;
        }
    }
    p.expect_byte(b']', "`]`")?;
    p.expect_byte(b'{', "`{`")?;

    let body_line = p.line;
    let dims = outer.get(..outer_len).ok_or(FrontendError::UnsupportedShape { line })?;
    let result = parse_for_body(p, ctx, policy, dims, body_line)?;

    p.expect_byte(b'}', "`}`")?;
    Ok(result)
}

fn parse_for_body<'src>(
    p: &mut Parser<'src>,
    ctx: &mut LowerCtx<'_, 'src>,
    policy: NumericPolicy,
    outer: &[LoopDim<'src>],
    line: usize,
) -> Result<ComputeNodeId, FrontendError> using alloc: Alloc<'_> {
    // Check for leading scalar constant (`scale * expr` or `0.5 * sum[...]`).
    let mut leading_scale: Option<f32> = None;
    let save = *p;
    if p.peek_number_start() {
        let f = p.parse_f32()?;
        if p.eat_byte(b'*') {
            leading_scale = Some(f);
        } else {
            *p = save;
        }
    } else if let Ok(ident) = p.parse_ident() {
        if let Some(f) = ctx.lookup_float_const(ident).filter(|_| p.eat_byte(b'*')) {
            leading_scale = Some(f);
        } else {
            *p = save;
        }
    } else {
        *p = save;
    }

    // Check for reduction comprehension: `sum|max|min|mul|prod[rvar: rext](...)`.
    let save_red = *p;
    let reduction = match p.parse_ident() {
        Ok(kw) => parse_monoid_name(kw).filter(|_| p.eat_byte(b'[')),
        Err(_) => None,
    };
    if let Some(monoid) = reduction {
        let rvar = p.parse_ident()?;
        p.expect_byte(b':', "`:`")?;
        let rext = p.parse_dim(ctx)?;
        p.expect_byte(b']', "`]`")?;
        p.expect_byte(b'(', "`(`")?;

        let mut node = lower_reduction_body(
            p,
            ctx,
            policy,
            outer,
            LoopDim { var: rvar, extent: rext },
            monoid,
            line,
        )?;
        p.expect_byte(b')', "`)`")?;

        if let Some(factor) = leading_scale {
            node = ctx.graph.scale(node, factor, policy);
        }
        if p.eat_byte(b'*') {
            let factor = p.parse_scalar_f32(ctx)?;
            node = ctx.graph.scale(node, factor, policy);
        }
        return Ok(node);
    }
    *p = save_red;

    // Elementwise map body over `outer`.
    let mut node = parse_map_body_expr(p, ctx, policy, outer, line)?;
    if let Some(factor) = leading_scale {
        node = ctx.graph.scale(node, factor, policy);
    }
    Ok(node)
}

fn lower_reduction_body<'src>(
    p: &mut Parser<'src>,
    ctx: &mut LowerCtx<'_, 'src>,
    policy: NumericPolicy,
    outer: &[LoopDim<'src>],
    red: LoopDim<'src>,
    monoid: MonoidOp,
    line: usize,
) -> Result<ComputeNodeId, FrontendError> using alloc: Alloc<'_> {
    // 2D outer `[i: M, j: N]` + `sum[k: K](lhs[...] * rhs[...])` -> MatMul!
    if let ([row, col], MonoidOp::Add) = (outer, monoid) {
        let lhs = parse_indexed_ref(p, ctx)?;
        p.expect_byte(b'*', "`*`")?;
        let rhs = parse_indexed_ref(p, ctx)?;

        if lhs.rank != 2 || rhs.rank != 2 {
            return Err(FrontendError::UnsupportedShape { line });
        }
        let [lhs_row, lhs_col, ..] = lhs.indices;
        let [rhs_row, rhs_col, ..] = rhs.indices;
        if lhs_row != row.var || lhs_col != red.var {
            return Err(FrontendError::UnsupportedShape { line });
        }
        let transpose_rhs = if rhs_row == red.var && rhs_col == col.var {
            false
        } else if rhs_row == col.var && rhs_col == red.var {
            true
        } else {
            return Err(FrontendError::UnsupportedShape { line });
        };

        let Some(lhs_node) = ctx.graph.node(lhs.node) else {
            return Err(FrontendError::UnknownIdentifier { line });
        };
        let Some(rhs_node) = ctx.graph.node(rhs.node) else {
            return Err(FrontendError::UnknownIdentifier { line });
        };
        let expected_lhs = Shape::d2(row.extent, red.extent);
        let expected_rhs = if transpose_rhs {
            Shape::d2(col.extent, red.extent)
        } else {
            Shape::d2(red.extent, col.extent)
        };
        if lhs_node.shape != expected_lhs || rhs_node.shape != expected_rhs {
            return Err(FrontendError::UnsupportedShape { line });
        }

        return Ok(ctx.graph.matmul(lhs.node, rhs.node, transpose_rhs, policy));
    }

    // 1D outer `[i: M]` + `op[j: N](expr)` -> Reduce (optionally preceded by inline Map).
    if let [dim] = outer {
        let dims_row_major = [*dim, red];
        let dims_col_major = [red, *dim];

        // Detect whether the first indexed operand uses `[i, j]` (axis 1) or `[j, i]` (axis 0).
        let save = *p;
        let (input_id, axis) = match parse_map_body_expr(p, ctx, policy, &dims_row_major, line) {
            Ok(id) => (id, 1u8),
            Err(FrontendError::UnsupportedShape { .. }) => {
                *p = save;
                let id = parse_map_body_expr(p, ctx, policy, &dims_col_major, line)?;
                (id, 0u8)
            }
            Err(error) => return Err(error),
        };

        return Ok(ctx.graph.reduce(input_id, monoid, axis, policy));
    }

    Err(FrontendError::UnsupportedShape { line })
}

fn parse_map_body_expr<'src>(
    p: &mut Parser<'src>,
    ctx: &mut LowerCtx<'_, 'src>,
    policy: NumericPolicy,
    expected_dims: &[LoopDim<'src>],
    line: usize,
) -> Result<ComputeNodeId, FrontendError> using alloc: Alloc<'_> {
    // Keep nested unary calls off the native stack.
    let mut calls = LinearGuard::new(Vec::new(), |v: Vec<&'src str>| v.drop_with(alloc));
    loop {
        let save = *p;
        let name = p.parse_ident()?;
        if !p.eat_byte(b'(') {
            *p = save;
            break;
        }
        calls.try_push(name).map_err(|err| FrontendError::Allocation(err.why))?;
    }
    let mut inner = parse_map_operands(p, ctx, policy, expected_dims, line)?;
    while let Some(name) = calls.pop() {
        p.expect_byte(b')', "`)`")?;
        inner = match name {
            "exp" => ctx.graph.exp(inner, policy),
            "causal_mask" => ctx.graph.causal_mask(inner, policy),
            _ => return Err(FrontendError::UnknownIdentifier { line }),
        };
    }
    Ok(inner)
}

fn parse_map_operands<'src>(
    p: &mut Parser<'src>,
    ctx: &mut LowerCtx<'_, 'src>,
    policy: NumericPolicy,
    expected_dims: &[LoopDim<'src>],
    line: usize,
) -> Result<ComputeNodeId, FrontendError> using alloc: Alloc<'_> {
    let lhs_ref = parse_indexed_ref(p, ctx)?;
    verify_indexed_ref(ctx.graph, &lhs_ref, expected_dims, line)?;
    let lhs = lhs_ref.node;

    // Optional binary operator (`* scale`, `* y[i, j]`, `+ y[i, j]`, `- y[i, j]`).
    p.skip_ws();
    if let Some(op_byte @ (b'*' | b'+' | b'-')) = p.peek() {
        p.pos = p.pos.strict_add(1);
        if op_byte == b'*' {
            if p.peek_number_start() {
                let factor = p.parse_f32()?;
                return Ok(ctx.graph.scale(lhs, factor, policy));
            }
            let save_rhs = *p;
            let rhs_ident = p.parse_ident()?;
            if !p.eat_byte(b'[') {
                if let Some(factor) = ctx.lookup_float_const(rhs_ident) {
                    return Ok(ctx.graph.scale(lhs, factor, policy));
                }
            }
            *p = save_rhs;
        }

        let rhs_ref = parse_indexed_ref(p, ctx)?;
        verify_indexed_ref(ctx.graph, &rhs_ref, expected_dims, line)?;
        let elem_op = match op_byte {
            b'+' => ElemOp::Add,
            b'-' => ElemOp::Sub,
            b'*' => ElemOp::Mul,
            _ => return Err(FrontendError::UnexpectedToken { line, expected: "`+`, `-`, or `*`" }),
        };
        return Ok(ctx.graph.map_binary(lhs, rhs_ref.node, elem_op, policy));
    }

    Ok(lhs)
}

fn verify_indexed_ref(
    graph: &ComputeGraph,
    iref: &IndexedRef<'_>,
    expected_dims: &[LoopDim<'_>],
    line: usize,
) -> Result<(), FrontendError> {
    if iref.rank != expected_dims.len() {
        return Err(FrontendError::UnsupportedShape { line });
    }
    let Some(node) = graph.node(iref.node) else {
        return Err(FrontendError::UnknownIdentifier { line });
    };
    if usize::from(node.shape.rank) != expected_dims.len() {
        return Err(FrontendError::UnsupportedShape { line });
    }
    for (axis, dim) in expected_dims.iter().enumerate() {
        if iref.indices.get(axis) != Some(&dim.var)
            || node.shape.dims.get(axis) != Some(&dim.extent)
        {
            return Err(FrontendError::UnsupportedShape { line });
        }
    }
    Ok(())
}

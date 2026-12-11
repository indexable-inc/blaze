//! Pure `#![no_std]` Spec IR, Contracts (`requires` / `ensures`), Deterministic Evaluator, and
//! Static DAG [`SiliconCost`] Lowering.
//!
//! Maps 1-to-1 to `BlazeSemantics.Air.AirExpr` in `lean/BlazeSemantics/Air.lean` and
//! `BlazeLir.IntCond` in `lean/BlazeLir/Semantics.lean`.

use core::cmp::Ordering;

use blaze_bench::{MicroArch, OpKind, SiliconCost, op_cost};

/// Maximum number of 64-bit input parameters supported by a [`SpecDecl`].
pub const MAX_ARITY: usize = 8;

/// Maximum number of DAG nodes in one zero-allocation [`SpecExpr`].
pub const MAX_EXPR_NODES: usize = 64;

/// SSA parameter / variable identifier matching `BlazeSemantics.Air.ValId`.
pub type ValId = u8;

/// Compact index into a [`SpecExpr`]'s topologically-ordered node table.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub struct ExprId(pub u16);

/// Supported integer bit widths matching `BlazeSemantics.Air.Width`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Width {
    W8,
    W16,
    W32,
    W64,
}

impl Width {
    /// Exact bitmask matching `BlazeSemantics.Air.Width.mask`.
    #[inline]
    pub const fn mask(self) -> u64 {
        match self {
            Width::W8 => 0x0000_0000_0000_00FF,
            Width::W16 => 0x0000_0000_0000_FFFF,
            Width::W32 => 0x0000_0000_FFFF_FFFF,
            Width::W64 => 0xFFFF_FFFF_FFFF_FFFF,
        }
    }

    /// Lean 4 constructor name inside `BlazeSemantics.Air.Width`.
    #[inline]
    pub const fn lean_ctor(self) -> &'static str {
        match self {
            Width::W8 => "Width.w8",
            Width::W16 => "Width.w16",
            Width::W32 => "Width.w32",
            Width::W64 => "Width.w64",
        }
    }

    /// Canonical tag byte for BLAKE3 structural digests.
    #[inline]
    pub const fn tag_byte(self) -> u8 {
        match self {
            Width::W8 => 1,
            Width::W16 => 2,
            Width::W32 => 3,
            Width::W64 => 4,
        }
    }
}

/// Unary expression operators matching `BlazeSemantics.Air.UnOp`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum UnOp {
    Not,
    Neg,
    ZExt(Width),
    Trunc(Width),
}

impl UnOp {
    /// Canonical tag byte for BLAKE3 structural digests.
    #[inline]
    pub const fn tag_byte(self) -> u8 {
        match self {
            UnOp::Not => 1,
            UnOp::Neg => 2,
            UnOp::ZExt(_) => 3,
            UnOp::Trunc(_) => 4,
        }
    }
}

/// Binary expression operators matching `BlazeSemantics.Air.BinOp`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum BinOp {
    Add,
    Sub,
    Mul,
    UDiv,
    URem,
    And,
    Or,
    Xor,
    Shl,
    LShr,
    AShr,
    AddNuw,
    SubNuw,
}

impl BinOp {
    /// Lean 4 constructor name inside `BlazeSemantics.Air.BinOp`.
    #[inline]
    pub const fn lean_ctor(self) -> &'static str {
        match self {
            BinOp::Add => "BinOp.add",
            BinOp::Sub => "BinOp.sub",
            BinOp::Mul => "BinOp.mul",
            BinOp::UDiv => "BinOp.udiv",
            BinOp::URem => "BinOp.urem",
            BinOp::And => "BinOp.and",
            BinOp::Or => "BinOp.or",
            BinOp::Xor => "BinOp.xor",
            BinOp::Shl => "BinOp.shl",
            BinOp::LShr => "BinOp.lshr",
            BinOp::AShr => "BinOp.ashr",
            BinOp::AddNuw => "BinOp.addNuw",
            BinOp::SubNuw => "BinOp.subNuw",
        }
    }

    /// Canonical tag byte for BLAKE3 structural digests.
    #[inline]
    pub const fn tag_byte(self) -> u8 {
        match self {
            BinOp::Add => 1,
            BinOp::Sub => 2,
            BinOp::Mul => 3,
            BinOp::UDiv => 4,
            BinOp::URem => 5,
            BinOp::And => 6,
            BinOp::Or => 7,
            BinOp::Xor => 8,
            BinOp::Shl => 9,
            BinOp::LShr => 10,
            BinOp::AShr => 11,
            BinOp::AddNuw => 12,
            BinOp::SubNuw => 13,
        }
    }
}

/// Integer comparison predicates matching `BlazeLir.IntCond`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum IntCond {
    Eq,
    Ne,
    Ult,
    Ule,
    Ugt,
    Uge,
    Slt,
    Sle,
    Sgt,
    Sge,
}

impl IntCond {
    /// Lean 4 constructor name inside `BlazeLir.IntCond`.
    #[inline]
    pub const fn lean_ctor(self) -> &'static str {
        match self {
            IntCond::Eq => "IntCond.eq",
            IntCond::Ne => "IntCond.ne",
            IntCond::Ult => "IntCond.ult",
            IntCond::Ule => "IntCond.ule",
            IntCond::Ugt => "IntCond.ugt",
            IntCond::Uge => "IntCond.uge",
            IntCond::Slt => "IntCond.slt",
            IntCond::Sle => "IntCond.sle",
            IntCond::Sgt => "IntCond.sgt",
            IntCond::Sge => "IntCond.sge",
        }
    }

    /// Canonical tag byte for BLAKE3 structural digests.
    #[inline]
    pub const fn tag_byte(self) -> u8 {
        match self {
            IntCond::Eq => 1,
            IntCond::Ne => 2,
            IntCond::Ult => 3,
            IntCond::Ule => 4,
            IntCond::Ugt => 5,
            IntCond::Uge => 6,
            IntCond::Slt => 7,
            IntCond::Sle => 8,
            IntCond::Sgt => 9,
            IntCond::Sge => 10,
        }
    }
}

/// One node in a [`SpecExpr`] DAG, mapping 1-to-1 to `BlazeSemantics.Air.AirExpr`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum SpecNode {
    /// Parameter reference (`AirExpr.var id`).
    Var(ValId),
    /// 64-bit bitvector literal (`AirExpr.const v#64`).
    Const(u64),
    /// Unary operator (`AirExpr.unop op x`).
    UnOp { op: UnOp, x: ExprId },
    /// Binary operator (`AirExpr.binop op lhs rhs`).
    BinOp { op: BinOp, lhs: ExprId, rhs: ExprId },
    /// Integer comparison producing `1` or `0` (`AirExpr.cmp cond lhs rhs`).
    Cmp { cond: IntCond, lhs: ExprId, rhs: ExprId },
    /// Branchless conditional select (`AirExpr.select cond tVal fVal`).
    Select { cond: ExprId, t_val: ExprId, f_val: ExprId },
    /// Alive2 assumption: UB when `cond == 0`, else `body` (`AirExpr.assume cond body`).
    Assume { cond: ExprId, body: ExprId },
}

/// Typed Spec IR construction or validation error.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum SpecError {
    /// Expression exceeded [`MAX_EXPR_NODES`].
    TooManyNodes { max: usize },
    /// Expression contained zero nodes.
    EmptyExpr,
    /// Root [`ExprId`] lay outside `0..len`.
    InvalidRoot { root: u16, len: u16 },
    /// Child [`ExprId`] did not point strictly earlier in topological order (cycle or OOB).
    NonTopologicalChild { node: u16, child: u16 },
    /// Parameter [`ValId`] was `>= arity` for the enclosing [`SpecDecl`].
    VarOutOfRange { var: ValId, arity: u8 },
    /// [`SpecDecl::arity`] exceeded [`MAX_ARITY`].
    ArityTooLarge { arity: u8, max: usize },
    /// [`SpecDecl::name`] was empty.
    EmptySpecName,
}

/// Pure, zero-allocation 64-bit bitvector + boolean + conditional expression DAG.
///
/// Every node is stored in strict topological order (`child < node`), making evaluation and
/// silicon-cost analysis total, non-recursive, and `O(len)` with zero heap allocation.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct SpecExpr {
    nodes: [SpecNode; MAX_EXPR_NODES],
    len: u16,
    root: ExprId,
}

impl SpecExpr {
    /// Empty sentinel expression (`Const(0)` of length 1).
    pub const fn zero() -> Self {
        Self {
            nodes: [SpecNode::Const(0); MAX_EXPR_NODES],
            len: 1,
            root: ExprId(0),
        }
    }

    /// Number of nodes in the expression DAG.
    #[inline]
    pub fn len(&self) -> usize {
        usize::from(self.len)
    }

    /// True when the expression contains zero nodes (invalid unless constructed via builder).
    #[inline]
    pub const fn is_empty(&self) -> bool {
        self.len == 0
    }

    /// Root node identifier of this expression.
    #[inline]
    pub const fn root(&self) -> ExprId {
        self.root
    }

    /// Active slice of topologically ordered [`SpecNode`]s.
    #[inline]
    pub fn nodes(&self) -> &[SpecNode] {
        let count = usize::from(self.len).min(MAX_EXPR_NODES);
        &self.nodes[..count]
    }

    /// Validates DAG well-formedness and checks every `Var(id)` against `arity`.
    pub fn validate(&self, arity: u8) -> Result<(), SpecError> {
        if usize::from(arity) > MAX_ARITY {
            return Err(SpecError::ArityTooLarge { arity, max: MAX_ARITY });
        }
        if self.len == 0 {
            return Err(SpecError::EmptyExpr);
        }
        let count = usize::from(self.len);
        if count > MAX_EXPR_NODES {
            return Err(SpecError::TooManyNodes { max: MAX_EXPR_NODES });
        }
        if self.root.0 >= self.len {
            return Err(SpecError::InvalidRoot { root: self.root.0, len: self.len });
        }
        let mut idx = 0u16;
        while usize::from(idx) < count {
            let node = self.nodes[usize::from(idx)];
            match node {
                SpecNode::Var(id) => {
                    if id >= arity {
                        return Err(SpecError::VarOutOfRange { var: id, arity });
                    }
                }
                SpecNode::Const(_) => {}
                SpecNode::UnOp { x, .. } => {
                    if x.0 >= idx {
                        return Err(SpecError::NonTopologicalChild { node: idx, child: x.0 });
                    }
                }
                SpecNode::BinOp { lhs, rhs, .. } | SpecNode::Cmp { lhs, rhs, .. } => {
                    if lhs.0 >= idx {
                        return Err(SpecError::NonTopologicalChild { node: idx, child: lhs.0 });
                    }
                    if rhs.0 >= idx {
                        return Err(SpecError::NonTopologicalChild { node: idx, child: rhs.0 });
                    }
                }
                SpecNode::Select { cond, t_val, f_val } => {
                    if cond.0 >= idx {
                        return Err(SpecError::NonTopologicalChild { node: idx, child: cond.0 });
                    }
                    if t_val.0 >= idx {
                        return Err(SpecError::NonTopologicalChild { node: idx, child: t_val.0 });
                    }
                    if f_val.0 >= idx {
                        return Err(SpecError::NonTopologicalChild { node: idx, child: f_val.0 });
                    }
                }
                SpecNode::Assume { cond, body } => {
                    if cond.0 >= idx {
                        return Err(SpecError::NonTopologicalChild { node: idx, child: cond.0 });
                    }
                    if body.0 >= idx {
                        return Err(SpecError::NonTopologicalChild { node: idx, child: body.0 });
                    }
                }
            }
            idx += 1;
        }
        Ok(())
    }

    /// Computes the 64-bit reachability bitmask of nodes reachable from [`Self::root`].
    pub fn reachable_mask(&self) -> u64 {
        let count = usize::from(self.len).min(MAX_EXPR_NODES);
        if count == 0 || usize::from(self.root.0) >= count {
            return 0;
        }
        let mut mask = 1u64 << u32::from(self.root.0);
        let mut idx = usize::from(self.root.0);
        loop {
            if ((mask >> u32::try_from(idx).unwrap_or(0)) & 1) == 1 {
                match self.nodes[idx] {
                    SpecNode::Var(_) | SpecNode::Const(_) => {}
                    SpecNode::UnOp { x, .. } => {
                        if usize::from(x.0) < idx {
                            mask |= 1u64 << u32::from(x.0);
                        }
                    }
                    SpecNode::BinOp { lhs, rhs, .. } | SpecNode::Cmp { lhs, rhs, .. } => {
                        if usize::from(lhs.0) < idx {
                            mask |= 1u64 << u32::from(lhs.0);
                        }
                        if usize::from(rhs.0) < idx {
                            mask |= 1u64 << u32::from(rhs.0);
                        }
                    }
                    SpecNode::Select { cond, t_val, f_val } => {
                        if usize::from(cond.0) < idx {
                            mask |= 1u64 << u32::from(cond.0);
                        }
                        if usize::from(t_val.0) < idx {
                            mask |= 1u64 << u32::from(t_val.0);
                        }
                        if usize::from(f_val.0) < idx {
                            mask |= 1u64 << u32::from(f_val.0);
                        }
                    }
                    SpecNode::Assume { cond, body } => {
                        if usize::from(cond.0) < idx {
                            mask |= 1u64 << u32::from(cond.0);
                        }
                        if usize::from(body.0) < idx {
                            mask |= 1u64 << u32::from(body.0);
                        }
                    }
                }
            }
            if idx == 0 {
                break;
            }
            idx -= 1;
        }
        mask
    }
}

/// Zero-allocation fluent builder for [`SpecExpr`] DAGs.
#[derive(Clone, Copy, Debug)]
pub struct SpecBuilder {
    nodes: [SpecNode; MAX_EXPR_NODES],
    len: u16,
    overflow: bool,
}

impl Default for SpecBuilder {
    fn default() -> Self {
        Self::new()
    }
}

impl SpecBuilder {
    /// Creates an empty [`SpecBuilder`].
    pub const fn new() -> Self {
        Self {
            nodes: [SpecNode::Const(0); MAX_EXPR_NODES],
            len: 0,
            overflow: false,
        }
    }

    /// Pushes a single node, deduplicating identical existing nodes for structural DAG sharing.
    fn push(&mut self, node: SpecNode) -> ExprId {
        let count = usize::from(self.len).min(MAX_EXPR_NODES);
        let mut i = 0usize;
        while i < count {
            if self.nodes[i] == node {
                return ExprId(u16::try_from(i).unwrap_or(0));
            }
            i += 1;
        }
        if count >= MAX_EXPR_NODES {
            self.overflow = true;
            return ExprId(u16::try_from(MAX_EXPR_NODES - 1).unwrap_or(0));
        }
        let id = self.len;
        self.nodes[count] = node;
        self.len += 1;
        ExprId(id)
    }

    pub fn var(&mut self, id: ValId) -> ExprId {
        self.push(SpecNode::Var(id))
    }

    pub fn constant(&mut self, v: u64) -> ExprId {
        self.push(SpecNode::Const(v))
    }

    pub fn unop(&mut self, op: UnOp, x: ExprId) -> ExprId {
        self.push(SpecNode::UnOp { op, x })
    }

    pub fn binop(&mut self, op: BinOp, lhs: ExprId, rhs: ExprId) -> ExprId {
        self.push(SpecNode::BinOp { op, lhs, rhs })
    }

    pub fn cmp(&mut self, cond: IntCond, lhs: ExprId, rhs: ExprId) -> ExprId {
        self.push(SpecNode::Cmp { cond, lhs, rhs })
    }

    pub fn select(&mut self, cond: ExprId, t_val: ExprId, f_val: ExprId) -> ExprId {
        self.push(SpecNode::Select { cond, t_val, f_val })
    }

    pub fn assume(&mut self, cond: ExprId, body: ExprId) -> ExprId {
        self.push(SpecNode::Assume { cond, body })
    }

    pub fn not(&mut self, x: ExprId) -> ExprId {
        self.unop(UnOp::Not, x)
    }

    pub fn neg(&mut self, x: ExprId) -> ExprId {
        self.unop(UnOp::Neg, x)
    }

    pub fn add(&mut self, lhs: ExprId, rhs: ExprId) -> ExprId {
        self.binop(BinOp::Add, lhs, rhs)
    }

    pub fn sub(&mut self, lhs: ExprId, rhs: ExprId) -> ExprId {
        self.binop(BinOp::Sub, lhs, rhs)
    }

    pub fn mul(&mut self, lhs: ExprId, rhs: ExprId) -> ExprId {
        self.binop(BinOp::Mul, lhs, rhs)
    }

    pub fn udiv(&mut self, lhs: ExprId, rhs: ExprId) -> ExprId {
        self.binop(BinOp::UDiv, lhs, rhs)
    }

    pub fn urem(&mut self, lhs: ExprId, rhs: ExprId) -> ExprId {
        self.binop(BinOp::URem, lhs, rhs)
    }

    pub fn and(&mut self, lhs: ExprId, rhs: ExprId) -> ExprId {
        self.binop(BinOp::And, lhs, rhs)
    }

    pub fn or(&mut self, lhs: ExprId, rhs: ExprId) -> ExprId {
        self.binop(BinOp::Or, lhs, rhs)
    }

    pub fn xor(&mut self, lhs: ExprId, rhs: ExprId) -> ExprId {
        self.binop(BinOp::Xor, lhs, rhs)
    }

    pub fn shl(&mut self, lhs: ExprId, rhs: ExprId) -> ExprId {
        self.binop(BinOp::Shl, lhs, rhs)
    }

    pub fn lshr(&mut self, lhs: ExprId, rhs: ExprId) -> ExprId {
        self.binop(BinOp::LShr, lhs, rhs)
    }

    pub fn ashr(&mut self, lhs: ExprId, rhs: ExprId) -> ExprId {
        self.binop(BinOp::AShr, lhs, rhs)
    }

    /// Finalizes and validates a [`SpecExpr`] rooted at `root`.
    pub fn finish(&self, root: ExprId) -> Result<SpecExpr, SpecError> {
        if self.overflow {
            return Err(SpecError::TooManyNodes { max: MAX_EXPR_NODES });
        }
        if self.len == 0 {
            return Err(SpecError::EmptyExpr);
        }
        if root.0 >= self.len {
            return Err(SpecError::InvalidRoot { root: root.0, len: self.len });
        }
        let expr = SpecExpr {
            nodes: self.nodes,
            len: self.len,
            root,
        };
        expr.validate(u8::try_from(MAX_ARITY).unwrap_or(8))?;
        Ok(expr)
    }
}

/// Atomic precondition clause composable inside [`Precondition::And2`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum PrimitivePrecond {
    /// `env[var] <u bound` (e.g. shift amount `< 64`).
    VarLt { var: ValId, bound: u64 },
    /// `env[var] != 0`.
    VarNonZero { var: ValId },
    /// `env[var]` is an exact power of two (`v != 0 && (v & (v - 1)) == 0`).
    VarIsPow2 { var: ValId },
    /// `env[lhs] <=u env[rhs]`.
    VarUle { lhs: ValId, rhs: ValId },
    /// `env[lhs] + env[rhs] < 2^64` (no unsigned overflow).
    SumNoOverflow { lhs: ValId, rhs: ValId },
}

impl PrimitivePrecond {
    /// Evaluates this primitive precondition against `env`.
    pub fn holds(&self, env: &[u64]) -> bool {
        match *self {
            PrimitivePrecond::VarLt { var, bound } => {
                env.get(usize::from(var)).is_some_and(|&v| v < bound)
            }
            PrimitivePrecond::VarNonZero { var } => {
                env.get(usize::from(var)).is_some_and(|&v| v != 0)
            }
            PrimitivePrecond::VarIsPow2 { var } => {
                env.get(usize::from(var)).is_some_and(|&v| v != 0 && (v & v.wrapping_sub(1)) == 0)
            }
            PrimitivePrecond::VarUle { lhs, rhs } => {
                match (env.get(usize::from(lhs)), env.get(usize::from(rhs))) {
                    (Some(&a), Some(&b)) => a <= b,
                    _ => false,
                }
            }
            PrimitivePrecond::SumNoOverflow { lhs, rhs } => {
                match (env.get(usize::from(lhs)), env.get(usize::from(rhs))) {
                    (Some(&a), Some(&b)) => a.checked_add(b).is_some(),
                    _ => false,
                }
            }
        }
    }

    /// Validates all parameter references against `arity`.
    pub const fn validate(&self, arity: u8) -> Result<(), SpecError> {
        match *self {
            PrimitivePrecond::VarLt { var, .. }
            | PrimitivePrecond::VarNonZero { var }
            | PrimitivePrecond::VarIsPow2 { var } => {
                if var >= arity {
                    return Err(SpecError::VarOutOfRange { var, arity });
                }
            }
            PrimitivePrecond::VarUle { lhs, rhs }
            | PrimitivePrecond::SumNoOverflow { lhs, rhs } => {
                if lhs >= arity {
                    return Err(SpecError::VarOutOfRange { var: lhs, arity });
                }
                if rhs >= arity {
                    return Err(SpecError::VarOutOfRange { var: rhs, arity });
                }
            }
        }
        Ok(())
    }

    /// Lowers this primitive clause into `b`, returning the boolean (`0` or `1`) [`ExprId`].
    pub fn emit_into(&self, b: &mut SpecBuilder) -> ExprId {
        match *self {
            PrimitivePrecond::VarLt { var, bound } => {
                let v = b.var(var);
                let c = b.constant(bound);
                b.cmp(IntCond::Ult, v, c)
            }
            PrimitivePrecond::VarNonZero { var } => {
                let v = b.var(var);
                let z = b.constant(0);
                b.cmp(IntCond::Ne, v, z)
            }
            PrimitivePrecond::VarIsPow2 { var } => {
                let v = b.var(var);
                let one = b.constant(1);
                let vm1 = b.sub(v, one);
                let x = b.xor(v, vm1);
                b.cmp(IntCond::Ult, vm1, x)
            }
            PrimitivePrecond::VarUle { lhs, rhs } => {
                let l = b.var(lhs);
                let r = b.var(rhs);
                b.cmp(IntCond::Ule, l, r)
            }
            PrimitivePrecond::SumNoOverflow { lhs, rhs } => {
                let l = b.var(lhs);
                let r = b.var(rhs);
                let max = b.constant(u64::MAX);
                let limit = b.sub(max, r);
                b.cmp(IntCond::Ule, l, limit)
            }
        }
    }
}

/// Structured contract precondition (`requires`) for a [`SpecDecl`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Precondition {
    /// Unconstrained (`True`): holds for all `2^(64 * arity)` input tuples.
    True,
    /// `env[var] <u bound`.
    VarLt { var: ValId, bound: u64 },
    /// `env[var] != 0`.
    VarNonZero { var: ValId },
    /// `env[var]` is an exact power of two (`v != 0 && (v & (v - 1)) == 0`).
    VarIsPow2 { var: ValId },
    /// `env[align_var]` is a power of two AND `env[val_var] <= u64::MAX - (env[align_var] - 1)`.
    AlignUpNoOverflow { val_var: ValId, align_var: ValId },
    /// Conjunction of two primitive preconditions (`first && second`).
    And2 { first: PrimitivePrecond, second: PrimitivePrecond },
}

impl Precondition {
    /// Evaluates whether `env` satisfies this `requires` precondition.
    pub fn holds(&self, env: &[u64]) -> bool {
        match *self {
            Precondition::True => true,
            Precondition::VarLt { var, bound } => {
                PrimitivePrecond::VarLt { var, bound }.holds(env)
            }
            Precondition::VarNonZero { var } => PrimitivePrecond::VarNonZero { var }.holds(env),
            Precondition::VarIsPow2 { var } => PrimitivePrecond::VarIsPow2 { var }.holds(env),
            Precondition::AlignUpNoOverflow { val_var, align_var } => {
                match (env.get(usize::from(val_var)), env.get(usize::from(align_var))) {
                    (Some(&val), Some(&align)) => {
                        align != 0
                            && (align & align.wrapping_sub(1)) == 0
                            && val <= u64::MAX - align.wrapping_sub(1)
                    }
                    _ => false,
                }
            }
            Precondition::And2 { first, second } => first.holds(env) && second.holds(env),
        }
    }

    /// Validates all parameter references against `arity`.
    pub const fn validate(&self, arity: u8) -> Result<(), SpecError> {
        match *self {
            Precondition::True => Ok(()),
            Precondition::VarLt { var, .. }
            | Precondition::VarNonZero { var }
            | Precondition::VarIsPow2 { var } => {
                if var >= arity {
                    Err(SpecError::VarOutOfRange { var, arity })
                } else {
                    Ok(())
                }
            }
            Precondition::AlignUpNoOverflow { val_var, align_var } => {
                if val_var >= arity {
                    Err(SpecError::VarOutOfRange { var: val_var, arity })
                } else if align_var >= arity {
                    Err(SpecError::VarOutOfRange { var: align_var, arity })
                } else {
                    Ok(())
                }
            }
            Precondition::And2 { first, second } => {
                if let Err(e) = first.validate(arity) {
                    return Err(e);
                }
                second.validate(arity)
            }
        }
    }

    /// Lowers this `requires` clause into a pure boolean [`SpecExpr`] (`1` = holds, `0` = false),
    /// used when emitting `AirExpr.assume precond_expr spec_expr` in Lean 4.
    pub fn to_spec_expr(&self) -> Result<SpecExpr, SpecError> {
        let mut b = SpecBuilder::new();
        let root = match *self {
            Precondition::True => b.constant(1),
            Precondition::VarLt { var, bound } => {
                PrimitivePrecond::VarLt { var, bound }.emit_into(&mut b)
            }
            Precondition::VarNonZero { var } => PrimitivePrecond::VarNonZero { var }.emit_into(&mut b),
            Precondition::VarIsPow2 { var } => PrimitivePrecond::VarIsPow2 { var }.emit_into(&mut b),
            Precondition::AlignUpNoOverflow { val_var, align_var } => {
                let is_p2 = PrimitivePrecond::VarIsPow2 { var: align_var }.emit_into(&mut b);
                let val = b.var(val_var);
                let align = b.var(align_var);
                let one = b.constant(1);
                let max = b.constant(u64::MAX);
                let mask = b.sub(align, one);
                let limit = b.sub(max, mask);
                let no_ovf = b.cmp(IntCond::Ule, val, limit);
                b.and(is_p2, no_ovf)
            }
            Precondition::And2 { first, second } => {
                let lhs = first.emit_into(&mut b);
                let rhs = second.emit_into(&mut b);
                b.and(lhs, rhs)
            }
        };
        b.finish(root)
    }
}

/// Structured contract postcondition (`ensures`) verified alongside exact spec equivalence.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Postcondition {
    /// Output must match `spec_body` exactly (no additional structural invariant).
    ExactSpec,
    /// Output is strictly canonical boolean (`0` or `1`).
    BoolResult,
    /// Output is unsigned `>= env[val_var]` AND aligned to power-of-two `env[align_var]`.
    AlignedAndUge { val_var: ValId, align_var: ValId },
    /// Output is unsigned `<= env[lhs]`, `<= env[rhs]`, and equals one of them.
    MinOfTwo { lhs: ValId, rhs: ValId },
    /// Output is unsigned `<= env[var]` (e.g. `x / 2^k <= x`).
    ResultUleVar { var: ValId },
    /// Output is unsigned `< (1 << env[shift_var])` (when `env[shift_var] < 64`).
    ResultUltPow2 { shift_var: ValId },
}

impl Postcondition {
    /// Checks whether `result` satisfies this `ensures` contract for `env`.
    pub fn holds(&self, env: &[u64], result: u64) -> bool {
        match *self {
            Postcondition::ExactSpec => true,
            Postcondition::BoolResult => result <= 1,
            Postcondition::AlignedAndUge { val_var, align_var } => {
                match (env.get(usize::from(val_var)), env.get(usize::from(align_var))) {
                    (Some(&val), Some(&align)) => {
                        align != 0
                            && (align & align.wrapping_sub(1)) == 0
                            && result >= val
                            && (result & align.wrapping_sub(1)) == 0
                    }
                    _ => false,
                }
            }
            Postcondition::MinOfTwo { lhs, rhs } => {
                match (env.get(usize::from(lhs)), env.get(usize::from(rhs))) {
                    (Some(&a), Some(&b)) => {
                        result <= a && result <= b && (result == a || result == b)
                    }
                    _ => false,
                }
            }
            Postcondition::ResultUleVar { var } => {
                env.get(usize::from(var)).is_some_and(|&v| result <= v)
            }
            Postcondition::ResultUltPow2 { shift_var } => {
                env.get(usize::from(shift_var)).is_some_and(|&k| {
                    k < 64 && result < (1u64 << shift_mod64(k))
                })
            }
        }
    }

    /// Validates all parameter references against `arity`.
    pub const fn validate(&self, arity: u8) -> Result<(), SpecError> {
        match *self {
            Postcondition::ExactSpec | Postcondition::BoolResult => Ok(()),
            Postcondition::AlignedAndUge { val_var: a, align_var: b }
            | Postcondition::MinOfTwo { lhs: a, rhs: b } => {
                if a >= arity {
                    Err(SpecError::VarOutOfRange { var: a, arity })
                } else if b >= arity {
                    Err(SpecError::VarOutOfRange { var: b, arity })
                } else {
                    Ok(())
                }
            }
            Postcondition::ResultUleVar { var }
            | Postcondition::ResultUltPow2 { shift_var: var } => {
                if var >= arity {
                    Err(SpecError::VarOutOfRange { var, arity })
                } else {
                    Ok(())
                }
            }
        }
    }
}

/// Primary hardware optimization objective used to rank verified candidates.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum CostObjective {
    /// Minimize critical-path dependency latency cycles.
    MinCycles,
    /// Minimize total micro-ops entering rename/ROB.
    MinUops,
    /// Minimize emitted machine-code size in bytes.
    MinBytes,
    /// Minimize composite complexity ceiling (balanced latency, throughput, uops, and bytes).
    MaxComplexity,
}

impl CostObjective {
    /// Primary scalar cost under this objective (lower is always better).
    #[inline]
    pub fn primary_cost(self, cost: &SiliconCost) -> u64 {
        match self {
            CostObjective::MinCycles => u64::from(cost.critical_path_cycles),
            CostObjective::MinUops => u64::from(cost.uops),
            CostObjective::MinBytes => u64::from(cost.code_bytes),
            CostObjective::MaxComplexity => cost.composite_score(),
        }
    }

    /// Deterministic total ordering comparing candidate cost `a` vs `b` (`Less` = `a` is better).
    pub fn compare(self, a: &SiliconCost, b: &SiliconCost) -> Ordering {
        self.primary_cost(a)
            .cmp(&self.primary_cost(b))
            .then_with(|| a.composite_score().cmp(&b.composite_score()))
            .then_with(|| a.critical_path_cycles.cmp(&b.critical_path_cycles))
            .then_with(|| a.uops.cmp(&b.uops))
            .then_with(|| a.code_bytes.cmp(&b.code_bytes))
    }
}

/// Complete `#[blaze::spec]` declaration fed into [`crate::pipeline::SpecSynthPipeline`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct SpecDecl {
    pub name: &'static str,
    pub arity: u8,
    pub requires: Precondition,
    pub ensures: Postcondition,
    pub spec_body: SpecExpr,
    pub objective: CostObjective,
    pub chip: MicroArch,
}

impl SpecDecl {
    /// Validates spec metadata, precondition/postcondition parameter bounds, and DAG integrity.
    pub fn validate(&self) -> Result<(), SpecError> {
        if self.name.is_empty() {
            return Err(SpecError::EmptySpecName);
        }
        if usize::from(self.arity) > MAX_ARITY {
            return Err(SpecError::ArityTooLarge { arity: self.arity, max: MAX_ARITY });
        }
        self.requires.validate(self.arity)?;
        self.ensures.validate(self.arity)?;
        self.spec_body.validate(self.arity)
    }
}

/// Extracts `b mod 64` as `u32` without any `as` cast, matching `Air.lean`'s `b.toNat % 64`.
#[inline]
const fn shift_mod64(b: u64) -> u32 {
    u32::from_le_bytes([(b & 63).to_le_bytes()[0], 0, 0, 0])
}

/// Evaluates a unary AIR operator matching `BlazeSemantics.Air.evalUnOp`.
#[inline]
const fn eval_unop(op: UnOp, x: u64) -> u64 {
    match op {
        UnOp::Not => !x,
        UnOp::Neg => x.wrapping_neg(),
        UnOp::ZExt(w) | UnOp::Trunc(w) => x & w.mask(),
    }
}

/// Evaluates a binary AIR operator with Alive2 poison/UB semantics matching
/// `BlazeSemantics.Air.evalBinOp` (`None` = `.ub`).
#[inline]
const fn eval_binop(op: BinOp, a: u64, b: u64) -> Option<u64> {
    match op {
        BinOp::Add => Some(a.wrapping_add(b)),
        BinOp::Sub => Some(a.wrapping_sub(b)),
        BinOp::Mul => Some(a.wrapping_mul(b)),
        BinOp::UDiv => a.checked_div(b),
        BinOp::URem => a.checked_rem(b),
        BinOp::And => Some(a & b),
        BinOp::Or => Some(a | b),
        BinOp::Xor => Some(a ^ b),
        BinOp::Shl => Some(a.wrapping_shl(shift_mod64(b))),
        BinOp::LShr => Some(a.wrapping_shr(shift_mod64(b))),
        BinOp::AShr => Some(a.cast_signed().wrapping_shr(shift_mod64(b)).cast_unsigned()),
        BinOp::AddNuw => a.checked_add(b),
        BinOp::SubNuw => a.checked_sub(b),
    }
}

/// Evaluates an integer comparison predicate matching `BlazeLir.evalIntCond`.
#[inline]
const fn eval_int_cond(cond: IntCond, a: u64, b: u64) -> bool {
    match cond {
        IntCond::Eq => a == b,
        IntCond::Ne => a != b,
        IntCond::Ult => a < b,
        IntCond::Ule => a <= b,
        IntCond::Ugt => a > b,
        IntCond::Uge => a >= b,
        IntCond::Slt => a.cast_signed() < b.cast_signed(),
        IntCond::Sle => a.cast_signed() <= b.cast_signed(),
        IntCond::Sgt => a.cast_signed() > b.cast_signed(),
        IntCond::Sge => a.cast_signed() >= b.cast_signed(),
    }
}

/// Exact deterministic evaluator for [`SpecExpr`] matching `BlazeSemantics.Air.evalExpr`.
///
/// Returns `Some(value)` when evaluation produces `Outcome.ok value`, and `None` when evaluation
/// exhibits Alive2 UB (division/remainder by zero, `addNuw`/`subNuw` unsigned overflow, failed
/// `Assume`, or malformed variable/node reference).
pub fn eval_spec(expr: &SpecExpr, env: &[u64]) -> Option<u64> {
    let count = usize::from(expr.len).min(MAX_EXPR_NODES);
    if count == 0 || usize::from(expr.root.0) >= count {
        return None;
    }
    let mut vals = [None; MAX_EXPR_NODES];
    let mut idx = 0usize;
    while idx < count {
        vals[idx] = match expr.nodes[idx] {
            SpecNode::Var(id) => env.get(usize::from(id)).copied(),
            SpecNode::Const(v) => Some(v),
            SpecNode::UnOp { op, x } => {
                if usize::from(x.0) < idx {
                    vals[usize::from(x.0)].map(|vx| eval_unop(op, vx))
                } else {
                    None
                }
            }
            SpecNode::BinOp { op, lhs, rhs } => {
                if usize::from(lhs.0) < idx && usize::from(rhs.0) < idx {
                    match (vals[usize::from(lhs.0)], vals[usize::from(rhs.0)]) {
                        (Some(vl), Some(vr)) => eval_binop(op, vl, vr),
                        _ => None,
                    }
                } else {
                    None
                }
            }
            SpecNode::Cmp { cond, lhs, rhs } => {
                if usize::from(lhs.0) < idx && usize::from(rhs.0) < idx {
                    match (vals[usize::from(lhs.0)], vals[usize::from(rhs.0)]) {
                        (Some(vl), Some(vr)) => {
                            Some(if eval_int_cond(cond, vl, vr) { 1 } else { 0 })
                        }
                        _ => None,
                    }
                } else {
                    None
                }
            }
            SpecNode::Select { cond, t_val, f_val } => {
                if usize::from(cond.0) < idx
                    && usize::from(t_val.0) < idx
                    && usize::from(f_val.0) < idx
                {
                    match (
                        vals[usize::from(cond.0)],
                        vals[usize::from(t_val.0)],
                        vals[usize::from(f_val.0)],
                    ) {
                        (Some(vc), Some(vt), Some(vf)) => Some(if vc != 0 { vt } else { vf }),
                        _ => None,
                    }
                } else {
                    None
                }
            }
            SpecNode::Assume { cond, body } => {
                if usize::from(cond.0) < idx && usize::from(body.0) < idx {
                    match vals[usize::from(cond.0)] {
                        Some(vc) if vc != 0 => vals[usize::from(body.0)],
                        _ => None,
                    }
                } else {
                    None
                }
            }
        };
        idx += 1;
    }
    vals[usize::from(expr.root.0)]
}

/// Maps a single [`SpecNode`] to the 0..=2 hardware [`OpKind`]s it lowers to on silicon.
///
/// `BinOp::URem` lowers to `[OpKind::IntDiv, OpKind::IntMul]` (reflecting hardware `UDIV + MSUB`
/// on AArch64 and division + remainder extraction on x86_64).
fn node_op_kinds(node: SpecNode) -> ([OpKind; 2], usize) {
    match node {
        SpecNode::Var(_) | SpecNode::Const(_) | SpecNode::Assume { .. } => {
            ([OpKind::IntAlu, OpKind::IntAlu], 0)
        }
        SpecNode::UnOp { op, .. } => match op {
            UnOp::Not => ([OpKind::IntBitwise, OpKind::IntAlu], 1),
            UnOp::Neg => ([OpKind::IntAlu, OpKind::IntAlu], 1),
            UnOp::ZExt(Width::W64) | UnOp::Trunc(Width::W64) => {
                ([OpKind::IntAlu, OpKind::IntAlu], 0)
            }
            UnOp::ZExt(Width::W8 | Width::W16 | Width::W32)
            | UnOp::Trunc(Width::W8 | Width::W16 | Width::W32) => {
                ([OpKind::IntBitwise, OpKind::IntAlu], 1)
            }
        },
        SpecNode::BinOp { op, .. } => match op {
            BinOp::Add | BinOp::Sub | BinOp::AddNuw | BinOp::SubNuw => {
                ([OpKind::IntAlu, OpKind::IntAlu], 1)
            }
            BinOp::Mul => ([OpKind::IntMul, OpKind::IntAlu], 1),
            BinOp::UDiv => ([OpKind::IntDiv, OpKind::IntAlu], 1),
            BinOp::URem => ([OpKind::IntDiv, OpKind::IntMul], 2),
            BinOp::And | BinOp::Or | BinOp::Xor => ([OpKind::IntBitwise, OpKind::IntAlu], 1),
            BinOp::Shl | BinOp::LShr | BinOp::AShr => ([OpKind::IntShift, OpKind::IntAlu], 1),
        },
        SpecNode::Cmp { .. } => ([OpKind::IntAlu, OpKind::IntAlu], 1),
        SpecNode::Select { .. } => ([OpKind::Select, OpKind::IntAlu], 1),
    }
}

/// Computes exact deterministic [`SiliconCost`] for a [`SpecExpr`] DAG on `arch`, tracking both
/// total reachable micro-ops/ports/bytes and true DAG critical-path latency cycles via DP.
pub fn estimate_silicon_cost(expr: &SpecExpr, arch: MicroArch) -> SiliconCost {
    let count = usize::from(expr.len).min(MAX_EXPR_NODES);
    if count == 0 || usize::from(expr.root.0) >= count {
        return SiliconCost::empty(arch);
    }

    let reachable = expr.reachable_mask();
    let mut all_ops = [OpKind::IntAlu; MAX_EXPR_NODES * 2];
    let mut all_len = 0usize;

    let mut depth_cycles = [0u32; MAX_EXPR_NODES];
    let mut crit_parent: [Option<usize>; MAX_EXPR_NODES] = [None; MAX_EXPR_NODES];

    let mut idx = 0usize;
    while idx < count {
        let is_reach = ((reachable >> u32::try_from(idx).unwrap_or(0)) & 1) == 1;
        if is_reach {
            let node = expr.nodes[idx];
            let (ops, op_count) = node_op_kinds(node);
            let mut own_lat = 0u32;
            let mut k = 0usize;
            while k < op_count {
                if all_len < all_ops.len() {
                    all_ops[all_len] = ops[k];
                    all_len += 1;
                }
                own_lat = own_lat.saturating_add(op_cost(arch, ops[k]).latency_cycles);
                k += 1;
            }

            let mut best_child: Option<usize> = None;
            let mut best_child_lat = 0u32;
            let children: [Option<ExprId>; 3] = match node {
                SpecNode::Var(_) | SpecNode::Const(_) => [None, None, None],
                SpecNode::UnOp { x, .. } => [Some(x), None, None],
                SpecNode::BinOp { lhs, rhs, .. } | SpecNode::Cmp { lhs, rhs, .. } => {
                    [Some(lhs), Some(rhs), None]
                }
                SpecNode::Select { cond, t_val, f_val } => [Some(cond), Some(t_val), Some(f_val)],
                SpecNode::Assume { cond, body } => [Some(cond), Some(body), None],
            };
            let mut c = 0usize;
            while c < 3 {
                if let Some(child_id) = children[c] {
                    let ci = usize::from(child_id.0);
                    if ci < idx {
                        let clat = depth_cycles[ci];
                        if best_child.is_none() || clat > best_child_lat {
                            best_child_lat = clat;
                            best_child = Some(ci);
                        }
                    }
                }
                c += 1;
            }
            depth_cycles[idx] = best_child_lat.saturating_add(own_lat);
            crit_parent[idx] = best_child;
        }
        idx += 1;
    }

    // Reconstruct the exact critical-path OpKind sequence from root back to leaf.
    let mut crit_ops = [OpKind::IntAlu; MAX_EXPR_NODES * 2];
    let mut crit_len = 0usize;
    let mut cur = Some(usize::from(expr.root.0));
    let mut steps = 0usize;
    while let Some(node_idx) = cur {
        if steps >= MAX_EXPR_NODES {
            break;
        }
        steps += 1;
        let (ops, op_count) = node_op_kinds(expr.nodes[node_idx]);
        let mut k = 0usize;
        while k < op_count {
            if crit_len < crit_ops.len() {
                crit_ops[crit_len] = ops[k];
                crit_len += 1;
            }
            k += 1;
        }
        cur = crit_parent[node_idx];
    }

    SiliconCost::from_ops(arch, &all_ops[..all_len], &crit_ops[..crit_len])
}

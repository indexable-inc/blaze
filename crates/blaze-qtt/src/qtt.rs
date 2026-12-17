//! Quantitative Type Theory (QTT) Semiring, Linearity Checker, and Ghost Erasure Pass.
//!
//! Implements the exact `{0, 1, ω}` multiplicity semiring (`Qty::{Zero, One, Many}`):
//! - **`Zero` (`0`, ghost / dependent proof witnesses):** strictly erased to 0 runtime bytes and
//!   0 runtime instructions. Any flow from a `Zero`-multiplicity binding into a runtime value,
//!   runtime branch condition, runtime return value, runtime call argument, or runtime memory
//!   store is rejected with [`QttError::GhostLeakToRuntime`].
//! - **`One` (`1`, `#[blaze::linear]`):** verified consumed **exactly once** along every control-flow
//!   path. Branch joins (`if`/`else` and `match`) enforce identical linear consumption across all
//!   non-diverging arms, rejecting drops ([`QttError::LinearDropped`]), duplications
//!   ([`QttError::LinearDuplicated`]), and asymmetric arm consumption
//!   ([`QttError::LinearBranchMismatch`]).
//! - **`Many` (`ω`, unrestricted runtime):** usable any number of times at runtime and inspectable
//!   inside `Zero` proof contexts (`0 * ω = 0`) without consuming runtime ownership.

#![blaze::sans_io]
#![deny(blaze::sans_io_core)]

/// Maximum number of bindings (parameters + `let` bindings) tracked in one QTT function body.
pub const MAX_QTT_BINDINGS: usize = 64;
/// Maximum number of statements in one QTT function body.
pub const MAX_QTT_STMTS: usize = 128;
/// Maximum structured branch nesting depth (`if`/`match`).
pub const MAX_QTT_BRANCH_DEPTH: usize = 16;
/// Maximum number of arguments in a single QTT call expression.
pub const MAX_QTT_CALL_ARGS: usize = 8;
/// Maximum number of runtime stores recorded by the semantic-preservation evaluator.
pub const MAX_EVAL_STORES: usize = 32;

/// Unique identifier for a binding (parameter or `let`-bound SSA value) within a [`QttIr`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct BindingId(pub u16);

/// Exact Quantitative Type Theory multiplicity semiring `{0, 1, ω}`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Qty {
    /// `0` — erased ghost / proof witness (0 runtime bytes, 0 runtime instructions).
    Zero,
    /// `1` — linear `#[blaze::linear]` resource (consumed exactly once on every path).
    One,
    /// `ω` — unrestricted runtime value (usable 0, 1, or many times; `0 * ω = 0` in proofs).
    Many,
}

impl Qty {
    /// Semiring addition `self + rhs` (combining sequential resource usages).
    ///
    /// - `0 + q = q`, `q + 0 = q`
    /// - `1 + 1 = ω`, `1 + ω = ω`, `ω + 1 = ω`, `ω + ω = ω`
    #[inline]
    #[must_use]
    pub const fn add(self, rhs: Self) -> Self {
        match (self, rhs) {
            (Self::Zero, Self::Zero) => Self::Zero,
            (Self::Zero, Self::One) | (Self::One, Self::Zero) => Self::One,
            (Self::Zero, Self::Many) | (Self::Many, Self::Zero) => Self::Many,
            (Self::One | Self::Many, Self::One | Self::Many) => Self::Many,
        }
    }

    /// Semiring multiplication `self * rhs` (scaling usages by context multiplicity).
    ///
    /// - `0 * q = 0`, `q * 0 = 0` (enables inspecting `Many`/`One` values inside `Zero` proofs!)
    /// - `1 * q = q`, `q * 1 = q`
    /// - `ω * ω = ω`
    #[inline]
    #[must_use]
    pub const fn mul(self, rhs: Self) -> Self {
        match (self, rhs) {
            (Self::Zero, Self::Zero | Self::One | Self::Many)
            | (Self::One | Self::Many, Self::Zero) => Self::Zero,
            (Self::One, Self::One) => Self::One,
            (Self::One, Self::Many) | (Self::Many, Self::One | Self::Many) => Self::Many,
        }
    }

    /// Lattice partial order `self <= other` on `{0, 1, ω}` where `0 <= ω`, `1 <= ω`,
    /// and `0` and `1` are incomparable.
    ///
    /// A binding declared with multiplicity `other` can legally serve a usage demand `self`
    /// iff `self.leq(other)`.
    #[inline]
    #[must_use]
    pub const fn leq(self, other: Self) -> bool {
        match (self, other) {
            (Self::Zero, Self::Zero | Self::Many)
            | (Self::One, Self::One | Self::Many)
            | (Self::Many, Self::Many) => true,
            (Self::Zero, Self::One)
            | (Self::One | Self::Many, Self::Zero)
            | (Self::Many, Self::One) => false,
        }
    }

    /// Usage compatibility check: true iff a binding declared with multiplicity `self`
    /// (`available`) can satisfy total usage `required_usage`.
    ///
    /// - `Zero` accepts only `Zero` usage (runtime use is a ghost leak).
    /// - `One` accepts only `One` usage (`Zero` is a linear drop; `Many` is a linear duplicate).
    /// - `Many` accepts `Zero`, `One`, or `Many`.
    #[inline]
    #[must_use]
    pub const fn sub_compatible(self, required_usage: Self) -> bool {
        required_usage.leq(self)
    }

    /// Least upper bound `self ⊔ other` in the resource lattice (`0 ⊔ 1 = ω`).
    #[inline]
    #[must_use]
    pub const fn join(self, other: Self) -> Self {
        match (self, other) {
            (Self::Zero, Self::Zero) => Self::Zero,
            (Self::One, Self::One) => Self::One,
            (Self::Zero, Self::One | Self::Many)
            | (Self::One, Self::Zero | Self::Many)
            | (Self::Many, Self::Zero | Self::One | Self::Many) => Self::Many,
        }
    }

    /// Greatest lower bound `self ⊓ other` in the resource lattice (`None` for `0 ⊓ 1`).
    #[inline]
    #[must_use]
    pub const fn meet(self, other: Self) -> Option<Self> {
        match (self, other) {
            (Self::Zero, Self::Zero) => Some(Self::Zero),
            (Self::One, Self::One) => Some(Self::One),
            (Self::Many, Self::Zero) | (Self::Zero, Self::Many) => Some(Self::Zero),
            (Self::Many, Self::One) | (Self::One, Self::Many) => Some(Self::One),
            (Self::Many, Self::Many) => Some(Self::Many),
            (Self::Zero, Self::One) | (Self::One, Self::Zero) => None,
        }
    }

    /// True if this multiplicity is strictly erased at runtime (`Qty::Zero`).
    #[inline]
    #[must_use]
    pub const fn is_erased(self) -> bool {
        matches!(self, Self::Zero)
    }

    /// True if this multiplicity is materialized at runtime (`Qty::One` or `Qty::Many`).
    #[inline]
    #[must_use]
    pub const fn is_runtime(self) -> bool {
        !self.is_erased()
    }
}

/// Site at which a `Qty::Zero` (ghost/proof) binding illegally flowed into runtime execution.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LeakSite {
    /// Ghost value used inside a runtime branch condition (`if` or `match` scrutinee).
    RuntimeBranchCondition,
    /// Ghost value returned from a runtime function.
    RuntimeReturn,
    /// Ghost value used as the address or value of a runtime memory store.
    RuntimeStore,
    /// Ghost value passed to a non-erased (`One` or `Many`) call parameter.
    RuntimeCallArg,
    /// Ghost value bound or computed into a runtime (`One` or `Many`) `let` binding.
    RuntimeValue,
}

/// Typed diagnostic returned by the QTT multiplicity & erasure checker.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum QttError {
    /// A `Qty::Zero` ghost/proof binding flowed into a runtime operation.
    GhostLeakToRuntime {
        /// The ghost binding that leaked.
        binding: BindingId,
        /// The runtime sink where the leak occurred.
        site: LeakSite,
    },
    /// A `Qty::One` (`#[blaze::linear]`) binding exited scope without being consumed.
    LinearDropped {
        /// The linear binding that was dropped unused.
        binding: BindingId,
    },
    /// A `Qty::One` (`#[blaze::linear]`) binding was consumed more than once on one path.
    LinearDuplicated {
        /// The linear binding that was used multiple times.
        binding: BindingId,
    },
    /// A `Qty::One` binding had mismatched consumption across arms of an `if`/`match`.
    LinearBranchMismatch {
        /// The linear binding whose consumption disagreed across arms.
        binding: BindingId,
        /// Consumption recorded on the earlier arm.
        arm_a_usage: Qty,
        /// Consumption recorded on the disagreeing arm.
        arm_b_usage: Qty,
    },
    /// Referenced a binding ID that is not declared or not currently in scope.
    UnknownBinding {
        /// The unknown or out-of-scope binding ID.
        binding: BindingId,
    },
    /// Declared two bindings with the same [`BindingId`].
    DuplicateBindingId {
        /// The colliding binding ID.
        binding: BindingId,
    },
    /// Malformed control-flow nesting or inconsistent call layouts for a single callee.
    MalformedControlFlow,
    /// Exceeded fixed storage, branch depth, or the evaluator's integer range.
    CapacityExceeded,
}

/// Binary integer operator used in QTT expressions and semantic-preservation evaluation.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum QttBinOp {
    /// Checked integer addition.
    Add,
    /// Checked integer subtraction.
    Sub,
    /// Checked integer multiplication.
    Mul,
    /// Equality comparison (`1` if equal, `0` otherwise).
    Eq,
    /// Less-than comparison (`1` if `<`, `0` otherwise).
    Lt,
}

/// Parameter declaration for a QTT function.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct QttParam {
    /// Unique binding identifier.
    pub id: BindingId,
    /// Human-readable parameter name.
    pub name: &'static str,
    /// Multiplicity (`Zero`, `One`, or `Many`).
    pub qty: Qty,
    /// Logical byte size (for `Zero`, reported as erased bytes).
    pub byte_size: u32,
}

impl QttParam {
    const EMPTY: Self = Self {
        id: BindingId(0),
        name: "",
        qty: Qty::Zero,
        byte_size: 0,
    };
}

/// Right-hand side expression of a `QttStmt::Let`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum QttRhs {
    /// Integer constant literal.
    ConstInt(i64),
    /// Direct use of an existing binding.
    UseVar(BindingId),
    /// Binary arithmetic or comparison over two bindings.
    BinaryOp {
        /// Operator.
        op: QttBinOp,
        /// Left operand binding.
        lhs: BindingId,
        /// Right operand binding.
        rhs: BindingId,
    },
    /// Function call whose parameter multiplicities `arg_qtys` determine whether each argument
    /// is evaluated in runtime context (`One`/`Many`) or erased proof context (`Zero`).
    Call {
        /// Deterministic callee function identifier.
        callee_id: u32,
        /// Argument bindings (only `0..usize::from(arg_count)` are live).
        args: [BindingId; MAX_QTT_CALL_ARGS],
        /// Expected multiplicity of each callee parameter (`Zero` arguments are erased!).
        arg_qtys: [Qty; MAX_QTT_CALL_ARGS],
        /// Number of active arguments (`<= MAX_QTT_CALL_ARGS`).
        arg_count: u8,
    },
    /// Construct a dependent proof witness referencing `subject` (valid ONLY in `Qty::Zero` context).
    ProofWitness {
        /// Binding the proof witness talks about (inspectable with `0` runtime usage).
        subject: BindingId,
    },
}

impl QttRhs {
    /// Convenience constructor for a call with up to [`MAX_QTT_CALL_ARGS`] typed arguments.
    pub fn call(callee_id: u32, typed_args: &[(BindingId, Qty)]) -> Result<Self, QttError> {
        if typed_args.len() > MAX_QTT_CALL_ARGS {
            return Err(QttError::CapacityExceeded);
        }
        let mut args = [BindingId(0); MAX_QTT_CALL_ARGS];
        let mut arg_qtys = [Qty::Zero; MAX_QTT_CALL_ARGS];
        for ((arg, quantity), &(binding, qty)) in args.iter_mut().zip(&mut arg_qtys).zip(typed_args) {
            *arg = binding;
            *quantity = qty;
        }
        let arg_count = u8::try_from(typed_args.len()).map_err(|_| QttError::CapacityExceeded)?;
        Ok(Self::Call {
            callee_id,
            args,
            arg_qtys,
            arg_count,
        })
    }
}

/// Structured SSA statement in [`QttIr`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum QttStmt {
    /// No-op filler slot (never executed; used for static array initialization).
    Nop,
    /// Bind `dst` with multiplicity `qty`.
    Let {
        /// Newly introduced binding ID.
        dst: BindingId,
        /// Binding name.
        name: &'static str,
        /// Declared multiplicity (`Zero` = ghost/proof, `One` = linear, `Many` = unrestricted).
        qty: Qty,
        /// Byte size of the value (`Zero` bindings erase to 0 runtime bytes).
        byte_size: u32,
        /// Right-hand side expression evaluated in context `qty`.
        rhs: QttRhs,
    },
    /// Explicitly consume a runtime binding (e.g., `DropWith::close(handle)` on a linear token).
    Consume {
        /// Binding consumed at runtime.
        binding: BindingId,
    },
    /// Runtime memory store `*addr = value`. Neither `addr` nor `value` may be `Qty::Zero`.
    Store {
        /// Destination address binding.
        addr: BindingId,
        /// Value binding to store.
        value: BindingId,
    },
    /// Erased dependent proof assertion (`ctx = Zero`). Can reference `Zero`, `One`, and `Many`
    /// bindings without consuming runtime ownership (`0 * ω = 0`).
    ProofAssert {
        /// Dependent proof witness binding.
        witness: BindingId,
        /// Subject binding being asserted over.
        subject: BindingId,
    },
    /// Begin a structured runtime `if (cond != 0)` branch.
    If {
        /// Runtime branch condition (must not be `Qty::Zero`).
        cond: BindingId,
    },
    /// Begin the `else` arm of the innermost `If`.
    Else,
    /// End the innermost `If`.
    EndIf,
    /// Begin a structured runtime `match scrutinee` statement. Exactly one tag must match.
    /// An unlisted value is a control-flow error, never an implicit fall-through arm.
    Match {
        /// Runtime scrutinee (must not be `Qty::Zero`).
        scrutinee: BindingId,
    },
    /// Begin one arm of the innermost `Match` matching constant integer `tag`.
    MatchArm {
        /// Constant tag value matched by this arm.
        tag: i64,
    },
    /// End the innermost `Match`.
    EndMatch,
    /// Return from the function with an optional runtime return value.
    Return {
        /// Optional returned binding (must not be `Qty::Zero`).
        value: Option<BindingId>,
    },
}

/// Complete fixed-capacity QTT function IR ready for multiplicity checking and ghost erasure.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct QttIr {
    /// Function name for diagnostics.
    pub fn_name: &'static str,
    params: [QttParam; MAX_QTT_BINDINGS],
    param_count: usize,
    stmts: [QttStmt; MAX_QTT_STMTS],
    stmt_count: usize,
    // A rejected append leaves a prefix which must never certify the full body.
    capacity_exceeded: bool,
}

impl QttIr {
    /// Creates an empty QTT function IR with the given name.
    #[must_use]
    pub const fn new(fn_name: &'static str) -> Self {
        Self {
            fn_name,
            params: [QttParam::EMPTY; MAX_QTT_BINDINGS],
            param_count: 0,
            stmts: [QttStmt::Nop; MAX_QTT_STMTS],
            stmt_count: 0,
            capacity_exceeded: false,
        }
    }

    /// Adds a parameter declaration to the function.
    pub fn add_param(&mut self, param: QttParam) -> Result<(), QttError> {
        if self.capacity_exceeded || self.param_count >= MAX_QTT_BINDINGS {
            self.capacity_exceeded = true;
            return Err(QttError::CapacityExceeded);
        }
        *self.params.get_mut(self.param_count).ok_or(QttError::CapacityExceeded)? = param;
        self.param_count += 1;
        Ok(())
    }

    /// Appends a statement to the function body.
    pub fn push_stmt(&mut self, stmt: QttStmt) -> Result<(), QttError> {
        if self.capacity_exceeded || self.stmt_count >= MAX_QTT_STMTS {
            self.capacity_exceeded = true;
            return Err(QttError::CapacityExceeded);
        }
        *self.stmts.get_mut(self.stmt_count).ok_or(QttError::CapacityExceeded)? = stmt;
        self.stmt_count += 1;
        Ok(())
    }

    /// Slice of declared function parameters.
    #[inline]
    #[must_use]
    pub fn params(&self) -> &[QttParam] {
        self.params.split_at(self.param_count.min(self.params.len())).0
    }

    /// Slice of body statements.
    #[inline]
    #[must_use]
    pub fn stmts(&self) -> &[QttStmt] {
        self.stmts.split_at(self.stmt_count.min(self.stmts.len())).0
    }
}

/// Summary report produced by a successful [`check_qtt`] verification pass.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct QttCheckReport {
    /// Total bindings checked (parameters + `let` bindings).
    pub total_bindings: usize,
    /// Number of `Qty::Zero` ghost/proof bindings verified leak-free.
    pub ghost_bindings: usize,
    /// Number of `Qty::One` linear bindings verified consumed exactly once.
    pub linear_bindings: usize,
    /// Number of `Qty::Many` unrestricted runtime bindings.
    pub many_bindings: usize,
    /// Number of `Zero`-context observations of runtime (`One`/`Many`) bindings (`0 * ω = 0`).
    pub ghost_observations_of_runtime: usize,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum BranchKind {
    If,
    Match,
}

#[derive(Clone, Copy, Debug)]
struct BranchFrame {
    kind: BranchKind,
    pre_usages: [Qty; MAX_QTT_BINDINGS],
    pre_active: [bool; MAX_QTT_BINDINGS],
    joined_usages: [Qty; MAX_QTT_BINDINGS],
    parent_diverged: bool,
    has_non_diverging_arm: bool,
    in_else: bool,
    tag_start: usize,
}

impl BranchFrame {
    const EMPTY: Self = Self {
        kind: BranchKind::If,
        pre_usages: [Qty::Zero; MAX_QTT_BINDINGS],
        pre_active: [false; MAX_QTT_BINDINGS],
        joined_usages: [Qty::Zero; MAX_QTT_BINDINGS],
        parent_diverged: false,
        has_non_diverging_arm: false,
        in_else: false,
        tag_start: 0,
    };
}

struct CheckState {
    ids: [BindingId; MAX_QTT_BINDINGS],
    declared_qty: [Qty; MAX_QTT_BINDINGS],
    active: [bool; MAX_QTT_BINDINGS],
    usages: [Qty; MAX_QTT_BINDINGS],
    count: usize,
    diverged: bool,
    ghost_observations_of_runtime: usize,
    frames: [BranchFrame; MAX_QTT_BRANCH_DEPTH],
    frame_depth: usize,
}

impl CheckState {
    const fn new() -> Self {
        Self {
            ids: [BindingId(0); MAX_QTT_BINDINGS],
            declared_qty: [Qty::Zero; MAX_QTT_BINDINGS],
            active: [false; MAX_QTT_BINDINGS],
            usages: [Qty::Zero; MAX_QTT_BINDINGS],
            count: 0,
            diverged: false,
            ghost_observations_of_runtime: 0,
            frames: [BranchFrame::EMPTY; MAX_QTT_BRANCH_DEPTH],
            frame_depth: 0,
        }
    }

    fn find_slot(&self, id: BindingId) -> Option<usize> {
        self.ids.iter().take(self.count).position(|&binding| binding == id)
    }

    fn declare(&mut self, id: BindingId, qty: Qty) -> Result<(), QttError> {
        if self.find_slot(id).is_some() {
            return Err(QttError::DuplicateBindingId { binding: id });
        }
        if self.count >= MAX_QTT_BINDINGS {
            return Err(QttError::CapacityExceeded);
        }
        let slot = self.count;
        *self.ids.get_mut(slot).ok_or(QttError::CapacityExceeded)? = id;
        *self.declared_qty.get_mut(slot).ok_or(QttError::CapacityExceeded)? = qty;
        *self.active.get_mut(slot).ok_or(QttError::CapacityExceeded)? = true;
        *self.usages.get_mut(slot).ok_or(QttError::CapacityExceeded)? = Qty::Zero;
        self.count += 1;
        Ok(())
    }

    fn use_binding(&mut self, id: BindingId, ctx_qty: Qty, site: LeakSite) -> Result<(), QttError> {
        let Some(slot) = self.find_slot(id) else {
            return Err(QttError::UnknownBinding { binding: id });
        };
        if !*self.active.get(slot).ok_or(QttError::CapacityExceeded)? {
            return Err(QttError::UnknownBinding { binding: id });
        }
        let avail = *self.declared_qty.get(slot).ok_or(QttError::CapacityExceeded)?;
        // Scale single use (One) by the surrounding context multiplicity (`ctx_qty * 1`).
        let delta = ctx_qty.mul(Qty::One);
        if delta.is_erased() {
            // Inside a Zero/proof context: `0 * ω = 0` and `0 * 1 = 0`.
            // Runtime bindings may be observed freely without consuming runtime ownership.
            if avail.is_runtime() {
                self.ghost_observations_of_runtime += 1;
            }
            return Ok(());
        }
        // Runtime demand can be linear or unrestricted.
        if avail.is_erased() {
            return Err(QttError::GhostLeakToRuntime { binding: id, site });
        }
        // Even after a return, erasure still visits this statement. Validate
        // its references and contexts above, but charge only reachable uses.
        if self.diverged {
            return Ok(());
        }
        let usage = self.usages.get_mut(slot).ok_or(QttError::CapacityExceeded)?;
        let next_usage = (*usage).add(delta);
        if !avail.sub_compatible(next_usage) {
            // Since `avail` is `One` (as `Zero` already errored and `Many` is compatible with all),
            // exceeding `One` means `next_usage == Many` -> linear duplication.
            return Err(QttError::LinearDuplicated { binding: id });
        }
        *usage = next_usage;
        Ok(())
    }

    fn check_scoped_linear_drops(&self, outer_active: &[bool; MAX_QTT_BINDINGS]) -> Result<(), QttError> {
        if self.diverged {
            return Ok(());
        }
        for (idx, &id) in self.ids.iter().take(self.count).enumerate() {
            if *self.active.get(idx).ok_or(QttError::CapacityExceeded)?
                && !*outer_active.get(idx).ok_or(QttError::CapacityExceeded)?
                && *self.declared_qty.get(idx).ok_or(QttError::CapacityExceeded)? == Qty::One
                && !Qty::One.sub_compatible(*self.usages.get(idx).ok_or(QttError::CapacityExceeded)?)
            {
                return Err(QttError::LinearDropped { binding: id });
            }
        }
        Ok(())
    }

    fn check_all_active_linear_consumed(&self) -> Result<(), QttError> {
        self.check_scoped_linear_drops(&[false; MAX_QTT_BINDINGS])
    }

    fn merge_arm_into_top_frame(&mut self) -> Result<(), QttError> {
        if self.frame_depth == 0 {
            return Err(QttError::MalformedControlFlow);
        }
        let top_idx = self.frame_depth - 1;
        let pre_active = self.frames.get(top_idx).ok_or(QttError::MalformedControlFlow)?.pre_active;
        self.check_scoped_linear_drops(&pre_active)?;

        if self.diverged {
            return Ok(());
        }

        let frame = self.frames.get_mut(top_idx).ok_or(QttError::MalformedControlFlow)?;
        if !frame.has_non_diverging_arm {
            frame.joined_usages = self.usages;
            frame.has_non_diverging_arm = true;
            return Ok(());
        }

        for (idx, (joined, &active)) in frame.joined_usages.iter_mut()
            .zip(&pre_active)
            .take(self.count)
            .enumerate()
        {
            if active {
                let arm_a = *joined;
                let arm_b = *self.usages.get(idx).ok_or(QttError::CapacityExceeded)?;
                match *self.declared_qty.get(idx).ok_or(QttError::CapacityExceeded)? {
                    Qty::One => {
                        if arm_a != arm_b {
                            return Err(QttError::LinearBranchMismatch {
                                binding: *self.ids.get(idx).ok_or(QttError::CapacityExceeded)?,
                                arm_a_usage: arm_a,
                                arm_b_usage: arm_b,
                            });
                        }
                    }
                    Qty::Many => {
                        *joined = arm_a.join(arm_b);
                    }
                    Qty::Zero => {
                        *joined = Qty::Zero;
                    }
                }
            }
        }
        Ok(())
    }
}

/// Checks a [`QttIr`] function for exact QTT multiplicity, linearity, branch-join agreement,
/// and ghost-to-runtime non-interference.
#[must_use = "QTT check results must be inspected"]
pub fn check_qtt(ir: &QttIr) -> Result<QttCheckReport, QttError> {
    if ir.capacity_exceeded {
        return Err(QttError::CapacityExceeded);
    }
    let mut state = CheckState::new();
    // Each live tag occupies a distinct MatchArm statement. Nested matches
    // borrow the unused suffix and release it at EndMatch.
    let mut tags = [0i64; MAX_QTT_STMTS];
    let mut tag_len = 0usize;

    for param in ir.params() {
        state.declare(param.id, param.qty)?;
    }

    for (position, &stmt) in ir.stmts().iter().enumerate() {
        if state.frame_depth != 0 {
            let frame = state.frames.get(state.frame_depth - 1).ok_or(QttError::MalformedControlFlow)?;
            if frame.kind == BranchKind::Match
                && frame.tag_start == tag_len
                && !matches!(stmt, QttStmt::MatchArm { .. } | QttStmt::Nop)
            {
                return Err(QttError::MalformedControlFlow);
            }
        }
        match stmt {
            QttStmt::Nop => {}
            QttStmt::Let {
                dst,
                name: _,
                qty,
                byte_size: _,
                rhs,
            } => {
                match rhs {
                    QttRhs::ConstInt(_) => {}
                    QttRhs::UseVar(v) => {
                        state.use_binding(v, qty, LeakSite::RuntimeValue)?;
                    }
                    QttRhs::BinaryOp { op: _, lhs, rhs } => {
                        state.use_binding(lhs, qty, LeakSite::RuntimeValue)?;
                        state.use_binding(rhs, qty, LeakSite::RuntimeValue)?;
                    }
                    QttRhs::Call {
                        callee_id,
                        args,
                        arg_qtys,
                        arg_count,
                    } => {
                        let n = usize::from(arg_count);
                        if n > MAX_QTT_CALL_ARGS {
                            return Err(QttError::CapacityExceeded);
                        }
                        // A callee has one parameter layout, even across disjoint
                        // arms. Inconsistent annotations could erase a runtime
                        // argument at one site or weaken a linearity demand.
                        for earlier in ir.stmts().iter().take(position) {
                            if let QttStmt::Let {
                                rhs: QttRhs::Call {
                                    callee_id: prior,
                                    arg_qtys: quantities,
                                    arg_count: count,
                                    ..
                                },
                                ..
                            } = earlier
                            {
                                if *prior == callee_id {
                                    if *count != arg_count || quantities.get(..n) != arg_qtys.get(..n) {
                                        return Err(QttError::MalformedControlFlow);
                                    }
                                    break;
                                }
                            }
                        }
                        for (&arg, &arg_qty) in args.iter().zip(&arg_qtys).take(n) {
                            state.use_binding(arg, qty.mul(arg_qty), LeakSite::RuntimeCallArg)?;
                        }
                    }
                    QttRhs::ProofWitness { subject } => {
                        if qty.is_runtime() {
                            return Err(QttError::GhostLeakToRuntime {
                                binding: subject,
                                site: LeakSite::RuntimeValue,
                            });
                        }
                        state.use_binding(subject, Qty::Zero, LeakSite::RuntimeValue)?;
                    }
                }
                state.declare(dst, qty)?;
            }
            QttStmt::Consume { binding } => {
                state.use_binding(binding, Qty::One, LeakSite::RuntimeValue)?;
            }
            QttStmt::Store { addr, value } => {
                state.use_binding(addr, Qty::One, LeakSite::RuntimeStore)?;
                state.use_binding(value, Qty::One, LeakSite::RuntimeStore)?;
            }
            QttStmt::ProofAssert { witness, subject } => {
                state.use_binding(witness, Qty::Zero, LeakSite::RuntimeValue)?;
                state.use_binding(subject, Qty::Zero, LeakSite::RuntimeValue)?;
            }
            QttStmt::If { cond } => {
                if state.frame_depth >= MAX_QTT_BRANCH_DEPTH {
                    return Err(QttError::CapacityExceeded);
                }
                state.use_binding(cond, Qty::One, LeakSite::RuntimeBranchCondition)?;
                let frame = BranchFrame {
                    kind: BranchKind::If,
                    pre_usages: state.usages,
                    pre_active: state.active,
                    joined_usages: [Qty::Zero; MAX_QTT_BINDINGS],
                    parent_diverged: state.diverged,
                    has_non_diverging_arm: false,
                    in_else: false,
                    tag_start: tag_len,
                };
                *state.frames.get_mut(state.frame_depth).ok_or(QttError::CapacityExceeded)? = frame;
                state.frame_depth += 1;
            }
            QttStmt::Else => {
                if state.frame_depth == 0 {
                    return Err(QttError::MalformedControlFlow);
                }
                let top_idx = state.frame_depth - 1;
                let frame = state.frames.get(top_idx).ok_or(QttError::MalformedControlFlow)?;
                if frame.kind != BranchKind::If || frame.in_else {
                    return Err(QttError::MalformedControlFlow);
                }
                state.merge_arm_into_top_frame()?;
                let frame = state.frames.get_mut(top_idx).ok_or(QttError::MalformedControlFlow)?;
                frame.in_else = true;
                state.usages = frame.pre_usages;
                state.active = frame.pre_active;
                state.diverged = frame.parent_diverged;
            }
            QttStmt::EndIf => {
                if state.frame_depth == 0 {
                    return Err(QttError::MalformedControlFlow);
                }
                let top_idx = state.frame_depth - 1;
                let frame = state.frames.get(top_idx).ok_or(QttError::MalformedControlFlow)?;
                if frame.kind != BranchKind::If {
                    return Err(QttError::MalformedControlFlow);
                }
                state.merge_arm_into_top_frame()?;
                let frame = state.frames.get(top_idx).ok_or(QttError::MalformedControlFlow)?;
                if !frame.in_else {
                    // One-armed `if` has an implicit fall-through `else` arm with `pre_usages`.
                    state.usages = frame.pre_usages;
                    state.active = frame.pre_active;
                    state.diverged = frame.parent_diverged;
                    state.merge_arm_into_top_frame()?;
                }
                let frame = state.frames.get(top_idx).ok_or(QttError::MalformedControlFlow)?;
                state.frame_depth -= 1;
                state.active = frame.pre_active;
                if frame.has_non_diverging_arm {
                    state.usages = frame.joined_usages;
                    state.diverged = false;
                } else {
                    state.usages = frame.pre_usages;
                    state.diverged = true;
                }
            }
            QttStmt::Match { scrutinee } => {
                if state.frame_depth >= MAX_QTT_BRANCH_DEPTH {
                    return Err(QttError::CapacityExceeded);
                }
                state.use_binding(scrutinee, Qty::One, LeakSite::RuntimeBranchCondition)?;
                let frame = BranchFrame {
                    kind: BranchKind::Match,
                    pre_usages: state.usages,
                    pre_active: state.active,
                    joined_usages: [Qty::Zero; MAX_QTT_BINDINGS],
                    parent_diverged: state.diverged,
                    has_non_diverging_arm: false,
                    in_else: false,
                    tag_start: tag_len,
                };
                *state.frames.get_mut(state.frame_depth).ok_or(QttError::CapacityExceeded)? = frame;
                state.frame_depth += 1;
            }
            QttStmt::MatchArm { tag } => {
                if state.frame_depth == 0 {
                    return Err(QttError::MalformedControlFlow);
                }
                let top_idx = state.frame_depth - 1;
                let frame = state.frames.get(top_idx).ok_or(QttError::MalformedControlFlow)?;
                if frame.kind != BranchKind::Match {
                    return Err(QttError::MalformedControlFlow);
                }
                let start = frame.tag_start;
                if tags.get(start..tag_len).ok_or(QttError::MalformedControlFlow)?.contains(&tag) {
                    return Err(QttError::MalformedControlFlow);
                }
                if tag_len > start {
                    state.merge_arm_into_top_frame()?;
                }
                *tags.get_mut(tag_len).ok_or(QttError::CapacityExceeded)? = tag;
                tag_len += 1;
                let frame = state.frames.get(top_idx).ok_or(QttError::MalformedControlFlow)?;
                state.usages = frame.pre_usages;
                state.active = frame.pre_active;
                state.diverged = frame.parent_diverged;
            }
            QttStmt::EndMatch => {
                if state.frame_depth == 0 {
                    return Err(QttError::MalformedControlFlow);
                }
                let top_idx = state.frame_depth - 1;
                let frame = state.frames.get(top_idx).ok_or(QttError::MalformedControlFlow)?;
                if frame.kind != BranchKind::Match
                    || frame.tag_start == tag_len
                {
                    return Err(QttError::MalformedControlFlow);
                }
                state.merge_arm_into_top_frame()?;
                let frame = state.frames.get(top_idx).ok_or(QttError::MalformedControlFlow)?;
                tag_len = frame.tag_start;
                state.frame_depth -= 1;
                state.active = frame.pre_active;
                if frame.has_non_diverging_arm {
                    state.usages = frame.joined_usages;
                    state.diverged = false;
                } else {
                    state.usages = frame.pre_usages;
                    state.diverged = true;
                }
            }
            QttStmt::Return { value } => {
                if let Some(ret_id) = value {
                    state.use_binding(ret_id, Qty::One, LeakSite::RuntimeReturn)?;
                }
                if !state.diverged {
                    state.check_all_active_linear_consumed()?;
                    state.diverged = true;
                }
            }
        }
    }

    if state.frame_depth != 0 {
        return Err(QttError::MalformedControlFlow);
    }
    if !state.diverged {
        state.check_all_active_linear_consumed()?;
    }

    let mut ghost_bindings = 0usize;
    let mut linear_bindings = 0usize;
    let mut many_bindings = 0usize;
    for &qty in state.declared_qty.iter().take(state.count) {
        match qty {
            Qty::Zero => ghost_bindings += 1,
            Qty::One => linear_bindings += 1,
            Qty::Many => many_bindings += 1,
        }
    }

    Ok(QttCheckReport {
        total_bindings: state.count,
        ghost_bindings,
        linear_bindings,
        many_bindings,
        ghost_observations_of_runtime: state.ghost_observations_of_runtime,
    })
}

/// Runtime-only multiplicity (excludes `Qty::Zero` by type construction!).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RuntimeQty {
    /// Linear runtime binding (`1`).
    One,
    /// Unrestricted runtime binding (`ω`).
    Many,
}

/// Erased runtime parameter (zero ghost parameters remain).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ErasedParam {
    /// Original binding identifier.
    pub id: BindingId,
    /// Parameter name.
    pub name: &'static str,
    /// Non-zero runtime multiplicity.
    pub qty: RuntimeQty,
    /// Runtime byte size.
    pub byte_size: u32,
}

impl ErasedParam {
    const EMPTY: Self = Self {
        id: BindingId(0),
        name: "",
        qty: RuntimeQty::Many,
        byte_size: 0,
    };
}

/// Erased runtime right-hand side (contains zero `ProofWitness` nodes and zero `Zero` call args).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ErasedRhs {
    /// Integer constant literal.
    ConstInt(i64),
    /// Direct use of a runtime binding.
    UseVar(BindingId),
    /// Binary integer operation.
    BinaryOp {
        /// Operator.
        op: QttBinOp,
        /// Left operand binding.
        lhs: BindingId,
        /// Right operand binding.
        rhs: BindingId,
    },
    /// Runtime call with all `Qty::Zero` proof arguments stripped.
    Call {
        /// Callee identifier.
        callee_id: u32,
        /// Runtime arguments only (`0..usize::from(arg_count)`).
        args: [BindingId; MAX_QTT_CALL_ARGS],
        /// Number of runtime arguments remaining.
        arg_count: u8,
    },
}

/// Erased runtime statement (zero ghost bindings or proof assertions remain).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ErasedStmt {
    /// Filler slot.
    Nop,
    /// Runtime `let` binding.
    Let {
        /// Binding ID.
        dst: BindingId,
        /// Binding name.
        name: &'static str,
        /// Runtime multiplicity (`One` or `Many`).
        qty: RuntimeQty,
        /// Runtime byte size.
        byte_size: u32,
        /// Erased right-hand side.
        rhs: ErasedRhs,
    },
    /// Runtime linear consumption.
    Consume {
        /// Consumed binding.
        binding: BindingId,
    },
    /// Runtime memory store.
    Store {
        /// Address binding.
        addr: BindingId,
        /// Value binding.
        value: BindingId,
    },
    /// Runtime `if` branch.
    If {
        /// Runtime condition.
        cond: BindingId,
    },
    /// `else` arm.
    Else,
    /// End of `if`.
    EndIf,
    /// Runtime `match` branch. An unlisted tag is a control-flow error.
    Match {
        /// Runtime scrutinee.
        scrutinee: BindingId,
    },
    /// Constant match arm.
    MatchArm {
        /// Matched tag.
        tag: i64,
    },
    /// End of `match`.
    EndMatch,
    /// Runtime return.
    Return {
        /// Optional returned runtime binding.
        value: Option<BindingId>,
    },
}

/// Result of [`erase_ghost`]: verified runtime-only IR with `ghost_nodes_remaining == 0`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ErasedIr {
    /// Function name.
    pub fn_name: &'static str,
    runtime_params: [ErasedParam; MAX_QTT_BINDINGS],
    runtime_param_count: usize,
    runtime_stmts: [ErasedStmt; MAX_QTT_STMTS],
    runtime_stmt_count: usize,
    /// Number of `Qty::Zero` parameters and `let` bindings erased.
    pub ghost_bindings_erased: usize,
    /// Number of ghost statements (`Let { qty: Zero }` and `ProofAssert`) erased.
    pub ghost_stmts_erased: usize,
    /// Number of `Qty::Zero` call arguments stripped from runtime call sites.
    pub ghost_call_args_erased: usize,
    /// Total logical ghost bytes eliminated (0 runtime footprint).
    pub ghost_bytes_erased: u64,
    /// Post-erasure audit count of remaining ghost nodes (always `0`).
    pub ghost_nodes_remaining: usize,
    /// Verification report from the mandatory pre-erasure [`check_qtt`] pass.
    pub check_report: QttCheckReport,
}

impl ErasedIr {
    /// Slice of runtime-only parameters.
    #[inline]
    #[must_use]
    pub fn runtime_params(&self) -> &[ErasedParam] {
        self.runtime_params.split_at(self.runtime_param_count.min(self.runtime_params.len())).0
    }

    /// Slice of runtime-only statements.
    #[inline]
    #[must_use]
    pub fn runtime_stmts(&self) -> &[ErasedStmt] {
        self.runtime_stmts.split_at(self.runtime_stmt_count.min(self.runtime_stmts.len())).0
    }
}

/// Checks `ir` via [`check_qtt`] and erases every `Qty::Zero` parameter, `let` binding,
/// `ProofAssert`, and `Zero`-multiplicity call argument, guaranteeing `ghost_nodes_remaining == 0`.
#[must_use = "erased QTT IR must be inspected"]
pub fn erase_ghost(ir: &QttIr) -> Result<ErasedIr, QttError> {
    let check_report = check_qtt(ir)?;

    let mut ghost_ids = [BindingId(0); MAX_QTT_BINDINGS];
    let mut ghost_id_count = 0usize;

    let mut runtime_params = [ErasedParam::EMPTY; MAX_QTT_BINDINGS];
    let mut runtime_param_count = 0usize;
    let mut runtime_stmts = [ErasedStmt::Nop; MAX_QTT_STMTS];
    let mut runtime_stmt_count = 0usize;

    let mut ghost_bindings_erased = 0usize;
    let mut ghost_stmts_erased = 0usize;
    let mut ghost_call_args_erased = 0usize;
    let mut ghost_bytes_erased = 0u64;

    for param in ir.params() {
        match param.qty {
            Qty::Zero => {
                *ghost_ids.get_mut(ghost_id_count).ok_or(QttError::CapacityExceeded)? = param.id;
                ghost_id_count += 1;
                ghost_bindings_erased += 1;
                ghost_bytes_erased = ghost_bytes_erased
                    .checked_add(u64::from(param.byte_size))
                    .ok_or(QttError::CapacityExceeded)?;
            }
            Qty::One => {
                *runtime_params.get_mut(runtime_param_count).ok_or(QttError::CapacityExceeded)? = ErasedParam {
                    id: param.id,
                    name: param.name,
                    qty: RuntimeQty::One,
                    byte_size: param.byte_size,
                };
                runtime_param_count += 1;
            }
            Qty::Many => {
                *runtime_params.get_mut(runtime_param_count).ok_or(QttError::CapacityExceeded)? = ErasedParam {
                    id: param.id,
                    name: param.name,
                    qty: RuntimeQty::Many,
                    byte_size: param.byte_size,
                };
                runtime_param_count += 1;
            }
        }
    }

    for &stmt in ir.stmts() {
        let erased = match stmt {
            QttStmt::Nop => continue,
            QttStmt::ProofAssert { .. } => {
                ghost_stmts_erased += 1;
                continue;
            }
            QttStmt::Let {
                dst,
                name,
                qty,
                byte_size,
                rhs,
            } => {
                let runtime_qty = match qty {
                    Qty::Zero => {
                        *ghost_ids.get_mut(ghost_id_count).ok_or(QttError::CapacityExceeded)? = dst;
                        ghost_id_count += 1;
                        ghost_bindings_erased += 1;
                        ghost_stmts_erased += 1;
                        ghost_bytes_erased = ghost_bytes_erased
                            .checked_add(u64::from(byte_size))
                            .ok_or(QttError::CapacityExceeded)?;
                        continue;
                    }
                    Qty::One => RuntimeQty::One,
                    Qty::Many => RuntimeQty::Many,
                };
                let erased_rhs = match rhs {
                    QttRhs::ConstInt(v) => ErasedRhs::ConstInt(v),
                    QttRhs::UseVar(v) => ErasedRhs::UseVar(v),
                    QttRhs::BinaryOp { op, lhs, rhs } => ErasedRhs::BinaryOp { op, lhs, rhs },
                    QttRhs::Call {
                        callee_id,
                        args,
                        arg_qtys,
                        arg_count,
                    } => {
                        let mut kept_args = [BindingId(0); MAX_QTT_CALL_ARGS];
                        let mut kept_count = 0usize;
                        let n = usize::from(arg_count);
                        let live = args.get(..n).ok_or(QttError::CapacityExceeded)?;
                        for (&arg, &arg_qty) in live.iter().zip(&arg_qtys) {
                            if arg_qty.is_erased() {
                                ghost_call_args_erased += 1;
                            } else {
                                *kept_args.get_mut(kept_count).ok_or(QttError::CapacityExceeded)? = arg;
                                kept_count += 1;
                            }
                        }
                        let erased_count =
                            u8::try_from(kept_count).map_err(|_| QttError::CapacityExceeded)?;
                        ErasedRhs::Call {
                            callee_id,
                            args: kept_args,
                            arg_count: erased_count,
                        }
                    }
                    QttRhs::ProofWitness { subject } => {
                        // Already prevented by `check_qtt` above; fail loud defensively.
                        return Err(QttError::GhostLeakToRuntime {
                            binding: subject,
                            site: LeakSite::RuntimeValue,
                        });
                    }
                };
                ErasedStmt::Let {
                    dst,
                    name,
                    qty: runtime_qty,
                    byte_size,
                    rhs: erased_rhs,
                }
            }
            QttStmt::Consume { binding } => ErasedStmt::Consume { binding },
            QttStmt::Store { addr, value } => ErasedStmt::Store { addr, value },
            QttStmt::If { cond } => ErasedStmt::If { cond },
            QttStmt::Else => ErasedStmt::Else,
            QttStmt::EndIf => ErasedStmt::EndIf,
            QttStmt::Match { scrutinee } => ErasedStmt::Match { scrutinee },
            QttStmt::MatchArm { tag } => ErasedStmt::MatchArm { tag },
            QttStmt::EndMatch => ErasedStmt::EndMatch,
            QttStmt::Return { value } => ErasedStmt::Return { value },
        };
        *runtime_stmts.get_mut(runtime_stmt_count).ok_or(QttError::CapacityExceeded)? = erased;
        runtime_stmt_count += 1;
    }

    let ghost_slice = ghost_ids.get(..ghost_id_count).ok_or(QttError::CapacityExceeded)?;
    audit_erased_ghost_refs(
        runtime_params.get(..runtime_param_count).ok_or(QttError::CapacityExceeded)?,
        runtime_stmts.get(..runtime_stmt_count).ok_or(QttError::CapacityExceeded)?,
        ghost_slice,
    )?;

    Ok(ErasedIr {
        fn_name: ir.fn_name,
        runtime_params,
        runtime_param_count,
        runtime_stmts,
        runtime_stmt_count,
        ghost_bindings_erased,
        ghost_stmts_erased,
        ghost_call_args_erased,
        ghost_bytes_erased,
        ghost_nodes_remaining: 0,
        check_report,
    })
}

fn audit_erased_ghost_refs(
    params: &[ErasedParam],
    stmts: &[ErasedStmt],
    ghost_ids: &[BindingId],
) -> Result<(), QttError> {
    let runtime = |binding: BindingId, site: LeakSite| {
        if ghost_ids.contains(&binding) {
            Err(QttError::GhostLeakToRuntime { binding, site })
        } else {
            Ok(())
        }
    };
    for p in params {
        runtime(p.id, LeakSite::RuntimeValue)?;
    }
    for &stmt in stmts {
        match stmt {
            ErasedStmt::Nop
            | ErasedStmt::Else
            | ErasedStmt::EndIf
            | ErasedStmt::MatchArm { .. }
            | ErasedStmt::EndMatch
            | ErasedStmt::Return { value: None } => {}
            ErasedStmt::Let { dst, rhs, .. } => {
                runtime(dst, LeakSite::RuntimeValue)?;
                match rhs {
                    ErasedRhs::ConstInt(_) => {}
                    ErasedRhs::UseVar(v) => runtime(v, LeakSite::RuntimeValue)?,
                    ErasedRhs::BinaryOp { lhs, rhs, .. } => {
                        runtime(lhs, LeakSite::RuntimeValue)?;
                        runtime(rhs, LeakSite::RuntimeValue)?;
                    }
                    ErasedRhs::Call { args, arg_count, .. } => {
                        let live = args.get(..usize::from(arg_count))
                            .ok_or(QttError::CapacityExceeded)?;
                        for &arg in live {
                            runtime(arg, LeakSite::RuntimeCallArg)?;
                        }
                    }
                }
            }
            ErasedStmt::Consume { binding } => runtime(binding, LeakSite::RuntimeValue)?,
            ErasedStmt::If { cond } | ErasedStmt::Match { scrutinee: cond } => {
                runtime(cond, LeakSite::RuntimeBranchCondition)?;
            }
            ErasedStmt::Store { addr, value } => {
                runtime(addr, LeakSite::RuntimeStore)?;
                runtime(value, LeakSite::RuntimeStore)?;
            }
            ErasedStmt::Return { value: Some(v) } => runtime(v, LeakSite::RuntimeReturn)?,
        }
    }
    Ok(())
}

/// Deterministic runtime evaluation result used to verify erasure semantic preservation.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RuntimeEvalOutcome {
    /// Optional return value produced by `Return`.
    pub return_value: Option<i64>,
    /// Ordered `(address, value)` memory stores performed at runtime.
    pub stores: [(i64, i64); MAX_EVAL_STORES],
    // Only the capacity-checked evaluator may advance the slice boundary.
    store_count: usize,
}

impl RuntimeEvalOutcome {
    const fn empty() -> Self {
        Self {
            return_value: None,
            stores: [(0, 0); MAX_EVAL_STORES],
            store_count: 0,
        }
    }

    /// Slice of `(address, value)` runtime stores performed.
    #[inline]
    #[must_use]
    pub fn stores_slice(&self) -> &[(i64, i64)] {
        self.stores.split_at(self.store_count.min(self.stores.len())).0
    }
}

fn eval_binop(op: QttBinOp, lhs: i64, rhs: i64) -> Result<i64, QttError> {
    match op {
        QttBinOp::Add => lhs.checked_add(rhs),
        QttBinOp::Sub => lhs.checked_sub(rhs),
        QttBinOp::Mul => lhs.checked_mul(rhs),
        QttBinOp::Eq => Some(i64::from(lhs == rhs)),
        QttBinOp::Lt => Some(i64::from(lhs < rhs)),
    }
    .ok_or(QttError::CapacityExceeded)
}

fn eval_call_deterministic(callee_id: u32, args: &[i64]) -> Result<i64, QttError> {
    let mut acc = i64::from(callee_id);
    for &arg in args {
        acc = acc.checked_mul(31)
            .and_then(|v| v.checked_add(arg))
            .ok_or(QttError::CapacityExceeded)?;
    }
    Ok(acc)
}

struct EvalEnv {
    ids: [BindingId; MAX_QTT_BINDINGS],
    vals: [i64; MAX_QTT_BINDINGS],
    len: usize,
}

impl EvalEnv {
    const fn new() -> Self {
        Self {
            ids: [BindingId(0); MAX_QTT_BINDINGS],
            vals: [0; MAX_QTT_BINDINGS],
            len: 0,
        }
    }

    fn set(&mut self, id: BindingId, val: i64) -> Result<(), QttError> {
        if self.ids.get(..self.len).ok_or(QttError::CapacityExceeded)?.contains(&id) {
            return Err(QttError::DuplicateBindingId { binding: id });
        }
        if self.len >= MAX_QTT_BINDINGS {
            return Err(QttError::CapacityExceeded);
        }
        *self.ids.get_mut(self.len).ok_or(QttError::CapacityExceeded)? = id;
        *self.vals.get_mut(self.len).ok_or(QttError::CapacityExceeded)? = val;
        self.len += 1;
        Ok(())
    }

    fn get(&self, id: BindingId) -> Result<i64, QttError> {
        self.ids.iter().zip(&self.vals).take(self.len)
            .find_map(|(&key, &value)| (key == id).then_some(value))
            .ok_or(QttError::UnknownBinding { binding: id })
    }
}

#[derive(Clone, Copy)]
struct EvalControl {
    parent_exec: bool,
    active_exec: bool,
    matched_any: bool,
    scrutinee_val: i64,
}

impl EvalControl {
    const EMPTY: Self = Self {
        parent_exec: true,
        active_exec: true,
        matched_any: false,
        scrutinee_val: 0,
    };
}

/// Evaluates the runtime semantics of a checked [`QttIr`] under concrete parameter inputs,
/// ignoring `Qty::Zero` ghost bindings and proof assertions.
#[must_use = "evaluation outcome must be inspected"]
pub fn eval_qtt_runtime(
    ir: &QttIr,
    param_inputs: &[(BindingId, i64)],
) -> Result<RuntimeEvalOutcome, QttError> {
    check_qtt(ir)?;
    let mut env = EvalEnv::new();
    for &(id, val) in param_inputs {
        if !ir.params().iter().any(|param| param.id == id) {
            return Err(QttError::UnknownBinding { binding: id });
        }
        env.set(id, val)?;
    }
    for param in ir.params() {
        if param.qty.is_runtime() {
            env.get(param.id)?;
        }
    }
    let mut outcome = RuntimeEvalOutcome::empty();
    let mut stack = [EvalControl::EMPTY; MAX_QTT_BRANCH_DEPTH];
    let mut depth = 0usize;
    let mut executing = true;

    for &stmt in ir.stmts() {
        match stmt {
            QttStmt::Nop | QttStmt::ProofAssert { .. } => {}
            QttStmt::Let { dst, qty, rhs, .. } => {
                if executing && qty.is_runtime() {
                    let val = match rhs {
                        QttRhs::ConstInt(c) => c,
                        QttRhs::UseVar(v) => env.get(v)?,
                        QttRhs::BinaryOp { op, lhs, rhs } => {
                            eval_binop(op, env.get(lhs)?, env.get(rhs)?)?
                        }
                        QttRhs::Call {
                            callee_id,
                            args,
                            arg_qtys,
                            arg_count,
                        } => {
                            let mut rt_vals = [0i64; MAX_QTT_CALL_ARGS];
                            let mut rt_len = 0usize;
                            let live = args.get(..usize::from(arg_count)).ok_or(QttError::CapacityExceeded)?;
                            for (&arg, &arg_qty) in live.iter().zip(&arg_qtys) {
                                if arg_qty.is_runtime() {
                                    *rt_vals.get_mut(rt_len).ok_or(QttError::CapacityExceeded)? = env.get(arg)?;
                                    rt_len += 1;
                                }
                            }
                            let values = rt_vals.get(..rt_len).ok_or(QttError::CapacityExceeded)?;
                            eval_call_deterministic(callee_id, values)?
                        }
                        QttRhs::ProofWitness { subject } => {
                            return Err(QttError::GhostLeakToRuntime {
                                binding: subject,
                                site: LeakSite::RuntimeValue,
                            });
                        }
                    };
                    env.set(dst, val)?;
                }
            }
            QttStmt::Consume { binding } => {
                if executing {
                    let _val = env.get(binding)?;
                }
            }
            QttStmt::Store { addr, value } => {
                if executing {
                    let store = outcome.stores.get_mut(outcome.store_count)
                        .ok_or(QttError::CapacityExceeded)?;
                    *store = (env.get(addr)?, env.get(value)?);
                    outcome.store_count += 1;
                }
            }
            QttStmt::If { cond } => {
                if depth >= MAX_QTT_BRANCH_DEPTH {
                    return Err(QttError::CapacityExceeded);
                }
                let take_then = executing && env.get(cond)? != 0;
                *stack.get_mut(depth).ok_or(QttError::CapacityExceeded)? = EvalControl {
                    parent_exec: executing,
                    active_exec: take_then,
                    matched_any: take_then,
                    scrutinee_val: 0,
                };
                depth += 1;
                executing = take_then;
            }
            QttStmt::Else => {
                if depth == 0 {
                    return Err(QttError::MalformedControlFlow);
                }
                let top = stack.get_mut(depth - 1).ok_or(QttError::MalformedControlFlow)?;
                top.active_exec = top.parent_exec && !top.matched_any;
                executing = top.active_exec;
            }
            QttStmt::EndIf | QttStmt::EndMatch => {
                if depth == 0 {
                    return Err(QttError::MalformedControlFlow);
                }
                depth -= 1;
                let frame = stack.get(depth).ok_or(QttError::MalformedControlFlow)?;
                if matches!(stmt, QttStmt::EndMatch) && frame.parent_exec && !frame.matched_any {
                    return Err(QttError::MalformedControlFlow);
                }
                executing = frame.parent_exec;
            }
            QttStmt::Match { scrutinee } => {
                if depth >= MAX_QTT_BRANCH_DEPTH {
                    return Err(QttError::CapacityExceeded);
                }
                let val = if executing { env.get(scrutinee)? } else { 0 };
                *stack.get_mut(depth).ok_or(QttError::CapacityExceeded)? = EvalControl {
                    parent_exec: executing,
                    active_exec: false,
                    matched_any: false,
                    scrutinee_val: val,
                };
                depth += 1;
                executing = false;
            }
            QttStmt::MatchArm { tag } => {
                if depth == 0 {
                    return Err(QttError::MalformedControlFlow);
                }
                let top = stack.get_mut(depth - 1).ok_or(QttError::MalformedControlFlow)?;
                let hit = top.parent_exec && !top.matched_any && top.scrutinee_val == tag;
                if hit {
                    top.matched_any = true;
                }
                top.active_exec = hit;
                executing = hit;
            }
            QttStmt::Return { value } => {
                if executing {
                    outcome.return_value = match value {
                        Some(v) => Some(env.get(v)?),
                        None => None,
                    };
                    return Ok(outcome);
                }
            }
        }
    }
    Ok(outcome)
}

/// Evaluates an [`ErasedIr`] directly under concrete runtime parameter inputs.
#[must_use = "evaluation outcome must be inspected"]
pub fn eval_erased_runtime(
    erased: &ErasedIr,
    param_inputs: &[(BindingId, i64)],
) -> Result<RuntimeEvalOutcome, QttError> {
    let mut env = EvalEnv::new();
    for &(id, val) in param_inputs {
        if !erased.runtime_params().iter().any(|param| param.id == id) {
            return Err(QttError::UnknownBinding { binding: id });
        }
        env.set(id, val)?;
    }
    for param in erased.runtime_params() {
        env.get(param.id)?;
    }
    let mut outcome = RuntimeEvalOutcome::empty();
    let mut stack = [EvalControl::EMPTY; MAX_QTT_BRANCH_DEPTH];
    let mut depth = 0usize;
    let mut executing = true;

    for &stmt in erased.runtime_stmts() {
        match stmt {
            ErasedStmt::Nop => {}
            ErasedStmt::Let { dst, rhs, .. } => {
                if executing {
                    let val = match rhs {
                        ErasedRhs::ConstInt(c) => c,
                        ErasedRhs::UseVar(v) => env.get(v)?,
                        ErasedRhs::BinaryOp { op, lhs, rhs } => {
                            eval_binop(op, env.get(lhs)?, env.get(rhs)?)?
                        }
                        ErasedRhs::Call {
                            callee_id,
                            args,
                            arg_count,
                        } => {
                            let mut rt_vals = [0i64; MAX_QTT_CALL_ARGS];
                            let n = usize::from(arg_count);
                            let live = rt_vals.get_mut(..n).ok_or(QttError::CapacityExceeded)?;
                            for (value, &arg) in live.iter_mut().zip(&args) {
                                *value = env.get(arg)?;
                            }
                            eval_call_deterministic(callee_id, live)?
                        }
                    };
                    env.set(dst, val)?;
                }
            }
            ErasedStmt::Consume { binding } => {
                if executing {
                    let _val = env.get(binding)?;
                }
            }
            ErasedStmt::Store { addr, value } => {
                if executing {
                    let store = outcome.stores.get_mut(outcome.store_count)
                        .ok_or(QttError::CapacityExceeded)?;
                    *store = (env.get(addr)?, env.get(value)?);
                    outcome.store_count += 1;
                }
            }
            ErasedStmt::If { cond } => {
                if depth >= MAX_QTT_BRANCH_DEPTH {
                    return Err(QttError::CapacityExceeded);
                }
                let take_then = executing && env.get(cond)? != 0;
                *stack.get_mut(depth).ok_or(QttError::CapacityExceeded)? = EvalControl {
                    parent_exec: executing,
                    active_exec: take_then,
                    matched_any: take_then,
                    scrutinee_val: 0,
                };
                depth += 1;
                executing = take_then;
            }
            ErasedStmt::Else => {
                if depth == 0 {
                    return Err(QttError::MalformedControlFlow);
                }
                let top = stack.get_mut(depth - 1).ok_or(QttError::MalformedControlFlow)?;
                top.active_exec = top.parent_exec && !top.matched_any;
                executing = top.active_exec;
            }
            ErasedStmt::EndIf | ErasedStmt::EndMatch => {
                if depth == 0 {
                    return Err(QttError::MalformedControlFlow);
                }
                depth -= 1;
                let frame = stack.get(depth).ok_or(QttError::MalformedControlFlow)?;
                if matches!(stmt, ErasedStmt::EndMatch) && frame.parent_exec && !frame.matched_any {
                    return Err(QttError::MalformedControlFlow);
                }
                executing = frame.parent_exec;
            }
            ErasedStmt::Match { scrutinee } => {
                if depth >= MAX_QTT_BRANCH_DEPTH {
                    return Err(QttError::CapacityExceeded);
                }
                let val = if executing { env.get(scrutinee)? } else { 0 };
                *stack.get_mut(depth).ok_or(QttError::CapacityExceeded)? = EvalControl {
                    parent_exec: executing,
                    active_exec: false,
                    matched_any: false,
                    scrutinee_val: val,
                };
                depth += 1;
                executing = false;
            }
            ErasedStmt::MatchArm { tag } => {
                if depth == 0 {
                    return Err(QttError::MalformedControlFlow);
                }
                let top = stack.get_mut(depth - 1).ok_or(QttError::MalformedControlFlow)?;
                let hit = top.parent_exec && !top.matched_any && top.scrutinee_val == tag;
                if hit {
                    top.matched_any = true;
                }
                top.active_exec = hit;
                executing = hit;
            }
            ErasedStmt::Return { value } => {
                if executing {
                    outcome.return_value = match value {
                        Some(v) => Some(env.get(v)?),
                        None => None,
                    };
                    return Ok(outcome);
                }
            }
        }
    }
    Ok(outcome)
}

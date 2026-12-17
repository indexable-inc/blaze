//! GPU Control-Flow & Value Uniformity Checking (`blaze-typeck::rules::uniformity`).
//!
//! Enforces static uniformity across GPU `expect(device)` bodies with zero runtime overhead
//! (`Uniform<T>`, `SubgroupUniform<T>`, `Varying<T>` are `#[repr(transparent)]` wrappers and
//! [`AdjustKind::UniformityWiden`] is a runtime no-op):
//!
//! 1. **3-level join-semilattice** ([`Uniformity`]):
//!    `Uniform (0) < SubgroupUniform (1) < Varying (2)` with `join = max`.
//! 2. **Coercion & LUB**:
//!    - Widening (`Uniform<T> -> SubgroupUniform<T> -> Varying<T>`) inserts
//!      [`AdjustKind::UniformityWiden`].
//!    - Narrowing (`Varying<T> -> Uniform<T>`, etc.) is refused with
//!      [`DiagCode::UniformityNarrowing`].
//!    - Multi-arm `if`/`match` LUB joins arm uniformities to their least upper bound.
//! 3. **O(1) gated control-flow stack**:
//!    Host bodies (`!self.in_device_body`) skip every uniformity check with a single boolean
//!    branch. Inside `expect(device)` bodies, branching on a condition of uniformity `u` pushes
//!    `ctrl = ctrl.join(u)` together with the condition's [`ExprId`]; divergent `break` /
//!    `return` taints the enclosing frame; local writes join with `ctrl`.
//! 4. **Call-site `CONVERGENT` verification**:
//!    Calling any callee requiring workgroup-uniform or subgroup-uniform control flow checks
//!    `ctrl <= required` and emits [`DiagCode::DivergentConvergentCall`] pointing at BOTH the
//!    convergent call expression and the divergent branch condition range.
#![blaze::sans_io]

use blaze_own::{Alloc, Vec};
use blaze_ty::effect_ty::EffectSet;

use crate::body::{Expr, Pat};
use crate::diag::{At, Because, DiagCode, PendingDiag};
use crate::error::{CheckError, Limit, Stop};
use crate::ids::{ExprId, ItemKey, LangItem};
use crate::machine::Machine;
use crate::ty::{Ty, TyView, TypeCtx};
use crate::world::World;

/// 3-level GPU uniformity join-semilattice: `Uniform (0) < SubgroupUniform (1) < Varying (2)`.
///
/// Forms a bounded join-semilattice with bottom [`Uniformity::Uniform`], top
/// [`Uniformity::Varying`], and least upper bound [`Uniformity::join`] (`max`).
#[repr(u8)]
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Default)]
pub enum Uniformity {
    /// Identical across every invocation in the workgroup / dispatch.
    #[default]
    Uniform = 0,
    /// Identical across every active lane in a subgroup / warp / SIMD-group.
    SubgroupUniform = 1,
    /// Potentially distinct per invocation / lane.
    Varying = 2,
}

impl Uniformity {
    /// Semilattice join (`max`): the least upper bound of `self` and `other`.
    #[inline]
    pub const fn join(self, other: Self) -> Self {
        if self.code() >= other.code() { self } else { other }
    }

    /// Whether a value of uniformity `self` may implicitly widen to `target` (`self <= target`).
    #[inline]
    pub const fn can_widen_to(self, target: Self) -> bool {
        self.code() <= target.code()
    }

    /// Whether current control-flow uniformity `self` satisfies a callee requiring `required`
    /// (`self <= required`).
    #[inline]
    pub const fn satisfies(self, required: Self) -> bool {
        self.can_widen_to(required)
    }

    /// Raw discriminant (`0`, `1`, or `2`).
    #[inline]
    pub const fn code(self) -> u8 {
        match self {
            Self::Uniform => 0,
            Self::SubgroupUniform => 1,
            Self::Varying => 2,
        }
    }

    /// Inverse of [`Self::code`].
    #[inline]
    pub const fn of_code(code: u8) -> Option<Self> {
        match code {
            0 => Some(Self::Uniform),
            1 => Some(Self::SubgroupUniform),
            2 => Some(Self::Varying),
            _ => None,
        }
    }

    /// Corresponding lang item for the zero-cost uniformity wrapper ADT.
    #[inline]
    pub const fn lang_item(self) -> LangItem {
        match self {
            Self::Uniform => LangItem::GpuUniform,
            Self::SubgroupUniform => LangItem::GpuSubgroupUniform,
            Self::Varying => LangItem::GpuVarying,
        }
    }

    /// Human-readable label for diagnostics.
    #[inline]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Uniform => "uniform",
            Self::SubgroupUniform => "subgroup_uniform",
            Self::Varying => "varying",
        }
    }
}

/// Planted-bug switches for DST oracle verification (Rule 43).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Default)]
pub enum UniformityPlant {
    /// Normal checking (no planted bug).
    #[default]
    None,
    /// Planted bug: silently skips `CONVERGENT` control-flow verification.
    SkipConvergenceCheck,
    /// Planted bug: permits a blocking call inside a device body.
    AllowHostAllocInDevice,
}

/// Error returned when a convergent operation is invoked under non-uniform control flow.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ConvergenceError {
    /// Call expression invoking the convergent callee.
    pub call_expr: ExprId,
    /// Divergent branch condition expression that caused control flow to diverge, if any.
    pub divergent_branch: Option<ExprId>,
    /// Actual control-flow uniformity at `call_expr`.
    pub actual: Uniformity,
    /// Minimum uniformity required by the callee.
    pub required: Uniformity,
}

/// Error returned when a `DEVICE` body performs host-only effects (`block`, `suspend`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct DeviceEffectError {
    /// Call expression performing the forbidden host effect.
    pub call_expr: ExprId,
    /// Forbidden host effect bits (`EffectSet::DEVICE_FORBIDDEN ∩ callee_effects`).
    pub forbidden: EffectSet,
}

/// One saved control-flow uniformity frame pushed when entering a branch or loop.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct CtrlFrame {
    prev_level: Uniformity,
    prev_cause: Option<ExprId>,
    is_loop: bool,
}

/// Sans-IO control-flow and value uniformity tracker for one GPU `expect(device)` body.
///
/// Unused (zero allocations beyond empty `Vec` headers) for all non-device host bodies.
pub struct UniformityTracker<'a> {
    ctrl_stack: Vec<CtrlFrame, Alloc<'a>>,
    current_level: Uniformity,
    current_cause: Option<ExprId>,
    expr_u: Vec<Uniformity, Alloc<'a>>,
    local_u: Vec<Uniformity, Alloc<'a>>,
    plant: UniformityPlant,
}

impl<'a> UniformityTracker<'a> {
    /// Creates an empty tracker with zero heap allocation on the host fast path.
    pub fn new_in(alloc: Alloc<'a>) -> Self {
        Self::with_plant_in(UniformityPlant::None, alloc)
    }

    /// Creates an empty tracker with an explicit planted-bug control (for DST verification).
    pub fn with_plant_in(plant: UniformityPlant, alloc: Alloc<'a>) -> Self {
        Self {
            ctrl_stack: Vec::new_in(alloc),
            current_level: Uniformity::Uniform,
            current_cause: None,
            expr_u: Vec::new_in(alloc),
            local_u: Vec::new_in(alloc),
            plant,
        }
    }

    /// Current control-flow uniformity level.
    #[inline]
    pub const fn current(&self) -> Uniformity {
        self.current_level
    }

    /// Divergent branch expression that most recently raised control-flow uniformity above
    /// [`Uniformity::Uniform`].
    #[inline]
    pub const fn divergent_cause(&self) -> Option<ExprId> {
        self.current_cause
    }

    /// Active branch/loop nesting depth.
    #[inline]
    pub fn depth(&self) -> usize {
        self.ctrl_stack.len()
    }

    /// Pushes a branch (`if` / `match`) controlled by `cond_expr` of uniformity `cond_u`.
    pub fn enter_branch(&mut self, cond_u: Uniformity, cond_expr: ExprId) {
        self.ctrl_stack.push(CtrlFrame {
            prev_level: self.current_level,
            prev_cause: self.current_cause,
            is_loop: false,
        });
        let joined = self.current_level.join(cond_u);
        if joined > self.current_level {
            self.current_level = joined;
            self.current_cause = Some(cond_expr);
        }
    }

    /// Pushes a loop scope so divergent `break` inside the loop taints subsequent iterations and
    /// code inside the loop body.
    pub fn enter_loop(&mut self) {
        self.ctrl_stack.push(CtrlFrame {
            prev_level: self.current_level,
            prev_cause: self.current_cause,
            is_loop: true,
        });
    }

    /// Pops the innermost branch or loop scope, restoring the enclosing uniformity level.
    pub fn leave_scope(&mut self) {
        if let Some(frame) = self.ctrl_stack.pop() {
            self.current_level = frame.prev_level;
            self.current_cause = frame.prev_cause;
        }
    }

    /// Records a `break` / `return` / `discard` executing under current control-flow uniformity.
    ///
    /// If control flow is non-uniform (`current_level > Uniform`), taints the enclosing saved
    /// frame(s) up to the target loop (or function scope for `return`) so convergent operations
    /// after a conditional early exit are rejected.
    pub fn taint_enclosing_on_early_exit(&mut self, exit_expr: ExprId, is_return: bool) {
        if self.current_level == Uniformity::Uniform {
            return;
        }
        let taint = self.current_level;
        let cause = self.current_cause.or(Some(exit_expr));
        for frame in self.ctrl_stack.iter_mut().rev() {
            // A loop's own saved frame holds the pre-loop uniformity restored once all lanes
            // reconverge after the loop exits; a `break` taints everything *inside* the loop up
            // to (not past) the loop boundary, whereas `return` taints all enclosing scopes.
            if !is_return && frame.is_loop {
                break;
            }
            if taint > frame.prev_level {
                frame.prev_level = taint;
                frame.prev_cause = cause;
            }
        }
    }

    /// Looks up the recorded uniformity of expression `e` (defaults to [`Uniformity::Uniform`]).
    #[inline]
    pub fn expr_uniformity(&self, e: ExprId) -> Uniformity {
        self.expr_u.get(e.ix()).copied().unwrap_or(Uniformity::Uniform)
    }

    fn write_slot<'b>(
        table: &'b mut Vec<Uniformity, Alloc<'a>>,
        ix: usize,
    ) -> Result<&'b mut Uniformity, CheckError> {
        // Public tracker calls may carry sparse ids. Bound each dense one-byte
        // column before reserving or initializing the gap.
        const MAX_SLOTS: usize = 1 << 24;
        if ix >= MAX_SLOTS {
            return Err(CheckError::Limit(Limit::Table));
        }
        if table.len() <= ix {
            let len = ix + 1;
            let additional = len - table.len();
            table.try_reserve(additional).map_err(crate::error::table_alloc)?;
            table.resize(len, Uniformity::Uniform);
        }
        table.get_mut(ix).ok_or(CheckError::Limit(Limit::Table))
    }

    /// Records the uniformity of expression `e`.
    pub fn set_expr_uniformity(&mut self, e: ExprId, u: Uniformity) -> Result<(), CheckError> {
        *Self::write_slot(&mut self.expr_u, e.ix())? = u;
        Ok(())
    }

    /// Looks up the recorded uniformity of local `local_ix` (defaults to [`Uniformity::Uniform`]).
    #[inline]
    pub fn local_uniformity(&self, local_ix: usize) -> Uniformity {
        self.local_u.get(local_ix).copied().unwrap_or(Uniformity::Uniform)
    }

    /// Joins a write of `rhs_u` into local `local_ix` with the current control-flow uniformity.
    pub fn record_local_write(&mut self, local_ix: usize, rhs_u: Uniformity) -> Result<(), CheckError> {
        let slot = Self::write_slot(&mut self.local_u, local_ix)?;
        *slot = slot.join(rhs_u).join(self.current_level);
        Ok(())
    }

    /// Verifies that calling a callee requiring `required` uniformity (or carrying
    /// [`EffectSet::CONVERGENT`]) is legal at `call_expr` under current control-flow uniformity.
    pub fn check_convergent_call(
        &self,
        call_expr: ExprId,
        required: Uniformity,
        callee_effects: EffectSet,
    ) -> Result<(), ConvergenceError> {
        if self.plant == UniformityPlant::SkipConvergenceCheck {
            return Ok(());
        }
        // A convergent call with no stricter explicit requirement defaults to
        // workgroup uniformity. An explicit subgroup requirement is preserved.
        let effective_req = if callee_effects.contains(EffectSet::CONVERGENT) && required == Uniformity::Varying {
            Uniformity::Uniform
        } else {
            required
        };
        if !self.current_level.satisfies(effective_req) {
            return Err(ConvergenceError {
                call_expr,
                divergent_branch: self.current_cause,
                actual: self.current_level,
                required: effective_req,
            });
        }
        Ok(())
    }

    /// Verifies that a callee invoked inside a `DEVICE` body does not carry host-only effects
    /// (`block`, `suspend`).
    pub fn check_device_callee_effects(
        &self,
        in_device_body: bool,
        call_expr: ExprId,
        callee_effects: EffectSet,
    ) -> Result<(), DeviceEffectError> {
        if !in_device_body {
            return Ok(());
        }
        let forbidden = callee_effects.intersection(EffectSet::DEVICE_FORBIDDEN);
        if forbidden.is_pure() {
            return Ok(());
        }
        if self.plant == UniformityPlant::AllowHostAllocInDevice && forbidden == EffectSet::BLOCK {
            return Ok(());
        }
        Err(DeviceEffectError { call_expr, forbidden })
    }
}

impl<W: World, C: TypeCtx> Machine<'_, '_, '_, '_, W, C> {
    /// If `ty` is one of the zero-cost uniformity wrapper lang ADTs (`Uniform<T>`,
    /// `SubgroupUniform<T>`, `Varying<T>`), returns its [`Uniformity`] level and inner type `T`.
    pub(crate) fn uniformity_wrapper(&mut self, ty: Ty) -> Result<Option<(Uniformity, Ty)>, Stop> {
        let ty = self.ty.shallow_resolve(ty);
        let TyView::Adt(k, args) = self.view(ty) else {
            return Ok(None);
        };
        if self.ty.list_len(args) != 1 {
            return Ok(None);
        }
        let inner = self.ty.list_get(args, 0);
        if self.lang(LangItem::GpuUniform)? == Some(k) {
            return Ok(Some((Uniformity::Uniform, inner)));
        }
        if self.lang(LangItem::GpuSubgroupUniform)? == Some(k) {
            return Ok(Some((Uniformity::SubgroupUniform, inner)));
        }
        if self.lang(LangItem::GpuVarying)? == Some(k) {
            return Ok(Some((Uniformity::Varying, inner)));
        }
        Ok(None)
    }

    /// Returns `true` iff coercing `src` to `dst` would narrow a uniformity wrapper
    /// (e.g. `Varying<T> -> Uniform<T>` or `SubgroupUniform<T> -> Uniform<T>`).
    pub(crate) fn is_uniformity_narrowing(&mut self, src: Ty, dst: Ty) -> Result<bool, Stop> {
        let Some((ua, _)) = self.uniformity_wrapper(src)? else { return Ok(false) };
        let Some((ub, _)) = self.uniformity_wrapper(dst)? else { return Ok(false) };
        Ok(!ua.can_widen_to(ub))
    }

    /// Computes and records the uniformity of finished expression `e` of type `ty`.
    /// Only called when `self.in_device_body` is `true` (O(1) gated).
    pub(crate) fn record_expr_uniformity(&mut self, e: ExprId, ty: Ty) -> Result<(), Stop> {
        let mut u = match self.uniformity_wrapper(ty)? {
            Some((level, _)) => level,
            None => Uniformity::Uniform,
        };
        let expr = self.body.expr(e)?;
        match expr {
            Expr::Local(p) => {
                u = u.join(self.uniformity.local_uniformity(p.ix()));
            }
            Expr::Lit(_) | Expr::Path(_) | Expr::Missing | Expr::Underscore | Expr::OffsetOf { .. } => {}
            Expr::Paren(inner)
            | Expr::Let { init: inner, .. }
            | Expr::OutRef { operand: inner }
            | Expr::Await(inner)
            | Expr::Do(inner)
            | Expr::Unary { operand: inner, .. }
            | Expr::Cast { operand: inner, .. }
            | Expr::Ref { operand: inner, .. }
            | Expr::RawRef { operand: inner, .. }
            | Expr::Field { base: inner, .. }
            | Expr::TupleField { base: inner, .. } => {
                u = u.join(self.uniformity.expr_uniformity(inner));
            }
            Expr::Binary { lhs, rhs, .. } => {
                u = u
                    .join(self.uniformity.expr_uniformity(lhs))
                    .join(self.uniformity.expr_uniformity(rhs));
            }
            Expr::Index { base, index } => {
                u = u
                    .join(self.uniformity.expr_uniformity(base))
                    .join(self.uniformity.expr_uniformity(index));
            }
            Expr::Call { callee, args } => {
                u = u.join(self.uniformity.expr_uniformity(callee));
                for &arg in self.body.expr_list(args)? {
                    u = u.join(self.uniformity.expr_uniformity(arg));
                }
            }
            Expr::MethodCall { receiver, args, .. } => {
                u = u.join(self.uniformity.expr_uniformity(receiver));
                for &arg in self.body.expr_list(args)? {
                    u = u.join(self.uniformity.expr_uniformity(arg));
                }
            }
            Expr::Assign { lhs, rhs } | Expr::AssignOp { lhs, rhs, .. } => {
                let rhs_u = self.uniformity.expr_uniformity(rhs);
                if let Expr::Local(p) = self.body.expr(lhs)? {
                    self.body.pat(p)?;
                    self.uniformity.record_local_write(p.ix(), rhs_u)?;
                }
            }
            Expr::If { cond, then, else_ } => {
                u = u
                    .join(self.uniformity.expr_uniformity(cond))
                    .join(self.uniformity.expr_uniformity(then));
                if let Some(els) = else_ {
                    u = u.join(self.uniformity.expr_uniformity(els));
                }
            }
            Expr::Match { scrutinee, arms } => {
                u = u.join(self.uniformity.expr_uniformity(scrutinee));
                for arm in self.body.arm_list(arms)? {
                    if let Some(guard) = arm.guard {
                        u = u.join(self.uniformity.expr_uniformity(guard));
                    }
                    u = u.join(self.uniformity.expr_uniformity(arm.body));
                }
            }
            Expr::Block { tail: Some(tail), .. } | Expr::ConstBlock { tail: Some(tail), .. } => {
                u = u.join(self.uniformity.expr_uniformity(tail));
            }
            Expr::Tuple { elems } | Expr::Array { elems } | Expr::FormatArgs { args: elems, .. } => {
                for &el in self.body.expr_list(elems)? {
                    u = u.join(self.uniformity.expr_uniformity(el));
                }
            }
            Expr::Repeat { elem, .. } => {
                u = u.join(self.uniformity.expr_uniformity(elem));
            }
            Expr::Struct { fields, base, .. } | Expr::Record { fields, base } => {
                for f in self.body.field_init_list(fields)? {
                    u = u.join(self.uniformity.expr_uniformity(f.expr));
                }
                if let Some(b) = base.expr() {
                    u = u.join(self.uniformity.expr_uniformity(b));
                }
            }
            Expr::Block { tail: None, .. } | Expr::ConstBlock { tail: None, .. }
            | Expr::Loop { .. } | Expr::Break { .. } | Expr::Continue { .. }
            | Expr::Return { .. } | Expr::Become { .. } | Expr::Closure { .. }
            | Expr::Defer(..) | Expr::AsyncBlock { .. } | Expr::Asm { .. } => {}
        }
        // Any expression evaluated inside divergent control flow is at least as divergent as its
        // enclosing branch unless explicitly wrapped as `Uniform<T>`.
        if self.uniformity_wrapper(ty)?.is_none() {
            u = u.join(self.uniformity.current());
        }
        self.uniformity.set_expr_uniformity(e, u)?;
        Ok(())
    }

    /// Initializes local uniformity for a `let` / parameter pattern binding in a `device` body.
    pub(crate) fn record_pat_uniformity(&mut self, p: crate::ids::PatId, ty: Ty, init: Option<ExprId>) -> Result<(), Stop> {
        if !self.in_device_body {
            return Ok(());
        }
        let mut u = match self.uniformity_wrapper(ty)? {
            Some((level, _)) => level,
            None => Uniformity::Uniform,
        };
        if let Some(init_e) = init {
            u = u.join(self.uniformity.expr_uniformity(init_e));
        }
        if matches!(self.body.pat(p)?, Pat::Bind { .. }) {
            self.uniformity.record_local_write(p.ix(), u)?;
        }
        Ok(())
    }

    /// Checks a call or method call to `callee` inside a `device` body for `CONVERGENT`
    /// control-flow requirements. Emits [`DiagCode::DivergentConvergentCall`] pointing at BOTH
    /// `call_expr` and the divergent branch condition range.
    pub(crate) fn check_convergent_callee(&mut self, call_expr: ExprId, callee: ItemKey) -> Result<(), Stop> {
        if !self.in_device_body {
            return Ok(());
        }
        let attrs = self.reads.attrs(callee)?;
        let Some(required) = attrs.required_uniformity() else {
            return Ok(());
        };
        let effects = if attrs.is_convergent() || attrs.is_subgroup_convergent() {
            EffectSet::CONVERGENT
        } else {
            EffectSet::PURE
        };
        if let Err(err) = self.uniformity.check_convergent_call(call_expr, required, effects) {
            let branch_range = err
                .divergent_branch
                .and_then(|be| self.body.expr_ranges.get(be.ix()).copied())
                .unwrap_or_default();
            self.errors = self.errors.checked_add(1).ok_or(CheckError::Limit(Limit::Table))?;
            self.diags.push(PendingDiag::because(
                DiagCode::DivergentConvergentCall,
                At::Expr(call_expr),
                Because::DivergentBranch {
                    branch_range,
                    actual: err.actual.code(),
                    required: err.required.code(),
                },
                None,
                None,
            ));
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::{ConvergenceError, Uniformity, UniformityPlant, UniformityTracker};
    use blaze_own::testing::heap;
    use blaze_ty::effect_ty::EffectSet;
    use crate::body::Expr;
    use crate::diag::{Because, DiagCode};
    use crate::ids::{ExprId, ItemKey};

    #[test]
    fn uniformity_lattice_laws_hold_exhaustively() {
        let all = [Uniformity::Uniform, Uniformity::SubgroupUniform, Uniformity::Varying];
        for &a in &all {
            // Idempotence & identity
            assert_eq!(a.join(a), a);
            assert_eq!(a.join(Uniformity::Uniform), a);
            assert_eq!(a.join(Uniformity::Varying), Uniformity::Varying);
            assert_eq!(Uniformity::of_code(a.code()), Some(a));
            for &b in &all {
                // Commutativity
                assert_eq!(a.join(b), b.join(a));
                // Widening order matches join
                assert_eq!(a.can_widen_to(b), a.join(b) == b);
                for &c in &all {
                    // Associativity
                    assert_eq!(a.join(b).join(c), a.join(b.join(c)));
                }
            }
        }
        assert_eq!(Uniformity::of_code(3), None);
    }

    #[test]
    fn tracker_reports_both_divergent_branch_and_convergent_call() {
        let h = heap();
        let mut tr = UniformityTracker::new_in(h.alloc());

        let cond_varying = ExprId(10);
        let cond_subgroup = ExprId(11);
        let barrier_call = ExprId(20);
        let subgroup_call = ExprId(21);

        // Uniform context: both workgroup barrier and subgroup op succeed.
        assert_eq!(tr.check_convergent_call(barrier_call, Uniformity::Uniform, EffectSet::CONVERGENT), Ok(()));
        assert_eq!(tr.check_convergent_call(subgroup_call, Uniformity::SubgroupUniform, EffectSet::CONVERGENT), Ok(()));

        // Enter subgroup-uniform branch: subgroup op succeeds, workgroup barrier fails pointing at cond_subgroup.
        tr.enter_branch(Uniformity::SubgroupUniform, cond_subgroup);
        assert_eq!(tr.check_convergent_call(subgroup_call, Uniformity::SubgroupUniform, EffectSet::CONVERGENT), Ok(()));
        assert_eq!(
            tr.check_convergent_call(barrier_call, Uniformity::Uniform, EffectSet::CONVERGENT),
            Err(ConvergenceError {
                call_expr: barrier_call,
                divergent_branch: Some(cond_subgroup),
                actual: Uniformity::SubgroupUniform,
                required: Uniformity::Uniform,
            })
        );

        // Nested varying branch: both fail pointing at cond_varying.
        tr.enter_branch(Uniformity::Varying, cond_varying);
        assert_eq!(
            tr.check_convergent_call(subgroup_call, Uniformity::SubgroupUniform, EffectSet::CONVERGENT),
            Err(ConvergenceError {
                call_expr: subgroup_call,
                divergent_branch: Some(cond_varying),
                actual: Uniformity::Varying,
                required: Uniformity::SubgroupUniform,
            })
        );
        tr.leave_scope();
        assert_eq!(tr.current(), Uniformity::SubgroupUniform);
        tr.leave_scope();
        assert_eq!(tr.current(), Uniformity::Uniform);
    }

    #[test]
    fn divergent_early_break_taints_enclosing_loop() {
        let h = heap();
        let mut tr = UniformityTracker::new_in(h.alloc());
        let cond = ExprId(5);
        let brk = ExprId(6);
        let after_barrier = ExprId(7);

        tr.enter_loop();
        tr.enter_branch(Uniformity::Varying, cond);
        tr.taint_enclosing_on_early_exit(brk, false);
        tr.leave_scope();
        // Inside the loop after the divergent break, control flow is now Varying!
        assert_eq!(tr.current(), Uniformity::Varying);
        assert_eq!(
            tr.check_convergent_call(after_barrier, Uniformity::Uniform, EffectSet::CONVERGENT),
            Err(ConvergenceError {
                call_expr: after_barrier,
                divergent_branch: Some(cond),
                actual: Uniformity::Varying,
                required: Uniformity::Uniform,
            })
        );
        tr.leave_scope();
        assert_eq!(tr.current(), Uniformity::Uniform);
    }

    #[test]
    fn machine_widens_joins_rejects_narrowing_and_catches_divergent_convergent_call() {
        use crate::columns::AdjustKind;
        use crate::fixture::{Bb, Fx, show};
        use crate::ids::{FloatTy, LangItem};
        use crate::infer::InferCtx;
        use crate::portable::PNode;
        use crate::world::TypeAttrs;

        let mut fx = Fx::new();
        let f32_ = fx.ty(PNode::Float(FloatTy::F32));
        let bool_ = fx.ty(PNode::Bool);
        let unit = fx.unit();
        let t0 = fx.ty(PNode::Param(0));

        let uni_adt = fx.strukt("Uniform", 1, &[("0", t0)]);
        let sub_adt = fx.strukt("SubgroupUniform", 1, &[("0", t0)]);
        let var_adt = fx.strukt("Varying", 1, &[("0", t0)]);
        fx.lang(LangItem::GpuUniform, uni_adt);
        fx.lang(LangItem::GpuSubgroupUniform, sub_adt);
        fx.lang(LangItem::GpuVarying, var_adt);

        let f32_arg = fx.list(&[f32_]);
        let uni_f32 = fx.ty(PNode::Adt(uni_adt, f32_arg));
        let sub_f32 = fx.ty(PNode::Adt(sub_adt, f32_arg));
        let var_f32 = fx.ty(PNode::Adt(var_adt, f32_arg));

        let is_pos = fx.func("is_pos", 0, &[var_f32], bool_, std::vec::Vec::new());
        let barrier = fx.func("workgroup_barrier", 0, &[], unit, std::vec::Vec::new());
        fx.set_attrs(barrier, TypeAttrs(TypeAttrs::DEVICE | TypeAttrs::CONVERGENT));

        let kernel = fx.func("kernel", 0, &[uni_f32, sub_f32, var_f32, bool_], unit, std::vec::Vec::new());
        fx.set_attrs(kernel, TypeAttrs(TypeAttrs::DEVICE));
        fx.finish();

        let run = |b: &Bb, owner: ItemKey, root: ExprId| -> crate::Checked<'static> {
            let alloc = heap().alloc();
            let mut cx = InferCtx::new_in(alloc);
            match crate::check_with(
                &b.view(owner, root),
                &fx,
                &mut cx,
                &crate::world::Needs::new_in(alloc),
                crate::machine::Plant::None,
                alloc,
            ) {
                Ok(crate::Outcome::Done(c)) => c,
                Ok(crate::Outcome::Need(n)) => panic!("unexpected need: {n:?}"),
                Err(err) => panic!("kernel check failed: {err:?}"),
            }
        };

        // 1. Valid: widening `Uniform<f32> -> Varying<f32>`, 3-arm LUB -> `Varying<f32>`, and
        //    convergent `workgroup_barrier()` inside a uniform `if`.
        {
            let mut b = Bb::new();
            let p_u = b.param("u");
            let p_s = b.param("s");
            let p_v = b.param("v");
            let p_flag = b.param("flag");

            // let w: Varying<f32> = u; (UniformityWiden)
            let w_pat = b.bind("w");
            let u_expr = b.local(p_u);
            let f32_b = b.ty(PNode::Float(FloatTy::F32));
            let Ok(f32_b_list) = b.t.intern_list(&[f32_b]) else { panic!("failed to intern varying arguments") };
            let var_f32_b = b.ty(PNode::Adt(var_adt, f32_b_list));
            let s1 = b.let_(w_pat, Some(var_f32_b), u_expr);

            // let lub = match flag { _ => u, _ => s, _ => v }; -> Varying<f32>
            let scr = b.local(p_flag);
            let a0 = b.local(p_u);
            let a1 = b.local(p_s);
            let a2 = b.local(p_v);
            let w0 = b.wild();
            let w1 = b.wild();
            let w2 = b.wild();
            let m = b.match_(scr, &[(w0, a0), (w1, a1), (w2, a2)]);
            let lub_pat = b.bind("lub");
            let s2 = b.let_(lub_pat, None, m);

            // if flag { workgroup_barrier(); } (uniform branch -> clean!)
            let c_uni = b.local(p_flag);
            let bf = b.path(&["workgroup_barrier"]);
            let bc = b.call(bf, &[]);
            let if_uni = b.e(Expr::If { cond: c_uni, then: bc, else_: None });
            let s3 = b.semi(if_uni);

            let root = b.block(&[s1, s2, s3], None);
            let checked = run(&b, kernel, root);
            assert!(checked.diags.is_empty(), "expected clean device kernel, got {:?}", checked.diags);
            assert_eq!(show(&fx, checked.types.view(), checked.local_ty[lub_pat.ix()]), "Varying<f32>");
            let has_widen = (0..checked.adjusts.len())
                .any(|i| checked.adjusts.column::<0>()[i] == u_expr && checked.adjusts.column::<1>()[i] == AdjustKind::UniformityWiden);
            assert!(has_widen, "expected AdjustKind::UniformityWiden on Uniform -> Varying");
        }

        // 2. Rejected: narrowing `Varying<f32> -> Uniform<f32>` emits `UniformityNarrowing`, and
        //    calling `workgroup_barrier()` inside a divergent `if is_pos(v)` emits
        //    `DivergentConvergentCall` pointing at BOTH the call and the divergent branch.
        {
            let mut b = Bb::new();
            let _p_u = b.param("u");
            let _p_s = b.param("s");
            let p_v = b.param("v");
            let _p_flag = b.param("flag");

            // let bad: Uniform<f32> = v;
            let bad_pat = b.bind("bad");
            let v_expr = b.local(p_v);
            let f32_b = b.ty(PNode::Float(FloatTy::F32));
            let Ok(f32_b_list) = b.t.intern_list(&[f32_b]) else { panic!("failed to intern uniform arguments") };
            let uni_f32_b = b.ty(PNode::Adt(uni_adt, f32_b_list));
            let s1 = b.let_(bad_pat, Some(uni_f32_b), v_expr);

            // if is_pos(v) { workgroup_barrier(); }
            let is_pos_p = b.path(&["is_pos"]);
            let v_arg = b.local(p_v);
            let cond = b.call(is_pos_p, &[v_arg]);
            let bf = b.path(&["workgroup_barrier"]);
            let call = b.call(bf, &[]);
            let if_div = b.e(Expr::If { cond, then: call, else_: None });
            let s2 = b.semi(if_div);

            let root = b.block(&[s1, s2], None);
            let checked = run(&b, kernel, root);
            let _ = is_pos;
            assert!(
                checked.diags.iter().any(|d| d.code == DiagCode::UniformityNarrowing),
                "expected UniformityNarrowing diag, got {:?}",
                checked.diags
            );
            let Some(div_diag) = checked.diags.iter().find(|d| d.code == DiagCode::DivergentConvergentCall) else {
                panic!("expected DivergentConvergentCall diag")
            };
            assert!(
                matches!(
                    div_diag.because,
                    Some(Because::DivergentBranch { actual: 2, required: 0, .. })
                ),
                "expected DivergentBranch(Varying -> Uniform), got {:?}",
                div_diag.because
            );
        }
    }

    /// `blaze-sim` DST property testing random nested `DEVICE` CFGs with divergent branches,
    /// early breaks/returns, `CONVERGENT` calls, and host-only effects (`BLOCK`/`SUSPEND`)
    /// against an independent reference oracle.
    fn device_uniformity_dst_property(tape: &blaze_sim::Tape, plant: UniformityPlant) -> Result<(), blaze_sim::Broke> {
        let h = heap();
        let mut tr = UniformityTracker::with_plant_in(plant, h.alloc());

        // Reference oracle mirroring the exact control-flow uniformity stack.
        let mut oracle_stack: std::vec::Vec<(Uniformity, bool)> = std::vec::Vec::new();
        let mut oracle_cur = Uniformity::Uniform;

        let steps = tape.range(1..25, "steps");
        for step in 0..steps {
            let Ok(id) = u32::try_from(step + 1) else { panic!("at most 24 steps") };
            let expr = ExprId(id);
            match tape.range(0..6, "action") {
                // Enter branch with random uniformity level (0..=2).
                0 => {
                    let Ok(code) = u8::try_from(tape.range(0..3, "cond_u")) else { panic!("three levels") };
                    let Some(cond_u) = Uniformity::of_code(code) else { panic!("invalid uniformity level {code}") };
                    tr.enter_branch(cond_u, expr);
                    oracle_stack.push((oracle_cur, false));
                    oracle_cur = oracle_cur.join(cond_u);
                    if tr.current() != oracle_cur {
                        return Err(blaze_sim::Broke::Oracle(std::format!(
                            "branch level mismatch: got {:?}, expected {:?}",
                            tr.current(),
                            oracle_cur
                        )));
                    }
                }
                // Enter loop.
                1 => {
                    tr.enter_loop();
                    oracle_stack.push((oracle_cur, true));
                    if tr.current() != oracle_cur {
                        return Err(blaze_sim::Broke::Oracle(std::format!(
                            "loop level mismatch: got {:?}, expected {:?}",
                            tr.current(),
                            oracle_cur
                        )));
                    }
                }
                // Leave innermost scope.
                2 if !oracle_stack.is_empty() => {
                    tr.leave_scope();
                    let Some((prev, _)) = oracle_stack.pop() else { panic!("expected a saved scope") };
                    oracle_cur = prev;
                    if tr.current() != oracle_cur {
                        return Err(blaze_sim::Broke::Oracle(std::format!(
                            "leave_scope mismatch: got {:?}, expected {:?}",
                            tr.current(),
                            oracle_cur
                        )));
                    }
                }
                // Early exit (`break` or `return`).
                3 => {
                    let is_return = tape.range(0..2, "is_return") == 1;
                    tr.taint_enclosing_on_early_exit(expr, is_return);
                    if oracle_cur > Uniformity::Uniform {
                        for (lvl, is_loop) in oracle_stack.iter_mut().rev() {
                            if !is_return && *is_loop {
                                break;
                            }
                            *lvl = lvl.join(oracle_cur);
                        }
                    }
                }
                // Call a convergent op (requiring Uniform or SubgroupUniform).
                4 => {
                    let req = if tape.range(0..2, "req") == 0 {
                        Uniformity::Uniform
                    } else {
                        Uniformity::SubgroupUniform
                    };
                    let res = tr.check_convergent_call(expr, req, EffectSet::CONVERGENT);
                    let expect_ok = oracle_cur.satisfies(req);
                    if expect_ok && res.is_err() {
                        return Err(blaze_sim::Broke::Oracle(std::format!(
                            "uniform convergent call rejected: cur={oracle_cur:?} req={req:?}"
                        )));
                    } else if !expect_ok && res.is_ok() {
                        return Err(blaze_sim::Broke::Oracle(std::format!(
                            "divergent convergent call missed: cur={oracle_cur:?} req={req:?}"
                        )));
                    }
                }
                // Call a callee with random effect bits inside a DEVICE body.
                _ => {
                    let mut callee_eff = EffectSet::PURE;
                    for (name, effect) in EffectSet::INTRINSIC_WORDS {
                        if tape.range(0..2, name) == 1 {
                            callee_eff = callee_eff.union(effect);
                        }
                    }
                    let res = tr.check_device_callee_effects(true, expr, callee_eff);
                    let expect_ok = !callee_eff.contains(EffectSet::BLOCK) && !callee_eff.contains(EffectSet::SUSPEND);
                    if expect_ok && res.is_err() {
                        return Err(blaze_sim::Broke::Oracle(std::format!(
                            "valid device callee rejected: {callee_eff}"
                        )));
                    } else if !expect_ok && res.is_ok() {
                        return Err(blaze_sim::Broke::Oracle(std::format!(
                            "host effect in device body missed: {callee_eff}"
                        )));
                    }
                }
            }
        }
        while let Some((prev, _)) = oracle_stack.pop() {
            tr.leave_scope();
            oracle_cur = prev;
            if tr.current() != oracle_cur {
                return Err(blaze_sim::Broke::Oracle(std::format!(
                    "unwind mismatch: got {:?}, expected {:?}",
                    tr.current(),
                    oracle_cur
                )));
            }
        }
        Ok(())
    }

    #[test]
    fn dst_device_uniformity_and_host_effects() {
        blaze_sim::check(blaze_sim::Config::cases(256), |tape| {
            device_uniformity_dst_property(tape, UniformityPlant::None)
        });
    }

    #[test]
    fn dst_control_catches_skip_convergence_check() {
        blaze_sim::control(
            blaze_sim::Config::cases(256),
            UniformityPlant::None,
            UniformityPlant::SkipConvergenceCheck,
            "divergent convergent call missed",
            device_uniformity_dst_property,
        );
    }

    #[test]
    fn dst_control_catches_blocking_call_in_device() {
        blaze_sim::control(
            blaze_sim::Config::cases(256),
            UniformityPlant::None,
            UniformityPlant::AllowHostAllocInDevice,
            "host effect in device body missed",
            device_uniformity_dst_property,
        );
    }
}

//! Compositional Rely-Guarantee concurrency verifier (Jones 1983) over 2-state Octagons and
//! Rule-74 [`RelyGuaranteeProof`].
//!
//! Verifies concurrent multi-thread / multi-actor programs compositionally:
//! 1. Global `init` implies every thread's precondition `P_i`.
//! 2. Mutual interference compatibility: `forall i != j: guarantee_i <= rely_j`.
//! 3. Assertion stability: `P_i` and `Q_i` are stable under `rely_i` (`A(s) /\ R_i(s, s') => A(s')`).
//! 4. Local Hoare proof `{P_i} body_i {Q_i}` where every atomic step satisfies `guarantee_i` and
//!    intermediate states are stabilized against interference from `rely_i`.

#![blaze::sans_io]

use core::alloc::Allocator;

use blaze_blake3::Hasher;
use blaze_own::planted::{NoPlant, Planted};
use blaze_own::{BrandedAlloc, DropWith, LinearGuard};
use blaze_text::{Put, Show, Writes};

use crate::error::{FormalError, ProofDigest};
use crate::octagon::{Bound, OctAssign, OctConstraint, Octagon, VarId};
use crate::plant::FormalPlant;

const DOMAIN_RG_PROOF: &str = "blaze-formal v1 rely-guarantee-proof";
const MAX_STABILIZE_ITERS: u32 = 32;

/// Binary transition-relation constraint over pre-state `s` (`0..n`) and post-state `s'` (`n..2n`).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum RelationConstraint {
    /// Variable `var` is unmodified (`v' == v`).
    Unchanged(VarId),
    /// Variable `var` increases by at least `min_delta` (`v' >= v + min_delta`).
    MonotonicInc { var: VarId, min_delta: i64 },
    /// Variable `var` decreases by at least `min_delta` (`v' <= v - min_delta`).
    MonotonicDec { var: VarId, min_delta: i64 },
    /// Constraint evaluated on the pre-state `s`.
    Pre(OctConstraint),
    /// Constraint evaluated on the post-state `s'`.
    Post(OctConstraint),
    /// Cross-state difference constraint `v'_{post_var} - v_{pre_var} <= bound`.
    PostMinusPre { post_var: VarId, pre_var: VarId, bound: i64 },
}

/// One guarded atomic step in a thread's body.
///
/// Variables not mentioned as destination in `updates` remain unchanged (`v' == v`).
#[derive(Clone, Copy, Debug)]
pub struct RgStep<'a> {
    pub guard: &'a [OctConstraint],
    pub updates: &'a [OctAssign],
}

/// Compositional Rely-Guarantee specification for one concurrent thread or actor.
#[derive(Clone, Copy, Debug)]
pub struct ThreadSpec<'a> {
    /// Precondition `P_i` assumed at thread entry.
    pub pre: &'a [OctConstraint],
    /// Postcondition `Q_i` guaranteed at thread exit.
    pub post: &'a [OctConstraint],
    /// Rely relation `R_i(s, s')` describing all steps other threads may perform.
    pub rely: &'a [RelationConstraint],
    /// Guarantee relation `G_i(s, s')` constraining every atomic step this thread performs.
    pub guarantee: &'a [RelationConstraint],
    /// Sequence of guarded atomic steps forming the thread body.
    pub steps: &'a [RgStep<'a>],
}

/// Full concurrent program to verify compositionally.
#[derive(Clone, Copy, Debug)]
pub struct ConcurrentProgram<'a> {
    pub var_count: u16,
    pub init: &'a [OctConstraint],
    pub threads: &'a [ThreadSpec<'a>],
}

/// Rule-74 proof token witnessing compositional Rely-Guarantee soundness across all threads.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct RelyGuaranteeProof {
    thread_count: u16,
    steps_verified: u32,
    digest: ProofDigest,
}

impl RelyGuaranteeProof {
    /// Number of concurrent threads verified compositionally.
    #[inline]
    pub const fn thread_count(self) -> u16 {
        self.thread_count
    }

    /// Total number of atomic thread steps proved to obey their thread's guarantee.
    #[inline]
    pub const fn steps_verified(self) -> u32 {
        self.steps_verified
    }

    /// BLAKE3 seal of the verified Rely-Guarantee specification.
    #[inline]
    pub const fn digest(self) -> ProofDigest {
        self.digest
    }
}

/// Why compositional Rely-Guarantee verification failed.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum RgError {
    /// Underlying Octagon domain error.
    Domain(FormalError),
    /// Global `init` does not imply thread `thread`'s precondition `P_i`.
    InitViolatesPrecondition { thread: u16 },
    /// Thread `thread`'s precondition `P_i` is not stable under `rely_i`.
    PreconditionUnstable { thread: u16 },
    /// Thread `thread`'s postcondition `Q_i` is not stable under `rely_i`.
    PostconditionUnstable { thread: u16 },
    /// Atomic step `step` of `thread` violates its declared `guarantee_i`.
    StepViolatesGuarantee { thread: u16, step: u16 },
    /// Thread `thread`'s body does not establish its postcondition `Q_i`.
    PostconditionNotEntailed { thread: u16 },
    /// Mutual compatibility failed: `guarantee_{from_thread}` is NOT a subset of `rely_{to_thread}`.
    GuaranteeNotInRely { from_thread: u16, to_thread: u16 },
}

impl Show for RgError {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        match *self {
            RgError::Domain(e) => {
                out.str("RG domain error: ").show(&e);
            }
            RgError::InitViolatesPrecondition { thread } => {
                out.str("global init violates precondition of thread ").int(thread);
            }
            RgError::PreconditionUnstable { thread } => {
                out.str("precondition of thread ").int(thread).str(" is unstable under rely");
            }
            RgError::PostconditionUnstable { thread } => {
                out.str("postcondition of thread ").int(thread).str(" is unstable under rely");
            }
            RgError::StepViolatesGuarantee { thread, step } => {
                out.str("thread ")
                    .int(thread)
                    .str(" step ")
                    .int(step)
                    .str(" violates declared guarantee");
            }
            RgError::PostconditionNotEntailed { thread } => {
                out.str("thread ").int(thread).str(" body does not entail postcondition");
            }
            RgError::GuaranteeNotInRely { from_thread, to_thread } => {
                out.str("guarantee of thread ")
                    .int(from_thread)
                    .str(" is not contained in rely of thread ")
                    .int(to_thread);
            }
        }
    }
}

/// Verifies `program` compositionally using Jones's Rely-Guarantee rules and emits a Rule-74
/// [`RelyGuaranteeProof`].
#[inline]
pub fn verify_rely_guarantee<'id, A: Allocator>(
    program: &ConcurrentProgram<'_>,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<RelyGuaranteeProof, RgError> {
    verify_rely_guarantee_planted(program, alloc, NoPlant)
}

/// Rely-Guarantee verifier with planted-bug seam for `blaze-sim` controls.
pub fn verify_rely_guarantee_planted<'id, A: Allocator>(
    program: &ConcurrentProgram<'_>,
    alloc: &BrandedAlloc<'id, A>,
    plant: impl Planted<FormalPlant>,
) -> Result<RelyGuaranteeProof, RgError> {
    let n = program.var_count;
    let two_n = n.checked_mul(2).ok_or(RgError::Domain(FormalError::SizeOverflow))?;
    let thread_count =
        u16::try_from(program.threads.len()).map_err(|_| RgError::Domain(FormalError::SizeOverflow))?;

    let init_oct = LinearGuard::new(
        build_state_oct(n, program.init, alloc).map_err(RgError::Domain)?,
        move |o: Octagon<'id>| o.drop_with(alloc),
    );

    // 1. Check mutual compatibility: forall i != j: guarantee_i <= rely_j.
    if !plant.has(FormalPlant::SkipRelyGuaranteeInclusion) {
        let mut i = 0usize;
        while i < program.threads.len() {
            let Some(ti) = program.threads.get(i) else {
                break;
            };
            let gi = LinearGuard::new(
                build_relation_oct(n, two_n, ti.guarantee, alloc).map_err(RgError::Domain)?,
                move |o: Octagon<'id>| o.drop_with(alloc),
            );
            let mut j = 0usize;
            while j < program.threads.len() {
                if i != j
                    && let Some(tj) = program.threads.get(j)
                {
                    let rj = LinearGuard::new(
                        build_relation_oct(n, two_n, tj.rely, alloc).map_err(RgError::Domain)?,
                        move |o: Octagon<'id>| o.drop_with(alloc),
                    );
                    if !gi.leq(&rj).map_err(RgError::Domain)? {
                        let from_thread = u16::try_from(i).unwrap_or(u16::MAX);
                        let to_thread = u16::try_from(j).unwrap_or(u16::MAX);
                        return Err(RgError::GuaranteeNotInRely { from_thread, to_thread });
                    }
                }
                j += 1;
            }
            i += 1;
        }
    }

    // 2. Verify each thread locally under its own rely/guarantee pair.
    let mut total_steps = 0u32;
    let mut t_idx = 0usize;
    while t_idx < program.threads.len() {
        let Some(thread) = program.threads.get(t_idx) else {
            break;
        };
        let tid = u16::try_from(t_idx).unwrap_or(u16::MAX);

        let pre_oct = LinearGuard::new(
            build_state_oct(n, thread.pre, alloc).map_err(RgError::Domain)?,
            move |o: Octagon<'id>| o.drop_with(alloc),
        );
        let post_oct = LinearGuard::new(
            build_state_oct(n, thread.post, alloc).map_err(RgError::Domain)?,
            move |o: Octagon<'id>| o.drop_with(alloc),
        );
        let rely_oct = LinearGuard::new(
            build_relation_oct(n, two_n, thread.rely, alloc).map_err(RgError::Domain)?,
            move |o: Octagon<'id>| o.drop_with(alloc),
        );
        let guar_oct = LinearGuard::new(
            build_relation_oct(n, two_n, thread.guarantee, alloc).map_err(RgError::Domain)?,
            move |o: Octagon<'id>| o.drop_with(alloc),
        );

        // 2a. Global init entails P_i.
        if !init_oct.leq(&pre_oct).map_err(RgError::Domain)? {
            return Err(RgError::InitViolatesPrecondition { thread: tid });
        }

        // 2b. Stability of P_i and Q_i under R_i.
        if !is_stable(&pre_oct, &rely_oct, n, two_n, alloc).map_err(RgError::Domain)? {
            return Err(RgError::PreconditionUnstable { thread: tid });
        }
        if !is_stable(&post_oct, &rely_oct, n, two_n, alloc).map_err(RgError::Domain)? {
            return Err(RgError::PostconditionUnstable { thread: tid });
        }

        // 2c. Symbolic execution of each atomic step, proving guarantee + stabilizing under rely.
        let mut cur = LinearGuard::new(
            pre_oct.clone_in(alloc).map_err(RgError::Domain)?,
            move |o: Octagon<'id>| o.drop_with(alloc),
        );
        let mut s_idx = 0usize;
        while s_idx < thread.steps.len() {
            let Some(step) = thread.steps.get(s_idx) else {
                break;
            };
            let step_id = u16::try_from(s_idx).unwrap_or(u16::MAX);
            let step_rel = LinearGuard::new(
                build_step_relation(&cur, step, n, two_n, alloc).map_err(RgError::Domain)?,
                move |o: Octagon<'id>| o.drop_with(alloc),
            );

            if !step_rel.is_bottom() && !step_rel.leq(&guar_oct).map_err(RgError::Domain)? {
                return Err(RgError::StepViolatesGuarantee { thread: tid, step: step_id });
            }

            let raw_next = LinearGuard::new(
                project_post(&step_rel, n, alloc).map_err(RgError::Domain)?,
                move |o: Octagon<'id>| o.drop_with(alloc),
            );
            let stable_next =
                stabilize_under_rely(&raw_next, &rely_oct, n, two_n, alloc).map_err(RgError::Domain)?;
            let old = blaze_own::replace_linear(&mut *cur, stable_next);
            old.drop_with(alloc);

            total_steps = total_steps.saturating_add(1);
            s_idx += 1;
        }

        // 2d. Final stabilized state must entail postcondition Q_i.
        if !cur.leq(&post_oct).map_err(RgError::Domain)? {
            return Err(RgError::PostconditionNotEntailed { thread: tid });
        }

        t_idx += 1;
    }

    let digest = seal_rg_proof(program, total_steps);
    Ok(RelyGuaranteeProof { thread_count, steps_verified: total_steps, digest })
}

fn build_state_oct<'id, A: Allocator>(
    n: u16,
    constraints: &[OctConstraint],
    alloc: &BrandedAlloc<'id, A>,
) -> Result<Octagon<'id>, FormalError> {
    let mut oct = LinearGuard::new(Octagon::top(n, alloc)?, move |o: Octagon<'id>| {
        o.drop_with(alloc);
    });
    for &c in constraints {
        oct.add_constraint(c)?;
    }
    oct.close();
    Ok(LinearGuard::dismiss(oct))
}

fn shift_constraint(c: OctConstraint, offset: u16) -> Result<OctConstraint, FormalError> {
    let sh = |v: VarId| -> Result<VarId, FormalError> {
        v.0.checked_add(offset).map(VarId).ok_or(FormalError::SizeOverflow)
    };
    Ok(match c {
        OctConstraint::Upper { var, bound } => OctConstraint::Upper { var: sh(var)?, bound },
        OctConstraint::Lower { var, bound } => OctConstraint::Lower { var: sh(var)?, bound },
        OctConstraint::Diff { lhs, rhs, bound } => {
            OctConstraint::Diff { lhs: sh(lhs)?, rhs: sh(rhs)?, bound }
        }
        OctConstraint::SumUpper { lhs, rhs, bound } => {
            OctConstraint::SumUpper { lhs: sh(lhs)?, rhs: sh(rhs)?, bound }
        }
        OctConstraint::SumLower { lhs, rhs, bound } => {
            OctConstraint::SumLower { lhs: sh(lhs)?, rhs: sh(rhs)?, bound }
        }
        OctConstraint::EqConst { var, value } => OctConstraint::EqConst { var: sh(var)?, value },
        OctConstraint::EqOffset { lhs, rhs, offset: off } => {
            OctConstraint::EqOffset { lhs: sh(lhs)?, rhs: sh(rhs)?, offset: off }
        }
    })
}

fn shift_assign(a: OctAssign, offset: u16) -> Result<OctAssign, FormalError> {
    let sh = |v: VarId| -> Result<VarId, FormalError> {
        v.0.checked_add(offset).map(VarId).ok_or(FormalError::SizeOverflow)
    };
    Ok(match a {
        OctAssign::Const { dst, value } => OctAssign::Const { dst: sh(dst)?, value },
        OctAssign::AddConst { dst, src, delta } => {
            OctAssign::AddConst { dst: sh(dst)?, src: sh(src)?, delta }
        }
        OctAssign::NegAddConst { dst, src, delta } => {
            OctAssign::NegAddConst { dst: sh(dst)?, src: sh(src)?, delta }
        }
        OctAssign::Unknown { dst } => OctAssign::Unknown { dst: sh(dst)? },
    })
}

fn build_relation_oct<'id, A: Allocator>(
    n: u16,
    two_n: u16,
    rel: &[RelationConstraint],
    alloc: &BrandedAlloc<'id, A>,
) -> Result<Octagon<'id>, FormalError> {
    let mut oct = LinearGuard::new(Octagon::top(two_n, alloc)?, move |o: Octagon<'id>| {
        o.drop_with(alloc);
    });
    for &rc in rel {
        match rc {
            RelationConstraint::Unchanged(v) => {
                if v.0 >= n {
                    return Err(FormalError::VarOutOfRange { var: v.0, count: n });
                }
                let vp = VarId(v.0 + n);
                oct.add_constraint(OctConstraint::EqOffset { lhs: vp, rhs: v, offset: 0 })?;
            }
            RelationConstraint::MonotonicInc { var, min_delta } => {
                if var.0 >= n {
                    return Err(FormalError::VarOutOfRange { var: var.0, count: n });
                }
                let vp = VarId(var.0 + n);
                if let Some(neg_d) = min_delta.checked_neg() {
                    oct.add_constraint(OctConstraint::Diff { lhs: var, rhs: vp, bound: neg_d })?;
                }
            }
            RelationConstraint::MonotonicDec { var, min_delta } => {
                if var.0 >= n {
                    return Err(FormalError::VarOutOfRange { var: var.0, count: n });
                }
                let vp = VarId(var.0 + n);
                if let Some(neg_d) = min_delta.checked_neg() {
                    oct.add_constraint(OctConstraint::Diff { lhs: vp, rhs: var, bound: neg_d })?;
                }
            }
            RelationConstraint::Pre(c) => {
                check_constraint_range(c, n)?;
                oct.add_constraint(c)?;
            }
            RelationConstraint::Post(c) => {
                check_constraint_range(c, n)?;
                oct.add_constraint(shift_constraint(c, n)?)?;
            }
            RelationConstraint::PostMinusPre { post_var, pre_var, bound } => {
                if post_var.0 >= n {
                    return Err(FormalError::VarOutOfRange { var: post_var.0, count: n });
                }
                if pre_var.0 >= n {
                    return Err(FormalError::VarOutOfRange { var: pre_var.0, count: n });
                }
                oct.add_constraint(OctConstraint::Diff {
                    lhs: VarId(post_var.0 + n),
                    rhs: pre_var,
                    bound,
                })?;
            }
        }
    }
    oct.close();
    Ok(LinearGuard::dismiss(oct))
}

fn check_constraint_range(c: OctConstraint, n: u16) -> Result<(), FormalError> {
    let check = |v: VarId| -> Result<(), FormalError> {
        if v.0 < n {
            Ok(())
        } else {
            Err(FormalError::VarOutOfRange { var: v.0, count: n })
        }
    };
    match c {
        OctConstraint::Upper { var, .. }
        | OctConstraint::Lower { var, .. }
        | OctConstraint::EqConst { var, .. } => check(var),
        OctConstraint::Diff { lhs, rhs, .. }
        | OctConstraint::SumUpper { lhs, rhs, .. }
        | OctConstraint::SumLower { lhs, rhs, .. }
        | OctConstraint::EqOffset { lhs, rhs, .. } => {
            check(lhs)?;
            check(rhs)
        }
    }
}

/// Embeds an `n`-var state octagon into either pre-state (`offset = 0`) or post-state (`offset = n`)
/// of a `2n`-var relation octagon.
fn embed_state<'id, A: Allocator>(
    state: &Octagon<'_>,
    n: u16,
    two_n: u16,
    offset: u16,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<Octagon<'id>, FormalError> {
    if state.is_bottom() {
        return Octagon::bottom(two_n, alloc);
    }
    let mut out = LinearGuard::new(Octagon::top(two_n, alloc)?, move |o: Octagon<'id>| {
        o.drop_with(alloc);
    });
    let mut i = 0u16;
    while i < n {
        let vi = VarId(i);
        let vi_s = VarId(i + offset);
        let (lo, hi) = state.interval(vi)?;
        if let Some(u) = hi {
            out.add_constraint(OctConstraint::Upper { var: vi_s, bound: u })?;
        }
        if let Some(l) = lo {
            out.add_constraint(OctConstraint::Lower { var: vi_s, bound: l })?;
        }
        let mut j = i + 1;
        while j < n {
            let vj = VarId(j);
            let vj_s = VarId(j + offset);
            if let Bound::Finite(d) = state.entry(vj.pos_idx(), vi.pos_idx()) {
                out.add_constraint(OctConstraint::Diff { lhs: vi_s, rhs: vj_s, bound: d })?;
            }
            if let Bound::Finite(d) = state.entry(vi.pos_idx(), vj.pos_idx()) {
                out.add_constraint(OctConstraint::Diff { lhs: vj_s, rhs: vi_s, bound: d })?;
            }
            if let Bound::Finite(d) = state.entry(vj.neg_idx(), vi.pos_idx()) {
                out.add_constraint(OctConstraint::SumUpper { lhs: vi_s, rhs: vj_s, bound: d })?;
            }
            if let Bound::Finite(d) = state.entry(vj.pos_idx(), vi.neg_idx()) {
                out.add_constraint(OctConstraint::SumLower { lhs: vi_s, rhs: vj_s, bound: d })?;
            }
            j += 1;
        }
        i += 1;
    }
    out.close();
    Ok(LinearGuard::dismiss(out))
}

/// Projects the primed post-state variables `n..2n` of a closed `2n`-var octagon back to `0..n`.
fn project_post<'id, A: Allocator>(
    rel: &Octagon<'_>,
    n: u16,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<Octagon<'id>, FormalError> {
    if rel.is_bottom() {
        return Octagon::bottom(n, alloc);
    }
    let mut out = LinearGuard::new(Octagon::top(n, alloc)?, move |o: Octagon<'id>| {
        o.drop_with(alloc);
    });
    let mut i = 0u16;
    while i < n {
        let vi = VarId(i);
        let vi_p = VarId(i + n);
        let (lo, hi) = rel.interval(vi_p)?;
        if let Some(u) = hi {
            out.add_constraint(OctConstraint::Upper { var: vi, bound: u })?;
        }
        if let Some(l) = lo {
            out.add_constraint(OctConstraint::Lower { var: vi, bound: l })?;
        }
        let mut j = i + 1;
        while j < n {
            let vj = VarId(j);
            let vj_p = VarId(j + n);
            if let Bound::Finite(d) = rel.entry(vj_p.pos_idx(), vi_p.pos_idx()) {
                out.add_constraint(OctConstraint::Diff { lhs: vi, rhs: vj, bound: d })?;
            }
            if let Bound::Finite(d) = rel.entry(vi_p.pos_idx(), vj_p.pos_idx()) {
                out.add_constraint(OctConstraint::Diff { lhs: vj, rhs: vi, bound: d })?;
            }
            if let Bound::Finite(d) = rel.entry(vj_p.neg_idx(), vi_p.pos_idx()) {
                out.add_constraint(OctConstraint::SumUpper { lhs: vi, rhs: vj, bound: d })?;
            }
            if let Bound::Finite(d) = rel.entry(vj_p.pos_idx(), vi_p.neg_idx()) {
                out.add_constraint(OctConstraint::SumLower { lhs: vi, rhs: vj, bound: d })?;
            }
            j += 1;
        }
        i += 1;
    }
    out.close();
    Ok(LinearGuard::dismiss(out))
}

/// Checks `Stable(assertion, rely)`: `assertion(s) /\ rely(s, s') => assertion(s')`.
fn is_stable<'id, A: Allocator>(
    assertion: &Octagon<'id>,
    rely: &Octagon<'id>,
    n: u16,
    two_n: u16,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<bool, FormalError> {
    if assertion.is_bottom() {
        return Ok(true);
    }
    let pre = LinearGuard::new(embed_state(assertion, n, two_n, 0, alloc)?, move |o: Octagon<'id>| {
        o.drop_with(alloc);
    });
    let comb = LinearGuard::new(pre.meet(rely, alloc)?, move |o: Octagon<'id>| {
        o.drop_with(alloc);
    });
    if comb.is_bottom() {
        return Ok(true);
    }
    let post = LinearGuard::new(
        embed_state(assertion, n, two_n, n, alloc)?,
        move |o: Octagon<'id>| o.drop_with(alloc),
    );
    comb.leq(&post)
}

/// Builds the exact 2-state relation `cur(s) /\ guard(s) /\ [[updates]](s, s')`.
fn build_step_relation<'id, A: Allocator>(
    cur: &Octagon<'id>,
    step: &RgStep<'_>,
    n: u16,
    two_n: u16,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<Octagon<'id>, FormalError> {
    let mut guarded = LinearGuard::new(cur.clone_in(alloc)?, move |o: Octagon<'id>| {
        o.drop_with(alloc);
    });
    for &g in step.guard {
        guarded.add_constraint(g)?;
    }
    guarded.close();
    if guarded.is_bottom() {
        return Octagon::bottom(two_n, alloc);
    }

    let mut rel = LinearGuard::new(
        embed_state(&guarded, n, two_n, 0, alloc)?,
        move |o: Octagon<'id>| o.drop_with(alloc),
    );
    let mut i = 0u16;
    while i < n {
        rel.add_constraint(OctConstraint::EqOffset {
            lhs: VarId(i + n),
            rhs: VarId(i),
            offset: 0,
        })?;
        i += 1;
    }
    rel.close();

    for &upd in step.updates {
        rel.assign(shift_assign(upd, n)?)?;
    }
    rel.close();
    Ok(LinearGuard::dismiss(rel))
}

/// Computes the least stable over-approximation of `state` under `rely` using widening so
/// subsequent steps are proved under arbitrary environment interleavings.
fn stabilize_under_rely<'id, A: Allocator>(
    state: &Octagon<'id>,
    rely: &Octagon<'id>,
    n: u16,
    two_n: u16,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<Octagon<'id>, FormalError> {
    let mut cur = LinearGuard::new(state.clone_in(alloc)?, move |o: Octagon<'id>| {
        o.drop_with(alloc);
    });
    let mut iter = 0u32;
    while iter < MAX_STABILIZE_ITERS {
        let pre = LinearGuard::new(embed_state(&cur, n, two_n, 0, alloc)?, move |o: Octagon<'id>| {
            o.drop_with(alloc);
        });
        let stepped = LinearGuard::new(pre.meet(rely, alloc)?, move |o: Octagon<'id>| {
            o.drop_with(alloc);
        });
        let post = LinearGuard::new(project_post(&stepped, n, alloc)?, move |o: Octagon<'id>| {
            o.drop_with(alloc);
        });
        if post.leq(&cur)? {
            return Ok(LinearGuard::dismiss(cur));
        }
        let joined = LinearGuard::new(cur.join(&post, alloc)?, move |o: Octagon<'id>| {
            o.drop_with(alloc);
        });
        let mut next = if iter >= 2 {
            cur.widen(&joined, alloc)?
        } else {
            joined.clone_in(alloc)?
        };
        next.close();
        let old = blaze_own::replace_linear(&mut *cur, next);
        old.drop_with(alloc);
        iter += 1;
    }
    // Sound fallback at bound: top is always stable under any rely.
    let top = Octagon::top(n, alloc)?;
    Ok(top)
}

fn seal_rg_proof(program: &ConcurrentProgram<'_>, steps_verified: u32) -> ProofDigest {
    let mut h = Hasher::new_derive_key(DOMAIN_RG_PROOF);
    h.update(&program.var_count.to_le_bytes());
    h.update(&(u32::try_from(program.threads.len()).unwrap_or(u32::MAX)).to_le_bytes());
    h.update(&steps_verified.to_le_bytes());
    for t in program.threads {
        h.update(&(u32::try_from(t.pre.len()).unwrap_or(u32::MAX)).to_le_bytes());
        h.update(&(u32::try_from(t.post.len()).unwrap_or(u32::MAX)).to_le_bytes());
        h.update(&(u32::try_from(t.rely.len()).unwrap_or(u32::MAX)).to_le_bytes());
        h.update(&(u32::try_from(t.guarantee.len()).unwrap_or(u32::MAX)).to_le_bytes());
        h.update(&(u32::try_from(t.steps.len()).unwrap_or(u32::MAX)).to_le_bytes());
    }
    ProofDigest(h.finalize())
}

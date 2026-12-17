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

use crate::cegar::{hash_assign, hash_constraint};
use crate::error::{FormalError, ProofDigest};
use crate::octagon::{OctAssign, OctConstraint, Octagon, VarId};
use crate::plant::FormalPlant;

const DOMAIN_RG_PROOF: &str = "blaze-formal v2 rely-guarantee-proof";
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
/// Updates execute in order, with no interference between them.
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
    /// At least one thread must be present.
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

    if thread_count == 0 {
        return Err(RgError::Domain(FormalError::DimensionMismatch { lhs: 0, rhs: 1 }));
    }
    let init_oct = LinearGuard::new(
        build_state_oct(n, program.init, alloc).map_err(RgError::Domain)?,
        move |o: Octagon<'id>| o.drop_with(alloc),
    );

    // 1. Check mutual compatibility: forall i != j: guarantee_i <= rely_j.
    // Only test builds can mint a deliberately invalid negative control.
    if !cfg!(test) || !plant.has(FormalPlant::SkipRelyGuaranteeInclusion) {
        for (i, ti) in program.threads.iter().enumerate() {
            let gi = LinearGuard::new(
                build_relation_oct(n, two_n, ti.guarantee, alloc).map_err(RgError::Domain)?,
                move |o: Octagon<'id>| o.drop_with(alloc),
            );
            // A closed guarantee entails a conjunction exactly when it entails
            // every conjunct. Avoid re-closing each rely for every other thread.
            for (j, tj) in program.threads.iter().enumerate() {
                if i != j {
                    for &rc in tj.rely {
                        let atom = relation_atom(n, rc).map_err(RgError::Domain)?;
                        let holds = match atom {
                            RelationAtom::State(c) => gi.entails(c).map_err(RgError::Domain)?,
                            RelationAtom::Difference { lhs, rhs, bound } => {
                                gi.is_bottom() || gi.raw(rhs.pos_idx(), lhs.pos_idx()) <= bound
                            }
                        };
                        if !holds {
                            return Err(RgError::GuaranteeNotInRely {
                                from_thread: diagnostic_id(i)?,
                                to_thread: diagnostic_id(j)?,
                            });
                        }
                    }
                }
            }
        }
    }

    // 2. Verify each thread locally under its own rely/guarantee pair.
    let mut total_steps = 0u32;
    for (t_idx, thread) in program.threads.iter().enumerate() {
        let tid = diagnostic_id(t_idx)?;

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
        if init_oct.is_bottom() || !init_oct.leq_integer(&pre_oct).map_err(RgError::Domain)? {
            return Err(RgError::InitViolatesPrecondition { thread: tid });
        }

        // 2b. Stability of P_i and Q_i under R_i.
        if !is_stable(&pre_oct, &rely_oct, n, alloc).map_err(RgError::Domain)? {
            return Err(RgError::PreconditionUnstable { thread: tid });
        }
        if !is_stable(&post_oct, &rely_oct, n, alloc).map_err(RgError::Domain)? {
            return Err(RgError::PostconditionUnstable { thread: tid });
        }

        // 2c. Symbolic execution of each atomic step, proving guarantee + stabilizing under rely.
        let mut cur = LinearGuard::new(
            pre_oct.clone_in(alloc).map_err(RgError::Domain)?,
            move |o: Octagon<'id>| o.drop_with(alloc),
        );
        for (s_idx, step) in thread.steps.iter().enumerate() {
            let step_id = diagnostic_id(s_idx)?;
            let step_rel = LinearGuard::new(
                build_step_relation(&cur, step, n, two_n, alloc).map_err(RgError::Domain)?,
                move |o: Octagon<'id>| o.drop_with(alloc),
            );

            // A disabled step cannot witness a guarantee or count as verified.
            if step_rel.is_bottom() || !step_rel.leq_integer(&guar_oct).map_err(RgError::Domain)? {
                return Err(RgError::StepViolatesGuarantee { thread: tid, step: step_id });
            }

            let raw_next = LinearGuard::new(
                project_post(&step_rel, n, alloc).map_err(RgError::Domain)?,
                move |o: Octagon<'id>| o.drop_with(alloc),
            );
            let stable_next =
                stabilize_under_rely(&raw_next, &rely_oct, n, alloc).map_err(RgError::Domain)?;
            let old = blaze_own::replace_linear(&mut *cur, stable_next);
            old.drop_with(alloc);

            total_steps = total_steps.checked_add(1).ok_or(RgError::Domain(FormalError::SizeOverflow))?;
        }

        // 2d. Final stabilized state must entail postcondition Q_i.
        if !cur.leq_integer(&post_oct).map_err(RgError::Domain)? {
            return Err(RgError::PostconditionNotEntailed { thread: tid });
        }
    }

    let digest = seal_rg_proof(program, total_steps).map_err(RgError::Domain)?;
    Ok(RelyGuaranteeProof { thread_count, steps_verified: total_steps, digest })
}

fn diagnostic_id(index: usize) -> Result<u16, RgError> {
    u16::try_from(index).map_err(|_| RgError::Domain(FormalError::SizeOverflow))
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
        if v.0 >= offset {
            return Err(FormalError::VarOutOfRange { var: v.0, count: offset });
        }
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
        match relation_atom(n, rc)? {
            RelationAtom::State(c) => oct.add_constraint(c)?,
            RelationAtom::Difference { lhs, rhs, bound } => oct.add_diff(lhs, rhs, bound)?,
        }
    }
    oct.close();
    Ok(LinearGuard::dismiss(oct))
}

/// Normalize once for both relation construction and implication. Negating
/// the smallest allowed delta requires one extra signed bit.
enum RelationAtom {
    State(OctConstraint),
    Difference { lhs: VarId, rhs: VarId, bound: i128 },
}

fn relation_atom(n: u16, rc: RelationConstraint) -> Result<RelationAtom, FormalError> {
    let post = |v: VarId| -> Result<VarId, FormalError> {
        if v.0 >= n {
            return Err(FormalError::VarOutOfRange { var: v.0, count: n });
        }
        Ok(VarId(v.0 + n))
    };
    Ok(match rc {
        RelationConstraint::Unchanged(v) => {
            RelationAtom::State(OctConstraint::EqOffset { lhs: post(v)?, rhs: v, offset: 0 })
        }
        RelationConstraint::MonotonicInc { var, min_delta } => RelationAtom::Difference {
            lhs: var,
            rhs: post(var)?,
            bound: -i128::from(min_delta),
        },
        RelationConstraint::MonotonicDec { var, min_delta } => RelationAtom::Difference {
            lhs: post(var)?,
            rhs: var,
            bound: -i128::from(min_delta),
        },
        RelationConstraint::Pre(c) => {
            check_constraint_range(c, n)?;
            RelationAtom::State(c)
        }
        RelationConstraint::Post(c) => {
            check_constraint_range(c, n)?;
            RelationAtom::State(shift_constraint(c, n)?)
        }
        RelationConstraint::PostMinusPre { post_var, pre_var, bound } => {
            if pre_var.0 >= n {
                return Err(FormalError::VarOutOfRange { var: pre_var.0, count: n });
            }
            RelationAtom::Difference {
                lhs: post(post_var)?,
                rhs: pre_var,
                bound: i128::from(bound),
            }
        }
    })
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

/// Projects the primed post-state variables `n..2n` of a closed `2n`-var octagon back to `0..n`.
fn project_post<'id, A: Allocator>(
    rel: &Octagon<'_>,
    n: u16,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<Octagon<'id>, FormalError> {
    let mut out = LinearGuard::new(Octagon::top(n, alloc)?, move |o: Octagon<'id>| {
        o.drop_with(alloc);
    });
    out.intersect_block(0, rel, n, n)?;
    out.close();
    Ok(LinearGuard::dismiss(out))
}

/// Restrict the pre-state of the rely relation and take its post-image.
fn interference_post<'id, A: Allocator>(
    state: &Octagon<'id>,
    rely: &Octagon<'id>,
    n: u16,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<Octagon<'id>, FormalError> {
    let mut rel = LinearGuard::new(rely.clone_in(alloc)?, move |o: Octagon<'id>| {
        o.drop_with(alloc);
    });
    rel.intersect_block(0, state, 0, n)?;
    rel.close();
    project_post(&rel, n, alloc)
}

/// Checks `Stable(assertion, rely)`: `assertion(s) /\ rely(s, s') => assertion(s')`.
fn is_stable<'id, A: Allocator>(
    assertion: &Octagon<'id>,
    rely: &Octagon<'id>,
    n: u16,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<bool, FormalError> {
    let post = LinearGuard::new(
        interference_post(assertion, rely, n, alloc)?,
        move |o: Octagon<'id>| o.drop_with(alloc),
    );
    post.leq_integer(assertion)
}

/// Builds the exact 2-state relation `cur(s) /\ guard(s) /\ [[updates]](s, s')`.
fn build_step_relation<'id, A: Allocator>(
    cur: &Octagon<'id>,
    step: &RgStep<'_>,
    n: u16,
    two_n: u16,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<Octagon<'id>, FormalError> {
    let mut rel = LinearGuard::new(Octagon::top(two_n, alloc)?, move |o: Octagon<'id>| {
        o.drop_with(alloc);
    });
    rel.intersect_block(0, cur, 0, n)?;
    for &g in step.guard {
        check_constraint_range(g, n)?;
        rel.add_constraint(g)?;
    }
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

/// Computes a stable over-approximation of `state` under `rely` using widening so
/// subsequent steps are proved under arbitrary environment interleavings.
fn stabilize_under_rely<'id, A: Allocator>(
    state: &Octagon<'id>,
    rely: &Octagon<'id>,
    n: u16,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<Octagon<'id>, FormalError> {
    let mut cur = LinearGuard::new(state.clone_in(alloc)?, move |o: Octagon<'id>| {
        o.drop_with(alloc);
    });
    let mut iter = 0u32;
    while iter < MAX_STABILIZE_ITERS {
        let post = LinearGuard::new(
            interference_post(&cur, rely, n, alloc)?,
            move |o: Octagon<'id>| o.drop_with(alloc),
        );
        if post.leq_integer(&cur)? {
            cur.close();
            return Ok(LinearGuard::dismiss(cur));
        }
        // Widening already contains both arguments. Keep its left operand
        // raw so closure cannot restore a previously discarded bound.
        let next = if iter >= 2 {
            cur.widen(&post, alloc)?
        } else {
            cur.join(&post, alloc)?
        };
        let old = blaze_own::replace_linear(&mut *cur, next);
        old.drop_with(alloc);
        iter += 1;
    }
    Err(FormalError::LimitExceeded { limit: MAX_STABILIZE_ITERS })
}

fn seal_rg_proof(
    program: &ConcurrentProgram<'_>,
    steps_verified: u32,
) -> Result<ProofDigest, FormalError> {
    fn length(h: &mut Hasher, count: usize) -> Result<(), FormalError> {
        let len = u64::try_from(count).map_err(|_| FormalError::SizeOverflow)?;
        h.update(&len.to_le_bytes());
        Ok(())
    }

    fn state(h: &mut Hasher, constraints: &[OctConstraint]) -> Result<(), FormalError> {
        length(h, constraints.len())?;
        for &c in constraints {
            hash_constraint(h, c);
        }
        Ok(())
    }

    let mut h = Hasher::new_derive_key(DOMAIN_RG_PROOF);
    h.update(&program.var_count.to_le_bytes());
    h.update(&steps_verified.to_le_bytes());
    state(&mut h, program.init)?;
    length(&mut h, program.threads.len())?;
    for t in program.threads {
        state(&mut h, t.pre)?;
        state(&mut h, t.post)?;
        for relation in [t.rely, t.guarantee] {
            length(&mut h, relation.len())?;
            for &rc in relation {
                match rc {
                    RelationConstraint::Unchanged(var) => {
                        h.update(&[0]);
                        h.update(&var.0.to_le_bytes());
                    }
                    RelationConstraint::MonotonicInc { var, min_delta } => {
                        h.update(&[1]);
                        h.update(&var.0.to_le_bytes());
                        h.update(&min_delta.to_le_bytes());
                    }
                    RelationConstraint::MonotonicDec { var, min_delta } => {
                        h.update(&[2]);
                        h.update(&var.0.to_le_bytes());
                        h.update(&min_delta.to_le_bytes());
                    }
                    RelationConstraint::Pre(c) => {
                        h.update(&[3]);
                        hash_constraint(&mut h, c);
                    }
                    RelationConstraint::Post(c) => {
                        h.update(&[4]);
                        hash_constraint(&mut h, c);
                    }
                    RelationConstraint::PostMinusPre { post_var, pre_var, bound } => {
                        h.update(&[5]);
                        h.update(&post_var.0.to_le_bytes());
                        h.update(&pre_var.0.to_le_bytes());
                        h.update(&bound.to_le_bytes());
                    }
                }
            }
        }
        length(&mut h, t.steps.len())?;
        for step in t.steps {
            state(&mut h, step.guard)?;
            length(&mut h, step.updates.len())?;
            for &a in step.updates {
                hash_assign(&mut h, a);
            }
        }
    }
    Ok(ProofDigest(h.finalize()))
}

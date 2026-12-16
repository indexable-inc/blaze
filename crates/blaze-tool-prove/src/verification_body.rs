//! Borrowed, typed input from the compiler before ghost erasure. Names are
//! resolved symbols, and a body digest identifies the compiler's typed item.
//! No lexer, parser, source locations or executable lowering are required.

use blaze_own::cap::CompactVec;
use blaze_own::{Alloc, BrandedAlloc, LinearGuard, TextHead};
use blaze_verify::{
    BodyDigest, CmpOp, ProofDb, ProofDbError, ProofHint, ProofKey, ProofKernel, ProveBudget,
    SpecDigest, SpecEnv, UnfoldFuel, VcKind, Verdict, VerifyError, VerifyIr, VerifyLimits,
    verify_contract_with_specs, verify_spec_def_termination,
};
pub use blaze_verify::ir::FnMode;
use crate::guarded::guard;

pub mod ackermann;
pub use ackermann::{BvWidth, lower_verify_pred_to_bv_ackermann, prove_verify_pred_bv_lrat};
mod lower;
#[cfg(test)]
mod tests;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum VerificationSort {
    Int,
    Nat,
    Bool,
    I64,
    U64,
    Bv { width: u8, signed: bool },
    Range { min: i128, max: i128 },
}

#[derive(Clone, Copy)]
pub struct VerificationParam<'a> {
    pub name: &'a str,
    pub sort: VerificationSort,
}

#[derive(Clone, Copy)]
pub enum VerificationExpr<'a> {
    Const(i128),
    Var(&'a str),
    Len(&'a str),
    Add(&'a Self, &'a Self),
    Sub(&'a Self, &'a Self),
    Neg(&'a Self),
    Mul(&'a Self, &'a Self),
    App { callee: &'a str, args: &'a [Self] },
    Ite { cond: &'a VerificationPred<'a>, then_expr: &'a Self, else_expr: &'a Self },
    Bool(&'a VerificationPred<'a>),
}

#[derive(Clone, Copy)]
pub enum VerificationPred<'a> {
    True,
    False,
    Cmp { op: CmpOp, lhs: VerificationExpr<'a>, rhs: VerificationExpr<'a> },
    Not(&'a Self),
    And(&'a Self, &'a Self),
    Or(&'a Self, &'a Self),
    Implies(&'a Self, &'a Self),
}

#[derive(Clone, Copy)]
pub enum VerificationStmt<'a> {
    Nop,
    Seq(&'a [Self]),
    Assign { var: &'a str, expr: VerificationExpr<'a> },
    If { cond: VerificationPred<'a>, then_branch: &'a Self, else_branch: &'a Self },
    While { invariant: VerificationPred<'a>, cond: VerificationPred<'a>, body: &'a Self },
    Assert { pred: VerificationPred<'a>, label: u32 },
    /// Trusted refinement already established by the compiler.
    Assume { pred: VerificationPred<'a> },
    ProofCall { callee: &'a str, args: &'a [VerificationExpr<'a>], is_recursive: bool, label: u32 },
}

#[derive(Clone, Copy)]
pub struct VerificationSpecFn<'a> {
    pub name: &'a str,
    pub params: &'a [VerificationParam<'a>],
    pub result_sort: VerificationSort,
    pub body: VerificationExpr<'a>,
    pub decreases: Option<VerificationExpr<'a>>,
}

#[derive(Clone, Copy)]
pub struct VerificationBody<'a> {
    pub name: &'a str,
    pub mode: FnMode,
    pub params: &'a [VerificationParam<'a>],
    pub requires: VerificationPred<'a>,
    pub ensures: VerificationPred<'a>,
    pub decreases: Option<VerificationExpr<'a>>,
    pub body: VerificationStmt<'a>,
    pub body_digest: BodyDigest,
}

/// The declaration lists can be temporary. Reports borrow only source names.
pub struct VerificationModule<'items, 'src> {
    pub specs: &'items [VerificationSpecFn<'src>],
    pub bodies: &'items [VerificationBody<'src>],
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum VerificationOutcome {
    Verified,
    Cached,
    Counterexample,
    Unknown(ProofHint),
}

#[derive(Clone, Copy, Debug)]
pub struct ObligationReport<'a> {
    pub name: &'a str,
    pub outcome: VerificationOutcome,
    pub failing_vc: Option<VcKind>,
    pub key: ProofKey,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum VerificationError {
    Ir(VerifyError),
    Cache(ProofDbError),
    Kernel(blaze_verify::KernelReject),
    InvalidSort(VerificationSort),
    DuplicateName(TextHead<128>),
    UnknownVariable(TextHead<128>),
    InvalidCall(TextHead<128>),
    MutableProofParameter(TextHead<128>),
    UnmeasuredProofLoop,
    Termination { name: TextHead<128>, outcome: VerificationOutcome },
}

impl From<VerifyError> for VerificationError {
    fn from(error: VerifyError) -> Self { Self::Ir(error) }
}

#[blaze::pure]
fn classify(verdict: &Verdict<'_>) -> (VerificationOutcome, Option<VcKind>) {
    match verdict {
        Verdict::Proved(_) => (VerificationOutcome::Verified, None),
        Verdict::Counterexample { failing_vc, .. } =>
            (VerificationOutcome::Counterexample, failing_vc.map(|vc| vc.kind)),
        Verdict::Unknown { failing_vc, hint, .. } =>
            (VerificationOutcome::Unknown(*hint), failing_vc.map(|vc| vc.kind)),
    }
}

#[derive(Clone, Copy)]
enum Visit<'src> {
    Pending,
    Visiting,
    Done(ObligationReport<'src>),
}

struct Session<'s, 'items, 'src, 'id, 'a> {
    module: &'s VerificationModule<'items, 'src>,
    symbols: &'s mut lower::Symbols<'src>,
    ir: &'s mut VerifyIr<'id>,
    env: &'s SpecEnv<'id>,
    db: &'s mut ProofDb<'id>,
    visits: &'s mut [Visit<'src>],
    budget: ProveBudget,
    alloc: &'s BrandedAlloc<'id, Alloc<'a>>,
}

impl<'src, 'id> Session<'_, '_, 'src, 'id, '_> {
    /// Postorder prevents an invalid lemma from discharging a caller. A self
    /// edge is handled by the recursive decrease VC, never by the cache.
    fn visit(&mut self, index: usize, depth: u32) -> Result<ObligationReport<'src>, VerificationError> {
        let limit = self.ir.limits().max_depth;
        if depth >= limit { return Err(VerifyError::DepthExceeded { depth, limit }.into()); }
        let module = self.module;
        let env = self.env;
        let owner = lower::symbol(module.specs.len() + index)?;
        let invalid = VerifyError::InvalidSpecDef { func: owner };
        let body = module.bodies.get(index).ok_or(invalid)?;
        let width = body.bit_width()?;
        let state = self.visits.get_mut(index).ok_or(invalid)?;
        if let Visit::Done(report) = *state { return Ok(report); }
        *state = Visit::Visiting;
        let lemma = env.lemma_contract(owner).ok_or(invalid)?;
        let params = env.lemma_params(lemma);
        let a = self.alloc;
        let mut calls = guard(CompactVec::new(), *a.alloc());
        let stmt = lower::Lower {
            ir: self.ir, env, module, symbols: self.symbols, owner, params: body.params, width,
            vars: params, calls: &mut calls.0, alloc: a,
        }.stmt(body.mode, &body.body, 0)?;
        let mut digests = guard(CompactVec::new(), *a.alloc());
        let mut blocked = None;
        for &target in calls.0.as_slice() {
            let callee = lower::symbol(module.specs.len() + target)?;
            let contract = env.lemma_contract(callee).ok_or(invalid)?;
            lower::push(&mut digests.0, contract.contract_digest, *a.alloc())?;
            if target != index {
                if matches!(self.visits.get(target), Some(Visit::Visiting)) {
                    return Err(VerifyError::MutualRecursionUnsupported {
                        func_a: owner, func_b: callee,
                    }.into());
                }
                let dependency = self.visit(target, depth + 1)?;
                if !matches!(dependency.outcome, VerificationOutcome::Verified | VerificationOutcome::Cached) {
                    blocked = Some(dependency.name);
                }
            }
        }
        let contract = self.ir.make_contract_full(
            body.name, body.mode, params, lemma.requires, lemma.ensures, stmt,
            lemma.decreases, Some(owner), a,
        )?;
        let key = |defs: &[SpecDigest]| ProofKey::derive(
            body.body_digest, lemma.contract_digest, digests.0.as_slice(), defs,
        );
        let mut report = ObligationReport {
            name: body.name, outcome: VerificationOutcome::Verified, failing_vc: None, key: key(&[]),
        };
        let lookup = if blocked.is_some() { Ok(None) } else { self.lookup(&contract, &key) };
        let conflict_fuel = u64::from(self.ir.limits().max_branches);
        let exhausted = |used: u32, limit: u32| VerificationOutcome::Unknown(ProofHint::fuel_exhausted(
            u64::from(used), u64::from(limit), 0, conflict_fuel, body.name,
        ));
        if let Some(name) = blocked {
            report.outcome = VerificationOutcome::Unknown(ProofHint::missing_callee_contract(
                name, "Prove the called lemma before using its postcondition.",
            ));
        } else if let Err(VerificationError::Ir(VerifyError::StepBudgetExhausted { used, limit })) = lookup {
            report.outcome = exhausted(used, limit);
        } else if let Some(hit) = lookup? {
            report.outcome = VerificationOutcome::Cached;
            report.key = hit;
            // A cached integer certificate carries no evidence about overflow.
            if let Some(width) = width {
                // With no specs, lookup skips VC generation. Replay can be
                // the first walk of the body under this request's step cap.
                match self.check_bitvectors(&contract, width, &mut report) {
                    Ok(()) => {}
                    Err(VerificationError::Ir(VerifyError::StepBudgetExhausted { used, limit })) => {
                        report.outcome = exhausted(used, limit);
                    }
                    Err(error) => return Err(error),
                }
            }
        } else {
            let result = match verify_contract_with_specs(self.ir, &contract, env, self.budget, a) {
                Ok(result) => result,
                Err(VerifyError::StepBudgetExhausted { used, limit }) => {
                    report.outcome = exhausted(used, limit);
                    *self.visits.get_mut(index).ok_or(invalid)? = Visit::Done(report);
                    return Ok(report);
                }
                Err(error) => return Err(error.into()),
            };
            let result = LinearGuard::new(result, |r: blaze_verify::SpecVerdict<'id>| r.free(a));
            report.key = key(result.unfolded_spec_digests.as_slice());
            (report.outcome, report.failing_vc) = classify(&result.verdict);
            if let Some(width) = width {
                self.check_bitvectors(&contract, width, &mut report)?;
            }
            if report.outcome == VerificationOutcome::Verified {
                let cert = ProofKernel::check_contract(
                    body.body_digest, digests.0.as_slice(), &result,
                ).map_err(VerificationError::Kernel)?;
                if !self.db.get(cert.proof_key()).is_some_and(|existing|
                    existing.witness_kind_tag() == blaze_verify::witness_tags::CONTRACT)
                {
                    self.db.insert(cert, a).map_err(VerificationError::Cache)?;
                }
            }
        }
        *self.visits.get_mut(index).ok_or(invalid)? = Visit::Done(report);
        Ok(report)
    }

    // Integer validity alone says nothing about wraparound. Check the same
    // obligations in the declared word domain before admitting a certificate.
    fn check_bitvectors(
        &mut self, contract: &blaze_verify::FnContract, width: BvWidth,
        report: &mut ObligationReport<'_>,
    ) -> Result<(), VerificationError> {
        let a = self.alloc;
        let vcs = blaze_verify::vc::generate_vcs_with_specs(self.ir, contract, self.env, a)?;
        let vcs = LinearGuard::new(vcs, |v: blaze_verify::VcSet<'id>| v.free(a));
        for vc in vcs.obligations() {
            let failure = bitvector_failure(
                report.name, self.ir, vc.pred, self.env,
                // A successful integer proof unfolds each VC at least once.
                // Keep BV dependencies within that same certificate key.
                UnfoldFuel::One, width, self.budget, a,
            );
            if let Some(outcome) = failure {
                report.outcome = outcome;
                report.failing_vc = Some(vc.kind);
                return Ok(());
            }
        }
        // A mathematical countermodel need not survive wrapping.
        if report.outcome == VerificationOutcome::Counterexample {
            report.outcome = VerificationOutcome::Unknown(ProofHint::opaque_operation(
                "wrapping arithmetic", "Specify the intended overflow bounds.",
            ));
        }
        Ok(())
    }

    /// Reconstruct the ordered dependencies without solving. A mixed-fuel
    /// proof may miss both probes. Its exact key is still checked on insertion.
    fn lookup(
        &mut self, contract: &blaze_verify::FnContract, key: impl Fn(&[SpecDigest]) -> ProofKey,
    ) -> Result<Option<ProofKey>, VerificationError> {
        use blaze_verify::{StepBudget, instantiate_spec_definitions};
        if self.db.is_empty() { return Ok(None); }
        let cached = |k| self.db.get(k)
            .filter(|c| c.witness_kind_tag() == blaze_verify::witness_tags::CONTRACT)
            .map(|_| k);
        if self.module.specs.is_empty() { return Ok(cached(key(&[]))); }
        let a = self.alloc;
        let vcs = blaze_verify::vc::generate_vcs_with_specs(self.ir, contract, self.env, a)?;
        let vcs = LinearGuard::new(vcs, |v: blaze_verify::VcSet<'id>| v.free(a));
        for fuel in [UnfoldFuel::One, UnfoldFuel::Two] {
            let mut defs = guard(CompactVec::new(), *a.alloc());
            for vc in vcs.obligations() {
                let mut steps = StepBudget::new(self.ir.limits().max_steps);
                let inst = instantiate_spec_definitions(self.ir, vc.pred, self.env, fuel, &mut steps, a)?;
                let inst = LinearGuard::new(inst, |i: blaze_verify::SpecInstantiation<'id>| i.free(a));
                for &digest in inst.unfolded_spec_digests.as_slice() {
                    if !defs.0.as_slice().contains(&digest) {
                        lower::push(&mut defs.0, digest, *a.alloc())?;
                    }
                }
            }
            if let Some(hit) = cached(key(defs.0.as_slice())) { return Ok(Some(hit)); }
            if defs.0.is_empty() { break; }
        }
        Ok(None)
    }
}

fn bitvector_failure<'id>(
    name: &str, ir: &mut VerifyIr<'id>, pred: blaze_verify::PredId, env: &SpecEnv<'id>,
    fuel: UnfoldFuel, width: BvWidth, budget: ProveBudget, alloc: &BrandedAlloc<'id, Alloc<'_>>,
) -> Option<VerificationOutcome> {
    use crate::prove_command::{ObligationKind, ProveStatus};
    let answer = prove_verify_pred_bv_lrat(
        name, ObligationKind::Contract, ir, pred, env, fuel, width, budget, alloc,
    );
    match answer.status {
        ProveStatus::Proved if answer.round_trip_verified => None,
        ProveStatus::Refuted => Some(VerificationOutcome::Counterexample),
        ProveStatus::Open | ProveStatus::Refused | ProveStatus::Vacuous | ProveStatus::Proved =>
            Some(VerificationOutcome::Unknown(answer.hint.unwrap_or_else(||
                ProofHint::opaque_operation(
                    "fixed-width verification", "Provide a homogeneous word-width obligation with a replayable proof.",
                )
            ))),
    }
}

impl BvWidth {
    #[blaze::pure]
    fn signature(
        params: &[VerificationParam<'_>], result: Option<VerificationSort>,
    ) -> Result<Option<Self>, VerificationError> {
        let mut selected = None;
        for sort in params.iter().map(|param| param.sort).chain(result) {
            // Every arithmetic node is lowered in one domain. Boolean terms
            // have the same 0/1 representation in either domain.
            let domain = match sort {
                VerificationSort::Bool => continue,
                VerificationSort::Bv { width, signed } =>
                    Some(Self::new(width, signed).ok_or(VerificationError::InvalidSort(sort))?),
                VerificationSort::Int | VerificationSort::Nat | VerificationSort::I64 |
                VerificationSort::U64 | VerificationSort::Range { .. } => None,
            };
            if selected.is_some_and(|prior| prior != domain) {
                return Err(VerificationError::InvalidSort(sort));
            }
            selected = Some(domain);
        }
        Ok(selected.flatten())
    }
}

impl VerificationBody<'_> {
    #[blaze::pure]
    fn bit_width(&self) -> Result<Option<BvWidth>, VerificationError> {
        BvWidth::signature(self.params, None)
    }
}

impl VerificationSpecFn<'_> {
    #[blaze::pure]
    fn bit_width(&self) -> Result<Option<BvWidth>, VerificationError> {
        BvWidth::signature(self.params, Some(self.result_sort))
    }
}

/// Return one report per body, in declaration order. The caller owns the
/// report vector and releases it with `drop_with(*alloc.alloc())`.
pub fn prove_verification_module<'src, 'id>(
    module: &VerificationModule<'_, 'src>,
    db: &mut ProofDb<'id>,
    budget: ProveBudget,
    alloc: &BrandedAlloc<'id, Alloc<'_>>,
) -> Result<CompactVec<ObligationReport<'src>>, VerificationError> {
    // Cache probes, recursion checks and BV regeneration all read the arena's caps.
    let limits = VerifyLimits::SHIPPED.with_budget(budget);
    let mut ir = LinearGuard::new(VerifyIr::new(limits), |ir: VerifyIr<'id>| ir.free(alloc));
    let mut env = LinearGuard::new(SpecEnv::new(), |env: SpecEnv<'id>| env.free(alloc));
    let mut symbols = guard(lower::Symbols::new(), *alloc.alloc());
    lower::declare(module, &mut ir, &mut env, &mut symbols.0, alloc)?;
    for (i, spec) in module.specs.iter().enumerate() {
        let func = lower::symbol(i)?;
        let def = env.spec_def(func).ok_or(VerifyError::InvalidSpecDef { func })?;
        let result = verify_spec_def_termination(&mut ir, def, &env, budget, alloc)?;
        let (outcome, _) = classify(&result.verdict);
        result.free(alloc);
        if outcome != VerificationOutcome::Verified {
            return Err(VerificationError::Termination { name: TextHead::of(spec.name), outcome });
        }
        // Wrapping can change both the branch that recurses and the rank.
        // Keep all definitions opaque until their termination is established.
        if let Some(width) = spec.bit_width()? {
            let vcs = blaze_verify::generate_spec_termination_vcs(&mut ir, def, &env, alloc)?;
            let vcs = LinearGuard::new(vcs, |v: blaze_verify::VcSet<'id>| v.free(alloc));
            for vc in vcs.obligations() {
                if let Some(outcome) = bitvector_failure(
                    spec.name, &mut ir, vc.pred, &env, UnfoldFuel::Zero, width, budget, alloc,
                ) {
                    return Err(VerificationError::Termination { name: TextHead::of(spec.name), outcome });
                }
            }
        }
    }
    let mut visits = guard(CompactVec::new(), *alloc.alloc());
    let mut reports = guard(CompactVec::new(), *alloc.alloc());
    for _body in module.bodies {
        lower::push(&mut visits.0, Visit::Pending, *alloc.alloc())?;
    }
    let mut session = Session {
        module, symbols: &mut symbols.0, ir: &mut ir, env: &env, db,
        visits: visits.0.as_mut_slice(), budget, alloc,
    };
    for index in 0..module.bodies.len() {
        lower::push(&mut reports.0, session.visit(index, 0)?, *alloc.alloc())?;
    }
    Ok(reports.dismiss().0)
}

/// Verify a self-contained body without separate spec or lemma declarations.
pub fn prove_verification_body<'src, 'id>(
    body: &VerificationBody<'src>,
    db: &mut ProofDb<'id>,
    budget: ProveBudget,
    alloc: &BrandedAlloc<'id, Alloc<'_>>,
) -> Result<ObligationReport<'src>, VerificationError> {
    let specs: [VerificationSpecFn<'src>; 0] = [];
    let module = VerificationModule { specs: &specs, bodies: core::slice::from_ref(body) };
    let reports = guard(prove_verification_module(&module, db, budget, alloc)?, *alloc.alloc());
    let report = reports.0.as_slice().first().ok_or_else(|| VerificationError::InvalidCall(TextHead::of(body.name)))?;
    Ok(ObligationReport {
        name: body.name, outcome: report.outcome, failing_vc: report.failing_vc, key: report.key,
    })
}

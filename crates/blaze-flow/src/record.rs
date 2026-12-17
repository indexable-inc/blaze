//! One body's record (flow.md section 6): its findings, and the proof the code builder takes.
#![blaze::sans_io]

use blaze_own::{Erased, Vec};
use core::alloc::Allocator;

use crate::cert::{FlowCertError, FlowSafetyProof, certify_flow};
use crate::flow::{Bound, Flow};
use crate::loans::{
    BorrowFinding, LoanParts, TierOne, facts_with_inits, loan_parts_validated,
    tier_one_with_squaring_steps, tier_two_validated,
};
use crate::moves::{MoveFinding, check_moves_planted, check_moves_with_inits, inits};

/// Maximum word count of the dense TCB safety witness (`~2 MiB`) audited inline by [`check`].
/// Callers with a larger frame can invoke [`crate::cert::certify_flow`] directly.
const TCB_MAX_WITNESS_WORDS: usize = 262_144;

fn within_tcb_witness_budget<A: Allocator>(flow: &Flow<A>) -> bool {
    let n = flow.stmts.len();
    if n == 0 || flow.blocks.is_empty() {
        return false;
    }
    // The verifier recomputes out call targets from the CFG. The inline budget
    // excludes explicit out loans even though direct certification supports them.
    if flow.loans.iter().any(|l| l.kind == crate::flow::BorrowKind::Out) {
        return false;
    }
    let Ok(num_locals) = usize::try_from(flow.locals) else { return false };
    let Ok(num_origins) = usize::try_from(flow.origins) else { return false };
    let num_places = flow.places.len();
    let num_loans = flow.loans.len();
    let lw_loc = crate::bits::words_for(num_locals);
    let lw_plc = crate::bits::words_for(num_places);
    let lw_loan = crate::bits::words_for(num_loans);
    let Some(base) = n.checked_mul(lw_plc.saturating_add(lw_loc.saturating_mul(2)).saturating_add(lw_loan.saturating_mul(2))) else {
        return false;
    };
    let Some(ol) = n.checked_mul(num_origins).and_then(|x| x.checked_mul(lw_loan)) else {
        return false;
    };
    base.checked_add(ol).map_or(false, |total| total <= TCB_MAX_WITNESS_WORDS)
}

/// A planted bug for the simulations' controls; `None` everywhere but in a control.
#[doc(hidden)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Plant {
    None,
    /// The move dataflows join by intersection where they must unite.
    MovesIntersect,
    /// Tier two's second contains rule runs against the subset: loans flow from `O2` to `O1`.
    TierTwoReversed,
    /// Tier one does not close contained loans over the subset graph.
    TierOneUnclosed,
    /// The signature's relations are ignored: no placeholder is known to outlive another.
    KnownIgnored,
    /// A relation the signature does not state is taken as known: every pair of placeholders.
    AllKnown,
    /// A statement's operands are all checked against its entry state, not each after the
    /// moves of the ones before it (moves.rs `check_moves_planted`): `(p, p)` is clean.
    OperandsAtEntry,
}

/// Proof that a body passed the move and borrow checks. [`check`] also verifies
/// a TCB certificate for bodies eligible under the inline witness budget.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Checked {
    /// Which tier accepted: 1 or 2.
    tier: u8,
    /// Proof minted by the linear or dense TCB verifier.
    tcb_proof: Option<FlowSafetyProof>,
}

impl Checked {
    pub fn tier(self) -> u8 {
        self.tier
    }

    pub fn tcb_proof(self) -> Option<FlowSafetyProof> {
        self.tcb_proof
    }
}

/// One body's record: findings sorted by point, and the proof when there are none.
pub struct Record<A: Allocator> {
    pub moves: Vec<MoveFinding, A>,
    pub borrows: Vec<BorrowFinding, A>,
    /// The borrow, the conflict and the later use of each `Invalidated` finding in `borrows`,
    /// in its order (loans.rs [`loan_parts`]).
    pub loan_parts: Vec<LoanParts, A>,
    pub proof: Option<Checked>,
    /// Populated if the untrusted move/borrow analyzer reported zero findings but the independent
    /// zero-search TCB verifier rejected the body (catching a soundness bug in `moves`/`loans`).
    /// Whenever `Some(_)`, `proof` is withheld (`None`).
    pub cert_error: Option<FlowCertError>,
}

/// The move check, then tier one, then tier two only if tier one cannot accept.
pub fn check<A: Allocator + Copy>(flow: &Flow<A>, alloc: A) -> Result<Record<A>, Bound> {
    check_planted(flow, Plant::None, alloc)
}

/// Carry the caller's function identity in a refusal. This can be the complete
/// borrowed spelling, or the item key a driver resolves when printing its diagnostic.
pub fn check_named<N, A: Allocator + Copy>(
    function: N, flow: &Flow<A>, alloc: A,
) -> Result<Record<A>, Bound<N>> {
    check(flow, alloc).map_err(|bound| bound.in_function(function))
}

#[doc(hidden)]
pub fn check_planted<A: Allocator + Copy>(
    flow: &Flow<A>,
    plant: Plant,
    alloc: A,
) -> Result<Record<A>, Bound> {
    // Two-tier linear fast-path borrowck: trivial straight-line / no-loop / single-assignment /
    // no-reborrow bodies are verified in one O(S) zero-allocation stack pass before allocating
    // full dataflow/Polonius/witness structures (100% sound per Rule 4; any violation or
    // non-trivial CFG falls through to full `moves` + `tier_one`/`tier_two` + `certify_flow`).
    if plant == Plant::None {
        flow.validate()?;
        if let Some(tcb_proof) = crate::cert::try_certify_linear_flow(flow) {
            return Ok(Record {
                moves: Vec::new_in(alloc),
                borrows: Vec::new_in(alloc),
                loan_parts: Vec::new_in(alloc),
                proof: Some(Checked { tier: 1, tcb_proof: Some(tcb_proof) }),
                cert_error: None,
            });
        }
    }
    // Share the unplanted `Inits` between the move check and `facts` (when `MovesIntersect` is
    // planted, keep it isolated to moves so liveness still sees the unplanted init dataflow).
    let (moves, facts) = if plant == Plant::MovesIntersect {
        let moves = check_moves_planted(flow, plant, alloc)?;
        let facts = facts_with_inits(flow, inits(flow, Plant::None, alloc)?, plant, alloc)?;
        (moves, facts)
    } else {
        let st = inits(flow, Plant::None, alloc)?;
        let moves = check_moves_with_inits(flow, &st, plant, alloc);
        let facts = facts_with_inits(flow, st, plant, alloc)?;
        (moves, facts)
    };
    // Inits already validated these same immutable tables for both branches.
    let (borrows, tier) = match tier_one_with_squaring_steps(flow, &facts, plant, alloc, &mut 0)? {
        TierOne::Accepted => (Vec::new_in(alloc), 1),
        TierOne::Refused => (tier_two_validated(flow, &facts, plant, alloc)?, 2),
    };
    let loan_parts = loan_parts_validated(flow, &facts, &borrows, alloc);
    let mut cert_error = None;
    let proof = if moves.is_empty() && borrows.is_empty() {
        if plant == Plant::None && within_tcb_witness_budget(flow) {
            let erased = Erased::new(alloc);
            let certificate = with alloc = erased.handle() { certify_flow(flow) };
            match certificate {
                Ok((_, tcb_proof)) => Some(Checked { tier, tcb_proof: Some(tcb_proof) }),
                Err(err) => {
                    cert_error = Some(err);
                    None
                }
            }
        } else {
            Some(Checked { tier, tcb_proof: None })
        }
    } else {
        None
    };
    Ok(Record { moves, borrows, loan_parts, proof, cert_error })
}

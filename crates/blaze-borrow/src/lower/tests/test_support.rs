//! Differential checks for coroutine lowering fixtures.

use blaze_typeck::{BodyView, Checked, ExprId};
use core::alloc::Allocator;

use crate::lower::{LowerFacts, LoweredAsync, Refusal, lower_async, lower_async_witness};

/// Production lowering for async block `block` ([`crate::lower::lower_async`]), cross-checked against
/// the region-erased witness lowering ([`crate::lower::coroutine::lower_async_witness`]).
pub(crate) fn lower_async_checked<A: Allocator + Copy, F: LowerFacts>(
    body: &BodyView<'_>,
    ck: &Checked<'_>,
    block: ExprId,
    facts: &F,
    alloc: A,
) -> Result<LoweredAsync<A>, Refusal> {
    let production = lower_async(body, ck, block, facts, alloc);
    if let Ok(p) = &production {
        let w = match lower_async_witness(body, ck, block, facts, alloc) {
            Ok(w) => w,
            Err(r) => panic!("the witness lowering refused {r:?} where production's lowered async block {block:?}"),
        };
        witness_differs(p, w.lowered_for_oracle(), alloc, |d| {
            panic!("the witness of async block {block:?} differs from production's lowering: {d}");
        });
    }
    production
}

/// Report the first difference between production's lowering `p` and the witness's `w` of one async
/// block, origins dropped: the locals and their types, wraps and identities, the statements,
/// blocks, operands, successors, places, raw addresses, loans (place, kind, statement) and suspensions, and
/// the saved bits. Equal lowerings never call `report`.
pub(crate) fn witness_differs<A: Allocator + Copy>(
    p: &LoweredAsync<A>,
    w: &LoweredAsync<A>,
    alloc: A,
    report: impl FnOnce(core::fmt::Arguments<'_>),
) {
    let (pf, wf) = (&p.flow, &w.flow);
    if (pf.locals, pf.args) != (wf.locals, wf.args) {
        return report(format_args!("locals/args {:?} vs {:?}", (pf.locals, pf.args), (wf.locals, wf.args)));
    }
    if p.local_ty[..] != w.local_ty[..] || p.local_wrap[..] != w.local_wrap[..] || p.identity[..] != w.identity[..] {
        return report(format_args!("a local's type, wrap or identity"));
    }
    if p.point_of[..] != w.point_of[..] {
        return report(format_args!("the suspensions"));
    }
    if pf.stmts.len() != wf.stmts.len() {
        return report(format_args!("{} statements vs {}", pf.stmts.len(), wf.stmts.len()));
    }
    if let Some(i) = (0..pf.stmts.len()).find(|&i| pf.stmts[i] != wf.stmts[i]) {
        return report(format_args!("statement {i}: {:?} vs {:?}", pf.stmts[i], wf.stmts[i]));
    }
    for i in 0..pf.stmts.len() {
        let s = blaze_flow::flow::Stmt(crate::must_ok(u32::try_from(i), "statement index fits u32"));
        if pf.raw_address(s) != wf.raw_address(s) {
            return report(format_args!("raw address at {i}: {:?} vs {:?}", pf.raw_address(s), wf.raw_address(s)));
        }
    }
    if pf.blocks[..] != wf.blocks[..] || pf.operands[..] != wf.operands[..] || pf.succ[..] != wf.succ[..] {
        return report(format_args!("the blocks, operands or successors"));
    }
    if pf.places[..] != wf.places[..] || pf.local_places[..] != wf.local_places[..] {
        return report(format_args!("the places"));
    }
    if pf.loans.len() != wf.loans.len()
        || pf.loans.iter().zip(wf.loans.iter()).any(|(a, b)| (a.place, a.kind, a.at) != (b.place, b.kind, b.at))
    {
        return report(format_args!("the loans"));
    }
    let (ps, ws) = match (blaze_flow::saved(pf, alloc), blaze_flow::saved(wf, alloc)) {
        (Ok(a), Ok(b)) => (a, b),
        (Err(_), Ok(_)) | (Ok(_), Err(_)) | (Err(_), Err(_)) => {
            return report(format_args!("the saved analysis past its bound"));
        }
    };
    if ps.bits[..] != ws.bits[..] || ps.suspends != ws.suspends {
        report(format_args!("saved {:?} vs {:?}", &ps.bits[..], &ws.bits[..]));
    }
}

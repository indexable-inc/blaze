//! Uncached oracle for automatic minimal `FieldView` inference on inherent methods.
//! Share receiver eligibility with production, but compute the fixed point independently.

use blaze_own::Alloc;
use blaze_own::cap::Vec;
use blaze_typeck as tc;
use blaze_typeck::{FieldView, ItemKey};

use super::super::body::lower_member;
use super::super::body_reads::check_body_keyed;
use super::super::check::Records;
use super::super::source::NamesSource;
use super::super::spell::Spelling;
use crate::guarded::{Covariant, dedup_sorted_by, guard};

/// Hard bound on the number of transitive inherent methods analyzed per body (rule 18).
const MAX_INFER_METHODS: usize = 32;

struct NodeSummary<'a> {
    key: ItemKey,
    whole: FieldView,
    direct: FieldView,
    callee_uses: Covariant<'a, Vec<(ItemKey, u16)>>,
    escapes_whole: bool,
}

/// Populate `out` with `(callee, param_idx, FieldView)` for every callee in `callee_keys`:
/// explicit `FnHead::param_views` plus auto-inferred minimal `FieldView`s for eligible inherent
/// methods on structs.
pub(super) fn gather_callee_param_views<'n, 'a, S: NamesSource<'n>>(
    r: &mut Records<'_, 'n, S>,
    owner: ItemKey,
    callee_keys: &[u128],
    out: &mut Covariant<'a, Vec<(u128, u16, FieldView)>>,
    alloc: Alloc<'a>,
) -> Result<(), super::FactUnread> {
    // 1. Copy every explicit `FnHead::param_views` entry.
    let mut work = guard(Vec::new(), alloc);
    for &k in callee_keys {
        let key = ItemKey(k);
        if let Some(f) = r.store.fns.get(&key) {
            for &(idx, view) in &f.param_views {
                if !view.is_whole() {
                    with alloc = out.get().1 { out.push((k, idx, view)) };
                }
            }
        }
        if key == owner { continue; }
        if let Some(method) = super::inferable_receiver(r.names, r.store, key)? {
            if !work.0.iter().any(|&(existing, _, _)| existing == key) {
                with alloc = alloc { work.0.push((key, method.adt, method.whole)) };
            }
        }
    }

    let root_count = work.0.len();
    let Some(prepared) = r.consts.as_ref().map(|entry| entry.1) else {
        out.sort_by_key(|&(k, idx, _)| (k, idx));
        dedup_sorted_by(out, |a, b| (a.0, a.1) == (b.0, b.1));
        return Ok(());
    };

    // 2. Worklist BFS over inherent helpers on the same struct (bounded by `MAX_INFER_METHODS`).
    let mut summaries = guard(Vec::<NodeSummary<'_>>::new(), alloc);

    let mut cursor = 0usize;
    while summaries.0.len() < MAX_INFER_METHODS {
        let Some(&(method_key, struct_adt, whole)) = work.0.get(cursor) else { break };
        cursor += 1;
        if summaries.0.iter().any(|s| s.key == method_key) {
            continue;
        }

        let Ok(body) = lower_member(r.names, prepared, r.keys, r.store, method_key) else {
            with alloc = alloc {
                summaries.0.push(NodeSummary {
                    key: method_key,
                    whole,
                    direct: FieldView::EMPTY,
                    callee_uses: Covariant::new(Vec::new(), alloc),
                    escapes_whole: true,
                });
            }
            continue;
        };

        let lv = body.lowered.view();
        let Ok(spell) = Spelling::of(&lv) else {
            with alloc = alloc {
                summaries.0.push(NodeSummary {
                    key: method_key,
                    whole,
                    direct: FieldView::EMPTY,
                    callee_uses: Covariant::new(Vec::new(), alloc),
                    escapes_whole: true,
                });
            }
            continue;
        };
        let scope = body.scope(&spell);
        let Ok((done, report)) = check_body_keyed(r, &body, &scope, None, None, None) else {
            with alloc = alloc {
                summaries.0.push(NodeSummary {
                    key: method_key,
                    whole,
                    direct: FieldView::EMPTY,
                    callee_uses: Covariant::new(Vec::new(), alloc),
                    escapes_whole: true,
                });
            }
            continue;
        };
        if !done.diags.is_empty() {
            with alloc = alloc {
                summaries.0.push(NodeSummary {
                    key: method_key,
                    whole,
                    direct: FieldView::EMPTY,
                    callee_uses: Covariant::new(Vec::new(), alloc),
                    escapes_whole: true,
                });
            }
            continue;
        }

        let bview = body.typeck.view(r.store.tys.view());
        let bindings: &[tc::CallArgBinding] = report.as_ref().map_or(&[], |report| report.bindings.as_slice());
        let inf = tc::infer_private_method_view_with_bindings(&bview, &done, bindings, alloc);

        // Queue any transitive inherent callees on the SAME struct.
        for &(callee_k, param_idx) in &inf.callee_uses {
            if param_idx == 0 && callee_k != owner {
                if let Some(next) = super::inferable_receiver(r.names, r.store, callee_k)? {
                    if next.adt == struct_adt
                        && work.0.len() < MAX_INFER_METHODS
                        && !work.0.iter().any(|&(wk, _, _)| wk == callee_k)
                    {
                        with alloc = alloc { work.0.push((callee_k, next.adt, next.whole)) };
                    }
                }
            }
        }

        with alloc = alloc {
            summaries.0.push(NodeSummary {
                key: method_key,
                whole,
                direct: inf.direct,
                callee_uses: Covariant::new(Vec::from_slice(inf.callee_uses.as_slice()), alloc),
                escapes_whole: inf.escapes_whole,
            });
        }
    }

    // 3. Deterministic Kleene fixed-point over collected method summaries.
    let summaries = summaries.0.as_slice();
    let n = summaries.len();
    let mut views = with alloc = alloc { guard(Vec::with_capacity(n), alloc) };
    for s in summaries {
        let init = if s.escapes_whole { s.whole } else { s.direct };
        with alloc = alloc { views.0.push(init) };
    }
    let views = views.0.as_mut_slice();

    for _round in 0..=n.saturating_mul(2).max(1) {
        let mut changed = false;
        for (i, summary) in summaries.iter().enumerate() {
            let Some(&current) = views.get(i) else { break };
            if current.is_whole() {
                continue;
            }
            let mut next = current;
            for &(callee_k, param_idx) in summary.callee_uses.iter() {
                // Case A: another inferred helper in this SCC/worklist (param 0).
                if param_idx == 0 {
                    if let Some((_, callee_view)) = summaries.iter().zip(views.iter()).find(|(s, _)| s.key == callee_k) {
                        next = next.union(callee_view);
                        continue;
                    }
                }
                // Case B: callee has an explicit view on `param_idx`.
                if let Some(f) = r.store.fns.get(&callee_k) {
                    if let Some(&(_, ev)) = f.param_views.iter().find(|&&(ix, _)| ix == param_idx) {
                        next = next.union(&ev);
                        continue;
                    }
                }
                // Case C: no usable view. Conservatively borrow the whole receiver.
                next = next.union(&summary.whole);
            }
            if next != current {
                let Some(slot) = views.get_mut(i) else { break };
                *slot = next;
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }

    // 4. Emit inferred non-whole views for all requested root callees.
    for &(root_k, _, _) in work.0.iter().take(root_count) {
        if let Some((_, &v)) = summaries.iter().zip(views.iter()).find(|(s, _)| s.key == root_k) {
            if !v.is_whole() {
                with alloc = out.get().1 { out.push((root_k.0, 0, v)) };
            }
        }
    }

    out.sort_by_key(|&(k, idx, _)| (k, idx));
    dedup_sorted_by(out, |a, b| (a.0, a.1) == (b.0, b.1));
    Ok(())
}

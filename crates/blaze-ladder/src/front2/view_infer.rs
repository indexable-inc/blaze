//! Automatic minimal `FieldView` inference for private inherent methods (`&self` / `&mut self`
//! without an explicit `.{...}` view annotation) and view-param gathering for `front2/borrows.rs`.
//!
//! For every callee in a body:
//! - If its `FnHead::param_views` is non-empty, those declared views are supplied directly to
//!   `blaze-borrow` (`Facts::callee_param_view`).
//! - If it is a private inherent method on a struct in the same crate taking `&self` / `&mut self`
//!   with no explicit view annotation, we lower & type-check its body (and any transitive private
//!   inherent callees on the same struct, bounded by `MAX_INFER_METHODS`), call
//!   `blaze_typeck::infer_private_method_view_with_bindings`, and run a bounded Kleene fixed-point so callers
//!   get automatic split-borrow ergonomics without writing explicit view annotations.

use blaze_own::Alloc;
use blaze_own::cap::Vec;
use blaze_typeck as tc;
use blaze_typeck::{FieldView, ItemKey, Mutbl, PNode};

use super::super::body::lower_member;
use super::super::body_reads::check_body_keyed;
use super::super::check::Records;
use super::super::source::NamesSource;
use super::super::spell::Spelling;
use crate::guarded::{Covariant, dedup_sorted_by, guard};

/// Hard bound on the number of transitive private inherent methods analyzed per body (rule 18).
const MAX_INFER_METHODS: usize = 32;

/// Fast syntactic check that an item's text has private visibility (no leading `pub` after
/// attributes, comments, and whitespace).
fn is_private_item_text(text: &str) -> bool {
    let mut rest = text.as_bytes();
    while let Some((&byte, tail)) = rest.split_first() {
        if byte.is_ascii_whitespace() {
            rest = tail;
        } else if let Some(comment) = rest.strip_prefix(b"//") {
            rest = comment.splitn(2, |&b| b == b'\n').nth(1).unwrap_or(&[]);
        } else if let Some(comment) = rest.strip_prefix(b"/*") {
            rest = comment;
            let mut depth = 1usize;
            while depth > 0 {
                if let Some(after) = rest.strip_prefix(b"/*") {
                    depth += 1;
                    rest = after;
                } else if let Some(after) = rest.strip_prefix(b"*/") {
                    depth -= 1;
                    rest = after;
                } else if let Some((_, after)) = rest.split_first() {
                    rest = after;
                } else {
                    return true;
                }
            }
        } else if let Some(attribute) = rest.strip_prefix(b"#[") {
            rest = attribute;
            let mut depth = 1usize;
            while depth > 0 {
                let Some((&b, after)) = rest.split_first() else { return true };
                match b {
                    b'[' => depth += 1,
                    b']' => depth -= 1,
                    _ => {}
                }
                rest = after;
            }
        } else {
            break;
        }
    }
    if rest.starts_with(b"pub") {
        let next = rest.get(3).copied();
        if next.map_or(true, |b| b.is_ascii_whitespace() || b == b'(') {
            return false;
        }
    }
    true
}

/// Returns `Some((struct_adt, receiver_mutbl))` if `callee` is a private inherent method on a
/// struct in `owner_crate` taking `&self` or `&mut self` with no explicit param-0 view.
fn private_inherent_candidate<'n, S: NamesSource<'n>>(
    r: &Records<'_, 'n, S>,
    owner: ItemKey,
    owner_crate: Option<[u8; 8]>,
    callee: ItemKey,
) -> Option<(ItemKey, Mutbl)> {
    if callee == owner {
        return None;
    }
    let f = r.store.fns.get(&callee)?;
    if !f.self_param || !f.has_body {
        return None;
    }
    if f.param_views.iter().any(|&(idx, _)| idx == 0) {
        return None;
    }
    if let Some(oc) = owner_crate {
        if f.lib.crate_prefix() != oc {
            return None;
        }
    }
    if !is_private_item_text(f.text) {
        return None;
    }
    let container = f.container?;
    let ih = r.store.impls.get(&container)?;
    if ih.trait_.is_some() {
        return None;
    }
    let tys = r.store.tys.view();
    let Ok(PNode::Adt(struct_adt, _)) = tys.node(ih.self_ty) else {
        return None;
    };
    let &inp0 = f.inputs.first()?;
    let Ok(PNode::Ref(mutbl, _)) = tys.node(inp0) else {
        return None;
    };
    Some((struct_adt, mutbl))
}

struct NodeSummary<'a> {
    key: ItemKey,
    mutbl: Mutbl,
    direct: FieldView,
    callee_uses: Covariant<'a, Vec<(ItemKey, u16)>>,
    escapes_whole: bool,
}

/// Populate `out` with `(callee, param_idx, FieldView)` for every callee in `callee_keys`:
/// explicit `FnHead::param_views` plus auto-inferred minimal `FieldView`s for private inherent
/// methods on structs in the same crate.
pub(super) fn gather_callee_param_views<'n, 'a, S: NamesSource<'n>>(
    r: &mut Records<'_, 'n, S>,
    owner: ItemKey,
    callee_keys: &[u128],
    out: &mut Covariant<'a, Vec<(u128, u16, FieldView)>>,
    alloc: Alloc<'a>,
) {
    let owner_crate = r.store.fns.get(&owner).map(|f| f.lib.crate_prefix());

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
        if let Some((adt, mutbl)) = private_inherent_candidate(r, owner, owner_crate, key) {
            if !work.0.iter().any(|&(existing, _, _)| existing == key) {
                with alloc = alloc { work.0.push((key, adt, mutbl)) };
            }
        }
    }

    let root_count = work.0.len();
    if root_count == 0 {
        out.sort_by_key(|&(k, idx, _)| (k, idx));
        dedup_sorted_by(out, |a, b| (a.0, a.1) == (b.0, b.1));
        return;
    }

    // Need `Prepares` to lower private method bodies; if unavailable, skip inference cleanly.
    let has_prepared = r.consts.is_some();
    if !has_prepared {
        out.sort_by_key(|&(k, idx, _)| (k, idx));
        dedup_sorted_by(out, |a, b| (a.0, a.1) == (b.0, b.1));
        return;
    }

    // 2. Worklist BFS over private inherent helpers on the same struct (bounded by `MAX_INFER_METHODS`).
    let mut summaries = guard(Vec::<NodeSummary<'_>>::new(), alloc);

    let mut cursor = 0usize;
    while summaries.0.len() < MAX_INFER_METHODS {
        let Some(&(method_key, struct_adt, mutbl)) = work.0.get(cursor) else { break };
        cursor += 1;
        if summaries.0.iter().any(|s| s.key == method_key) {
            continue;
        }

        let consts_taken = r.consts.take();
        let body_res = match consts_taken {
            Some((consts_ref, prepared_ref)) => {
                let lowered = lower_member(r.names, prepared_ref, r.keys, r.store, method_key);
                r.consts = Some((consts_ref, prepared_ref));
                lowered
            }
            None => break,
        };

        let Ok(body) = body_res else {
            with alloc = alloc {
                summaries.0.push(NodeSummary {
                    key: method_key,
                    mutbl,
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
                    mutbl,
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
                    mutbl,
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
                    mutbl,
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

        // Queue any transitive private inherent callees on the SAME struct.
        for &(callee_k, param_idx) in &inf.callee_uses {
            if param_idx == 0 {
                if let Some((c_adt, c_mutbl)) = private_inherent_candidate(r, owner, owner_crate, callee_k) {
                    if c_adt == struct_adt
                        && work.0.len() < MAX_INFER_METHODS
                        && !work.0.iter().any(|&(wk, _, _)| wk == callee_k)
                    {
                        with alloc = alloc { work.0.push((callee_k, c_adt, c_mutbl)) };
                    }
                }
            }
        }

        with alloc = alloc {
            summaries.0.push(NodeSummary {
                key: method_key,
                mutbl,
                direct: inf.direct,
                callee_uses: Covariant::new(Vec::from_slice(inf.callee_uses.as_slice()), alloc),
                escapes_whole: inf.escapes_whole,
            });
        }
    }

    // 3. Deterministic Kleene fixed-point over collected private-method summaries.
    let summaries = summaries.0.as_slice();
    let n = summaries.len();
    let mut views = with alloc = alloc { guard(Vec::with_capacity(n), alloc) };
    for s in summaries {
        let init = if s.escapes_whole {
            if s.mutbl == Mutbl::Mut { FieldView::WHOLE_MUT } else { FieldView::WHOLE_SHARED }
        } else {
            s.direct
        };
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
                // Case A: another inferred private helper in this SCC/worklist (param 0).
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
                // Case C: unknown / public / un-viewed callee -> conservatively whole receiver.
                let whole = if summary.mutbl == Mutbl::Mut {
                    FieldView::WHOLE_MUT
                } else {
                    FieldView::WHOLE_SHARED
                };
                next = next.union(&whole);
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
}

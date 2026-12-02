//! Automatic minimal `FieldView` inference for private inherent methods (`&self` / `&mut self`
//! without an explicit `.{...}` view annotation) and view-param gathering for `front2/borrows.rs`.
//!
//! For every callee in a body:
//! - If its `FnHead::param_views` is non-empty, those declared views are supplied directly to
//!   `blaze-flow-lower` (`Facts::callee_param_view`).
//! - If it is a private inherent method on a struct in the same crate taking `&self` / `&mut self`
//!   with no explicit view annotation, we lower & type-check its body (and any transitive private
//!   inherent callees on the same struct, bounded by `MAX_INFER_METHODS`), call
//!   `blaze_typeck::infer_private_method_view`, and run a bounded Kleene fixed-point so callers
//!   get automatic split-borrow ergonomics without writing explicit view annotations.

use blaze_own::{AVec, Alloc};
use blaze_typeck as tc;
use blaze_typeck::{FieldView, ItemKey, Mutbl, PNode};

use super::super::body::lower_member;
use super::super::check::{Records, check_body};
use super::super::source::NamesSource;
use super::super::spell::Spelling;

/// Hard bound on the number of transitive private inherent methods analyzed per body (rule 18).
const MAX_INFER_METHODS: usize = 32;

/// Fast syntactic check that an item's text has private visibility (no leading `pub` after
/// attributes, comments, and whitespace).
fn is_private_item_text(text: &str) -> bool {
    let bytes = text.as_bytes();
    let mut i = 0usize;
    while i < bytes.len() {
        // Skip ASCII whitespace.
        while i < bytes.len() && bytes[i].is_ascii_whitespace() {
            i += 1;
        }
        // Skip line comments (`//...`).
        if i + 1 < bytes.len() && bytes[i] == b'/' && bytes[i + 1] == b'/' {
            while i < bytes.len() && bytes[i] != b'\n' {
                i += 1;
            }
            continue;
        }
        // Skip block comments (`/* ... */`, nested).
        if i + 1 < bytes.len() && bytes[i] == b'/' && bytes[i + 1] == b'*' {
            i += 2;
            let mut depth = 1u32;
            while i + 1 < bytes.len() && depth > 0 {
                if bytes[i] == b'/' && bytes[i + 1] == b'*' {
                    depth += 1;
                    i += 2;
                } else if bytes[i] == b'*' && bytes[i + 1] == b'/' {
                    depth -= 1;
                    i += 2;
                } else {
                    i += 1;
                }
            }
            continue;
        }
        // Skip outer attributes (`#[...]`).
        if i + 1 < bytes.len() && bytes[i] == b'#' && bytes[i + 1] == b'[' {
            i += 2;
            let mut depth = 1u32;
            while i < bytes.len() && depth > 0 {
                match bytes[i] {
                    b'[' => depth += 1,
                    b']' => depth -= 1,
                    _ => {}
                }
                i += 1;
            }
            continue;
        }
        break;
    }
    let rest = &bytes[i..];
    if rest.starts_with(b"pub") {
        let next = rest.get(3).copied();
        if next.is_none_or(|b| b.is_ascii_whitespace() || b == b'(') {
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
    if let Some(oc) = owner_crate
        && f.lib.crate_prefix() != oc
    {
        return None;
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
    callee_uses: AVec<'a, (ItemKey, u16)>,
    escapes_whole: bool,
}

/// Populate `out` with `(callee, param_idx, FieldView)` for every callee in `callee_keys`:
/// explicit `FnHead::param_views` plus auto-inferred minimal `FieldView`s for private inherent
/// methods on structs in the same crate.
pub(super) fn gather_callee_param_views<'n, 'a, S: NamesSource<'n>>(
    r: &mut Records<'_, 'n, S>,
    owner: ItemKey,
    callee_keys: &[u128],
    out: &mut AVec<'a, (u128, u16, FieldView)>,
    alloc: Alloc<'a>,
) {
    let owner_crate = r.store.fns.get(&owner).map(|f| f.lib.crate_prefix());

    // 1. Copy every explicit `FnHead::param_views` entry.
    let mut infer_roots: AVec<'a, (ItemKey, ItemKey, Mutbl)> = AVec::new_in(alloc);
    for &k in callee_keys {
        let key = ItemKey(k);
        if let Some(f) = r.store.fns.get(&key) {
            for &(idx, view) in &f.param_views {
                if !view.is_whole() {
                    out.push((k, idx, view));
                }
            }
        }
        if let Some((adt, mutbl)) = private_inherent_candidate(r, owner, owner_crate, key)
            && !infer_roots.iter().any(|&(existing, _, _)| existing == key)
        {
            infer_roots.push((key, adt, mutbl));
        }
    }

    if infer_roots.is_empty() {
        out.sort_by_key(|&(k, idx, _)| (k, idx));
        out.dedup_by_key(|x| (x.0, x.1));
        return;
    }

    // Need `Prepares` to lower private method bodies; if unavailable, skip inference cleanly.
    let has_prepared = r.consts.is_some();
    if !has_prepared {
        out.sort_by_key(|&(k, idx, _)| (k, idx));
        out.dedup_by_key(|x| (x.0, x.1));
        return;
    }

    // 2. Worklist BFS over private inherent helpers on the same struct (bounded by `MAX_INFER_METHODS`).
    let mut summaries: AVec<'a, NodeSummary<'a>> = AVec::new_in(alloc);
    let mut work: AVec<'a, (ItemKey, ItemKey, Mutbl)> = AVec::new_in(alloc);
    for &item in &infer_roots {
        work.push(item);
    }

    let mut cursor = 0usize;
    while cursor < work.len() && summaries.len() < MAX_INFER_METHODS {
        let (method_key, struct_adt, mutbl) = work[cursor];
        cursor += 1;
        if summaries.iter().any(|s| s.key == method_key) {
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
            summaries.push(NodeSummary {
                key: method_key,
                mutbl,
                direct: FieldView::EMPTY,
                callee_uses: AVec::new_in(alloc),
                escapes_whole: true,
            });
            continue;
        };

        let lv = body.lowered.view();
        let Ok(spell) = Spelling::of(&lv) else {
            summaries.push(NodeSummary {
                key: method_key,
                mutbl,
                direct: FieldView::EMPTY,
                callee_uses: AVec::new_in(alloc),
                escapes_whole: true,
            });
            continue;
        };
        let scope = body.scope(&spell);
        let Ok(done) = check_body(r, &body, &scope) else {
            summaries.push(NodeSummary {
                key: method_key,
                mutbl,
                direct: FieldView::EMPTY,
                callee_uses: AVec::new_in(alloc),
                escapes_whole: true,
            });
            continue;
        };
        if !done.diags.is_empty() {
            summaries.push(NodeSummary {
                key: method_key,
                mutbl,
                direct: FieldView::EMPTY,
                callee_uses: AVec::new_in(alloc),
                escapes_whole: true,
            });
            continue;
        }

        let bview = body.typeck.view(r.store.tys.view());
        let inf = tc::infer_private_method_view(&bview, &done, alloc);

        // Queue any transitive private inherent callees on the SAME struct.
        for &(callee_k, param_idx) in &inf.callee_uses {
            if param_idx == 0
                && let Some((c_adt, c_mutbl)) = private_inherent_candidate(r, owner, owner_crate, callee_k)
                && c_adt == struct_adt
                && work.len() < MAX_INFER_METHODS
                && !work.iter().any(|&(wk, _, _)| wk == callee_k)
            {
                work.push((callee_k, c_adt, c_mutbl));
            }
        }

        summaries.push(NodeSummary {
            key: method_key,
            mutbl,
            direct: inf.direct,
            callee_uses: inf.callee_uses,
            escapes_whole: inf.escapes_whole,
        });
    }

    // 3. Deterministic Kleene fixed-point over collected private-method summaries.
    let n = summaries.len();
    let mut views: AVec<'a, FieldView> = AVec::with_capacity_in(n, alloc);
    for s in &summaries {
        let init = if s.escapes_whole {
            if s.mutbl == Mutbl::Mut { FieldView::WHOLE_MUT } else { FieldView::WHOLE_SHARED }
        } else {
            s.direct
        };
        views.push(init);
    }

    for _round in 0..=n.saturating_mul(2).max(1) {
        let mut changed = false;
        for i in 0..n {
            if views[i].is_whole() {
                continue;
            }
            let mut next = views[i];
            for &(callee_k, param_idx) in &summaries[i].callee_uses {
                // Case A: another inferred private helper in this SCC/worklist (param 0).
                if param_idx == 0
                    && let Some(j) = summaries.iter().position(|s| s.key == callee_k)
                {
                    next = next.union(&views[j]);
                    continue;
                }
                // Case B: callee has an explicit view on `param_idx`.
                if let Some(f) = r.store.fns.get(&callee_k)
                    && let Some(&(_, ev)) = f.param_views.iter().find(|&&(ix, _)| ix == param_idx)
                {
                    next = next.union(&ev);
                    continue;
                }
                // Case C: unknown / public / un-viewed callee -> conservatively whole receiver.
                let whole = if summaries[i].mutbl == Mutbl::Mut {
                    FieldView::WHOLE_MUT
                } else {
                    FieldView::WHOLE_SHARED
                };
                next = next.union(&whole);
            }
            if next != views[i] {
                views[i] = next;
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }

    // 4. Emit inferred non-whole views for all requested root callees.
    for &(root_k, _, _) in &infer_roots {
        if let Some(i) = summaries.iter().position(|s| s.key == root_k) {
            let v = views[i];
            if !v.is_whole() {
                out.push((root_k.0, 0, v));
            }
        }
    }

    out.sort_by_key(|&(k, idx, _)| (k, idx));
    out.dedup_by_key(|x| (x.0, x.1));
}

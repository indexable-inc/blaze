//! [`lower_bundle`]: lowers a checked item body together with all of its closures, coroutines,
//! anonymous const blocks, sorted closed-world [`RefEntry`] table, [`ItemSiteRow`] table,
//! [`ParamUseRow`] table, and `format_args!` template metadata, ready to encode directly as one
//! `BZIR01` unified body record ([`UnifiedBundle::encode_bzir01`]).

use core::alloc::Allocator;

use blaze_body::{
    Body, BodyRef, Callee, CalleeId, ClosureEntry, Const, ConstKind, CoroutineEntry,
    FmtTemplateRow, ItemSiteRow, ParamUseRow, RefEntry, SubConstEntry, UnifiedError, UnifiedInput,
    ref_kind, unified_flags,
};
use blaze_own::{Alloc, Erased, Vec};
use blaze_own::cap::Vec as CapVec;

use crate::guarded::Scratch;
use blaze_typeck::{BodyView, Checked, ClosureKind, Def, Expr, ExprId, ItemKey, PNode, PTy, PTys};

use crate::closure::lower_closure_at_base;
use crate::{At, BodyFacts, Construct, Lower, LowerError, lower_coroutine};

/// Resolves an [`ItemKey`] into its [`RefEntry`] metadata `(name, kind, flags, arity)` for the
/// `BZIR01` closed-world reference table.
pub trait BundleKeys {
    /// Returns `(symbol_name, ref_kind::*, ref_flags::*, arity)` for `key`.
    fn describe(&self, key: ItemKey, fallback_kind: u8) -> (&str, u8, u16, u32);
}

/// Default [`BundleKeys`] implementation for standalone lowering and unit tests: uses empty
/// display names and the inferred `ref_kind` from the call/const site.
#[derive(Clone, Copy, Debug, Default)]
pub struct DefaultKeys;

impl BundleKeys for DefaultKeys {
    fn describe(&self, _key: ItemKey, fallback_kind: u8) -> (&str, u8, u16, u32) {
        ("", fallback_kind, 0, 0)
    }
}

/// Complete lowered bundle for one item body, ready for [`UnifiedBundle::encode_bzir01`].
pub struct UnifiedBundle<A: Allocator> {
    pub owner: ItemKey,
    pub flags: u32,
    pub root: Body<A>,
    pub sub_bodies: Vec<Body<A>, A>,
    pub refs: Vec<RefEntry, A>,
    pub ref_strings: Vec<u8, A>,
    pub closures: Vec<ClosureEntry, A>,
    pub coroutines: Vec<CoroutineEntry, A>,
    pub sub_consts: Vec<SubConstEntry, A>,
    pub fmt_templates: Vec<FmtTemplateRow, A>,
    pub fmt_data: Vec<u8, A>,
    pub item_sites: Vec<ItemSiteRow, A>,
    pub poly_usage: Vec<ParamUseRow, A>,
}

impl<A: Allocator + Copy> UnifiedBundle<A> {
    /// Encodes this bundle together with `tys` (`ck.types.view()`) into one deterministic `BZIR01`
    /// byte buffer in `alloc`.
    pub fn encode_bzir01(&self, tys: PTys<'_>, alloc: A) -> Result<Vec<u8, A>, UnifiedError> {
        let erased = Erased::new(&alloc);
        let cap_alloc = erased.handle();
        let sub_views = with alloc = cap_alloc {
            let mut views = Scratch::with_capacity(self.sub_bodies.len());
            for sb in self.sub_bodies.iter() {
                views.push(sb.view());
            }
            views
        };
        let input = UnifiedInput {
            owner: self.owner,
            flags: self.flags,
            tys,
            record_schemas: &[],
            record_names: &[],
            root_body: self.root.view(),
            sub_bodies: &sub_views,
            refs: &self.refs,
            ref_strings: &self.ref_strings,
            closures: &self.closures,
            coroutines: &self.coroutines,
            sub_consts: &self.sub_consts,
            local_items: &[],
            opaques: &[],
            fmt_templates: &self.fmt_templates,
            fmt_data: &self.fmt_data,
            item_sites: &self.item_sites,
            poly_usage: &self.poly_usage,
            inline_for_tpl: &[],
        };
        blaze_body::unified::encode(&input, alloc)
    }
}

/// Collects every `ItemKey` referenced by `body`'s callees and constants into `keys`.
fn collect_body_refs(body: BodyRef<'_>, keys: &mut CapVec<(ItemKey, u8)>) using alloc: Alloc<'_> {
    for i in 0..body.callees() {
        if let Ok(callee) = body.callee(CalleeId(i)) {
            match callee {
                Callee::FnItem { key, .. } => keys.push((key, ref_kind::FN)),
                Callee::Method { key, .. } => keys.push((key, ref_kind::METHOD)),
                Callee::Intrinsic { key, .. } => keys.push((key, ref_kind::INTRINSIC)),
                Callee::Value(_) => {}
            }
        }
    }
    for i in 0..body.consts() {
        if let Ok(decl) = body.konst(Const(i)) {
            match decl.kind {
                ConstKind::Item { key, .. } => keys.push((key, ref_kind::CONST)),
                ConstKind::FnItem { key, .. } => keys.push((key, ref_kind::FN)),
                ConstKind::StaticAddr(key) => keys.push((key, ref_kind::STATIC)),
                ConstKind::Scalar { .. }
                | ConstKind::Bytes { .. }
                | ConstKind::CStr { .. }
                | ConstKind::Promoted(_)
                | ConstKind::Anon(_)
                | ConstKind::Param(_) => {}
            }
        }
    }
}

/// Lowers `body` (checked as `ck`) together with all embedded closures, coroutines, anonymous
/// const blocks, sorted closed-world [`RefEntry`] table, [`ItemSiteRow`] table, and
/// [`ParamUseRow`] table into a [`UnifiedBundle`].
pub fn lower_bundle<A: Allocator + Copy, F: BodyFacts, K: BundleKeys>(
    body: &BodyView<'_>,
    ck: &Checked<'_>,
    facts: &F,
    keys: &K,
    alloc: A,
) -> Result<UnifiedBundle<A>, LowerError> {
    let erased = Erased::new(&alloc);
    let cap_alloc = erased.handle();
    let backing = alloc;
    with alloc = cap_alloc {
        lower_bundle_in(body, ck, facts, keys, backing)
    }
}

fn lower_bundle_in<A: Allocator + Copy, F: BodyFacts, K: BundleKeys>(
    body: &BodyView<'_>,
    ck: &Checked<'_>,
    facts: &F,
    keys: &K,
    backing: A,
) -> Result<UnifiedBundle<A>, LowerError> using alloc: Alloc<'_> {
    if body.coroutine.is_some()
        && !matches!(body.exprs.get(body.root.ix()), Some(Expr::AsyncBlock { .. }))
    {
        return Err(LowerError {
            construct: Construct::Coroutine,
            at: At::Body,
            range: crate::range_of(body, body.root),
        });
    }
    let mut l = Lower::new(body, ck, facts, backing);
    l.fn_frame()?;
    let root_expr = body.root;
    let ret = l.ret;
    l.lower_into(ret, root_expr)?;
    let span = l.span(root_expr);
    l.emit_ensures(span)?;
    l.emit_exit(0, span)?;
    l.b.terminate(blaze_body::StmtKind::Return, span);
    l.fill_cleanups(span);
    let mut fmt_templates = core::mem::replace(&mut l.fmt_templates, Vec::new_in(backing));
    let mut fmt_data = core::mem::replace(&mut l.fmt_data, Vec::new_in(backing));
    let range = crate::range_of(body, root_expr);
    let root = l.b.finish().map_err(|e| LowerError { construct: Construct::Build(e), at: At::Body, range })?;

    let mut sub_bodies: Vec<Body<A>, A> = Vec::new_in(backing);
    let mut closures: Vec<ClosureEntry, A> = Vec::new_in(backing);
    let mut coroutines: Vec<CoroutineEntry, A> = Vec::new_in(backing);
    let mut sub_consts: Vec<SubConstEntry, A> = Vec::new_in(backing);
    let mut flags: u32 = 0;

    let mut closure_ord: u32 = 0;
    let mut coro_ord: u32 = 0;
    for (idx, expr) in body.exprs.iter().enumerate() {
        let Ok(eid_u32) = u32::try_from(idx) else { continue };
        let eid = ExprId(eid_u32);
        match *expr {
            Expr::Closure { is_async: false, .. } => {
                let tpl_base = u32::try_from(fmt_templates.len())
                    .map_err(|_| LowerError { construct: Construct::Malformed, at: At::Expr(eid), range })?;
                let data_base = u32::try_from(fmt_data.len())
                    .map_err(|_| LowerError { construct: Construct::Malformed, at: At::Expr(eid), range })?;
                let lowered_c = lower_closure_at_base(body, ck, facts, eid, tpl_base, data_base, backing)?;
                fmt_templates.extend_from_slice(lowered_c.fmt_templates.as_slice());
                fmt_data.extend_from_slice(lowered_c.fmt_data.as_slice());
                let body_idx = u32::try_from(sub_bodies.len()).unwrap_or(u32::MAX);
                sub_bodies.push(lowered_c.body);
                let ckind = ck
                    .closures
                    .column::<0>()
                    .iter()
                    .position(|&c| c == eid)
                    .and_then(|r| ck.closures.column::<1>().get(r).copied())
                    .map_or(0u8, |k| match k {
                        ClosureKind::Fn => 0,
                        ClosureKind::FnMut => 1,
                        ClosureKind::FnOnce => 2,
                    });
                let sig_ty = ck.expr_ty.get(idx).map_or(0, |t| t.0);
                closures.push(ClosureEntry {
                    ordinal: closure_ord,
                    body: body_idx,
                    sig_ty,
                    upvars_start: 0,
                    upvars_len: 0,
                    kind: ckind,
                    _pad0: 0,
                    _pad1: 0,
                });
                closure_ord += 1;
            }
            Expr::AsyncBlock { .. } => {
                flags |= unified_flags::HAS_ASYNC;
                let abody = lower_coroutine(body, ck, facts, eid, backing)?;
                let body_idx = u32::try_from(sub_bodies.len()).unwrap_or(u32::MAX);
                sub_bodies.push(abody);
                let out_ty = ck
                    .expr_ty
                    .get(idx)
                    .and_then(|&t| ck.types.view().node(t).ok())
                    .map_or(0, |n| match n {
                        PNode::Future(_, out, _) => out.0,
                        _ => 0,
                    });
                coroutines.push(CoroutineEntry {
                    ordinal: coro_ord,
                    body: body_idx,
                    resume_ty: 0,
                    yield_ty: 0,
                    return_ty: out_ty,
                    upvars_start: 0,
                    upvars_len: 0,
                    kind: 0,
                    _pad0: 0,
                    _pad1: 0,
                });
                coro_ord += 1;
            }
            Expr::ConstBlock { stmts, tail, .. } => {
                let mut cl = Lower::new(body, ck, facts, backing);
                let cty = cl.adjusted_ty(eid)?;
                let cty = cl.canonical_ty(cty, At::Expr(eid))?;
                cl.return_place(cty);
                let cret = cl.ret;
                if cl.block_into(cret, eid, stmts, tail).is_ok() {
                    let cspan = cl.span(eid);
                    if cl.emit_exit(0, cspan).is_ok() {
                        cl.b.terminate(blaze_body::StmtKind::Return, cspan);
                        cl.fill_cleanups(cspan);
                        if let Ok(cbody) = cl.b.finish() {
                            let body_idx = u32::try_from(sub_bodies.len()).unwrap_or(u32::MAX);
                            sub_bodies.push(cbody);
                            sub_consts.push(SubConstEntry {
                                expr_or_index: eid_u32,
                                flags: 0,
                                body: body_idx,
                                ty: cty.0,
                            });
                        }
                    }
                }
            }
            _ => {}
        }
    }

    // Collect closed-world refs from root + all sub-bodies, sort strictly ascending, dedup.
    let mut raw_refs = Scratch::new();
    collect_body_refs(root.view(), &mut raw_refs);
    for sb in sub_bodies.iter() {
        collect_body_refs(sb.view(), &mut raw_refs);
    }
    raw_refs.sort_unstable_by_key(|&(k, _)| k.0);
    let mut refs: Vec<RefEntry, A> = Vec::new_in(backing);
    let mut ref_strings: Vec<u8, A> = Vec::new_in(backing);
    let mut prev: Option<ItemKey> = None;
    for &(key, fallback_kind) in raw_refs.iter() {
        if prev == Some(key) {
            continue;
        }
        prev = Some(key);
        let (name, kind, rflags, arity) = keys.describe(key, fallback_kind);
        let name_start = u32::try_from(ref_strings.len()).unwrap_or(u32::MAX);
        ref_strings.extend_from_slice(name.as_bytes());
        let name_len = u32::try_from(name.len()).unwrap_or(u32::MAX);
        refs.push(RefEntry::new(key, name_start, name_len, kind, rflags, arity));
    }

    // Collect polymorphic item sites from `ck.callees` and `ck.expr_defs`.
    let mut item_sites: Vec<ItemSiteRow, A> = Vec::new_in(backing);
    let callee_exprs = ck.callees.column::<0>();
    let callee_keys = ck.callees.column::<1>();
    let callee_args = ck.callees.column::<2>();
    for i in 0..callee_exprs.len() {
        if let (Some(&e), Some(&k), Some(&l)) = (callee_exprs.get(i), callee_keys.get(i), callee_args.get(i)) {
            item_sites.push(ItemSiteRow {
                key: blaze_body::code::split(k.0),
                expr: e.0,
                args_start: l.start,
                args_len: l.len,
            });
        }
    }
    let def_exprs = ck.expr_defs.column::<0>();
    let def_vals = ck.expr_defs.column::<1>();
    for i in 0..def_exprs.len() {
        if let (Some(&e), Some(&d)) = (def_exprs.get(i), def_vals.get(i)) {
            let key = match d {
                Def::Fn(k) | Def::Const(k) | Def::Static(k, _) | Def::Adt(k) => Some(k),
                _ => None,
            };
            if let Some(k) = key {
                item_sites.push(ItemSiteRow {
                    key: blaze_body::code::split(k.0),
                    expr: e.0,
                    args_start: 0,
                    args_len: 0,
                });
            }
        }
    }

    // Collect polymorphic parameter usage from `ck.types`.
    let mut poly_usage: Vec<ParamUseRow, A> = Vec::new_in(backing);
    let tys = ck.types.view();
    for i in 0..tys.len() {
        let Ok(ti) = u32::try_from(i) else { break };
        if let Ok(node) = tys.node(PTy(ti)) {
            let entry = match node {
                PNode::Param(p) => Some((p, 1u32)),
                PNode::ConstParam(p) => Some((p, 2u32)),
                _ => None,
            };
            if let Some((param, flag)) = entry {
                if let Some(existing) = poly_usage.iter_mut().find(|r| r.param == param) {
                    existing.flags |= flag;
                } else {
                    poly_usage.push(ParamUseRow { param, flags: flag });
                }
            }
        }
    }
    poly_usage.sort_unstable_by_key(|r| r.param);

    Ok(UnifiedBundle {
        owner: body.owner,
        flags,
        root,
        sub_bodies,
        refs,
        ref_strings,
        closures,
        coroutines,
        sub_consts,
        fmt_templates,
        fmt_data,
        item_sites,
        poly_usage,
    })
}

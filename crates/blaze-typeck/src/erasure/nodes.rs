//! Compact the runtime graph in original column order. Reachability follows ownership
//! edges only: a local use cannot resurrect its discarded declaration and a jump does
//! not start a second walk of its enclosing loop.

use blaze_own::{Alloc, Vec};
use blaze_own::cap::Vec as Column;

use super::Remap;
use crate::zir::{Guarded, InlineForKind, InlineForSite, PathNs, TypeckBody, push_run};
use crate::{
    AsmPiece, AsmReg, BodyView, Expr, ExprId, List, Pat, PatId, PathIdx, Stmt, StmtId, StructBase,
};

fn index(n: usize) -> u32 {
    u32::try_from(n).expect("checked body column fits in u32")
}

fn number<I>(rows: &mut [Option<I>], make: fn(u32) -> I) {
    let mut next = 0;
    for row in rows {
        if row.is_some() {
            *row = Some(make(next));
            next += 1;
        }
    }
}

fn reachable<'a>(body: &BodyView<'_>, inline_fors: &[InlineForSite]) -> Remap<'a> using alloc: Alloc<'a> {
    let mut ids = Remap {
        exprs: Vec::new_in(alloc),
        pats: Vec::new_in(alloc),
        stmts: Vec::new_in(alloc),
        units: Vec::new_in(alloc),
    };
    ids.exprs.resize(body.exprs.len(), None);
    ids.pats.resize(body.pats.len(), None);
    ids.stmts.resize(body.stmts.len(), None);
    let mut exprs: Vec<ExprId, Alloc<'a>> = Vec::new_in(alloc);
    let mut pats: Vec<PatId, Alloc<'a>> = Vec::new_in(alloc);
    exprs.push(body.root);
    pats.extend_from_slice(body.params);
    while let Some(id) = exprs.pop() {
        if ids.exprs[id.ix()].is_none() {
            ids.exprs[id.ix()] = Some(id);
            if body.verification_block(id) {
                ids.units.push(id);
            } else {
                let node = body.exprs[id.ix()];
                // wire_inline_fors replaces sites with blocks. Their placeholder body,
                // pattern and synthetic iterator are reachable only through the site.
                if let Ok(at) = inline_fors.binary_search_by_key(&id, |site| site.expr) {
                    let site = inline_fors[at];
                    pats.push(site.pat);
                    exprs.push(site.iter);
                    exprs.push(site.body);
                    if let InlineForKind::Zip { lhs, rhs } = site.kind {
                        exprs.push(lhs);
                        exprs.push(rhs);
                    }
                }
                if let Expr::Block { stmts, tail, .. } | Expr::ConstBlock { stmts, tail, .. } = node {
                    for &s in &body.stmt_lists[stmts.range()] {
                        let stmt = body.stmts[s.ix()];
                        // A statement slot can vanish. An expression slot needs a unit node.
                        let skip = match stmt {
                            Stmt::Let { .. } => body.ghost_let(s),
                            Stmt::Expr { expr, .. } => body.verification_block(expr),
                            Stmt::Item => false,
                        };
                        if !skip {
                            ids.stmts[s.ix()] = Some(s);
                            match stmt {
                                Stmt::Let { pat, init, else_, .. } => {
                                    pats.push(pat);
                                    exprs.extend(init);
                                    exprs.extend(else_);
                                }
                                Stmt::Expr { expr, .. } => exprs.push(expr),
                                Stmt::Item => {}
                            }
                        }
                    }
                    exprs.extend(tail);
                } else {
                    body.children(node, &mut exprs).expect("checked expression child lists");
                    if let Expr::Let { pat, .. } = node {
                        pats.push(pat);
                    }
                    if let Expr::Match { arms, .. } = node {
                        for arm in &body.arms[arms.range()] {
                            pats.push(arm.pat);
                        }
                    }
                    if let Expr::Closure { params, .. } = node {
                        pats.extend_from_slice(&body.pat_lists[params.range()]);
                    }
                }
            }
        }
    }
    while let Some(id) = pats.pop() {
        if ids.pats[id.ix()].is_none() {
            ids.pats[id.ix()] = Some(id);
            match body.pats[id.ix()] {
                Pat::Missing | Pat::Wild | Pat::Lit(_) | Pat::NegLit(_) | Pat::Path(_) | Pat::Regex { .. } => {}
                Pat::Bind { sub, .. } => pats.extend(sub),
                Pat::Ref { inner, .. } => pats.push(inner),
                Pat::Tuple { elems, .. } | Pat::TupleStruct { elems, .. } | Pat::Or { alts: elems }
                | Pat::Slice { elems, .. } => pats.extend_from_slice(&body.pat_lists[elems.range()]),
                Pat::Struct { fields, .. } | Pat::Record { fields, .. } => {
                    for field in &body.field_pats[fields.range()] {
                        pats.push(field.pat);
                    }
                }
                Pat::Range { lo, hi, .. } => {
                    pats.extend(lo);
                    pats.extend(hi);
                }
            }
        }
    }
    ids.units.as_mut_slice().sort_unstable();
    number(ids.exprs.as_mut_slice(), ExprId);
    number(ids.pats.as_mut_slice(), PatId);
    number(ids.stmts.as_mut_slice(), StmtId);
    ids
}

fn append<T>(column: &mut Column<T>, rows: impl IntoIterator<Item = T>) -> List using alloc: Alloc<'_> {
    let start = index(column.len());
    column.extend_from_iter(rows);
    List { start, len: index(column.len()) - start }
}

struct CopyNodes<'b, 'a> {
    source: &'b BodyView<'b>,
    original: Option<&'b TypeckBody>,
    ids: &'b Remap<'a>,
    paths: Vec<Option<PathIdx>, Alloc<'a>>,
    out: &'b mut TypeckBody,
}

impl CopyNodes<'_, '_> {
    fn expr(&self, id: ExprId) -> ExprId {
        self.ids.exprs[id.ix()].expect("runtime expression points to runtime expression")
    }

    fn pat(&self, id: PatId) -> PatId {
        self.ids.pats[id.ix()].expect("runtime binding has a runtime declaration")
    }

    fn expressions(&mut self, list: List) -> List using alloc: Alloc<'_> {
        let ids = &self.ids.exprs;
        append(&mut self.out.expr_lists, self.source.expr_lists[list.range()].iter()
            .map(|id| ids[id.ix()].expect("retained expression list element")))
    }

    fn patterns(&mut self, list: List) -> List using alloc: Alloc<'_> {
        let ids = &self.ids.pats;
        append(&mut self.out.pat_lists, self.source.pat_lists[list.range()].iter()
            .map(|id| ids[id.ix()].expect("retained pattern list element")))
    }

    fn generic_args(&mut self, list: List) -> List using alloc: Alloc<'_> {
        for i in list.range() {
            self.out.type_list_ranges.push(self.source.type_list_ranges.get(i).copied().unwrap_or_default());
        }
        append(&mut self.out.type_lists, self.source.type_lists[list.range()].iter().copied())
    }

    fn segments(&mut self, list: List) -> List using alloc: Alloc<'_> {
        let start = index(self.out.segments.len());
        for i in list.range() {
            let mut segment = self.source.segments[i];
            segment.generic_args = self.generic_args(segment.generic_args);
            self.out.segments.push(segment);
            self.out.segment_ranges.push(self.source.segment_ranges.get(i).copied().unwrap_or_default());
        }
        List { start, len: list.len }
    }

    fn path(&mut self, old: PathIdx, ns: PathNs) -> PathIdx using alloc: Alloc<'_> {
        if let Some(id) = self.paths[old.ix()] {
            return id;
        }
        let mut path = self.source.paths[old.ix()];
        if let Some(anchor) = &mut path.anchor {
            if let Some(trait_id) = anchor.trait_ {
                // A qualified path's trait has no anchor of its own.
                assert!(self.source.paths[trait_id.ix()].anchor.is_none());
                anchor.trait_ = Some(self.path(trait_id, PathNs::Type));
            }
        }
        path.segments = self.segments(path.segments);
        let id = PathIdx(index(self.out.paths.len()));
        self.paths[old.ix()] = Some(id);
        self.out.paths.push(path);
        // Publication retains hygiene for subsequent lookups. AIR-only views have
        // already resolved their paths and carry no source marks.
        if let Some(original) = self.original {
            self.out.path_ns.push(original.path_ns[old.ix()]);
            self.out.path_marks.push(original.path_marks[old.ix()]);
        } else {
            self.out.path_ns.push(ns);
            self.out.path_marks.push(None);
        }
        id
    }

    fn text(&mut self, first: u32, len: u32) -> u32 using alloc: Alloc<'_> {
        let start = index(self.out.asm_text.len());
        self.out.asm_text.push_str(&self.source.asm_text[first as usize..(first + len) as usize]);
        start
    }

    fn assembly(&mut self, pieces: &mut List, operands: &mut List, abis: &mut List) using alloc: Alloc<'_> {
        let source = self.source;
        let start = index(self.out.asm_pieces.len());
        for mut piece in source.asm_pieces[pieces.range()].iter().copied() {
            if let AsmPiece::Text { first, len } = &mut piece {
                *first = self.text(*first, *len);
            }
            self.out.asm_pieces.push(piece);
        }
        pieces.start = start;
        let start = index(self.out.asm_operands.len());
        for mut operand in source.asm_operands[operands.range()].iter().copied() {
            if let Some(reg) = &mut operand.reg {
                match reg {
                    AsmReg::Class { first, len } | AsmReg::Explicit { first, len } => {
                        *first = self.text(*first, *len);
                    }
                }
            }
            operand.expr = self.expr(operand.expr);
            operand.out_expr = operand.out_expr.map(|id| self.expr(id));
            self.out.asm_operands.push(operand);
        }
        operands.start = start;
        let start = index(self.out.asm_clobbers.len());
        for &(first, len) in &source.asm_clobbers[abis.range()] {
            let first = self.text(first, len);
            self.out.asm_clobbers.push((first, len));
        }
        abis.start = start;
    }

    fn copy_expr(&mut self, mut node: Expr) -> Expr using alloc: Alloc<'_> {
        let source = self.source;
        let ids = self.ids;
        match &mut node {
            Expr::Missing | Expr::Lit(_) | Expr::Underscore => {}
            Expr::Local(p) => *p = self.pat(*p),
            Expr::Path(path) => *path = self.path(*path, PathNs::Value),
            Expr::Paren(x) | Expr::Await(x) | Expr::Do(x) | Expr::Defer(x)
            | Expr::Loop { body: x } | Expr::Continue { target: x } | Expr::Become { value: x }
            | Expr::Field { base: x, .. } | Expr::TupleField { base: x, .. }
            | Expr::Unary { operand: x, .. } | Expr::Ref { operand: x, .. }
            | Expr::RawRef { operand: x, .. } | Expr::OutRef { operand: x }
            | Expr::Cast { operand: x, .. } | Expr::AsyncBlock { body: x, .. } => *x = self.expr(*x),
            Expr::Block { stmts, tail, .. } | Expr::ConstBlock { stmts, tail, .. } => {
                *stmts = append(&mut self.out.stmt_lists, source.stmt_lists[stmts.range()].iter()
                    .filter_map(|id| ids.stmts[id.ix()]));
                *tail = tail.map(|id| self.expr(id));
            }
            Expr::If { cond, then, else_ } => {
                *cond = self.expr(*cond);
                *then = self.expr(*then);
                *else_ = else_.map(|id| self.expr(id));
            }
            Expr::Let { pat, init } => {
                *pat = self.pat(*pat);
                *init = self.expr(*init);
            }
            Expr::Match { scrutinee, arms } => {
                *scrutinee = self.expr(*scrutinee);
                let start = index(self.out.arms.len());
                for mut arm in source.arms[arms.range()].iter().copied() {
                    arm.pat = self.pat(arm.pat);
                    arm.guard = arm.guard.map(|id| self.expr(id));
                    arm.body = self.expr(arm.body);
                    self.out.arms.push(arm);
                }
                arms.start = start;
            }
            Expr::Break { value, target } => {
                *value = value.map(|id| self.expr(id));
                *target = self.expr(*target);
            }
            Expr::Return { value } => *value = value.map(|id| self.expr(id)),
            Expr::Call { callee, args } => {
                *callee = self.expr(*callee);
                *args = self.expressions(*args);
            }
            Expr::MethodCall { receiver, generic_args, args, .. } => {
                *receiver = self.expr(*receiver);
                *generic_args = self.generic_args(*generic_args);
                *args = self.expressions(*args);
            }
            Expr::Binary { lhs, rhs, .. } | Expr::Assign { lhs, rhs } | Expr::AssignOp { lhs, rhs, .. }
            | Expr::Index { base: lhs, index: rhs } => {
                *lhs = self.expr(*lhs);
                *rhs = self.expr(*rhs);
            }
            Expr::Tuple { elems } | Expr::Array { elems } => *elems = self.expressions(*elems),
            Expr::Repeat { elem, count, .. } => {
                *elem = self.expr(*elem);
                *count = count.map(|id| self.expr(id));
            }
            Expr::Struct { fields, base, .. } | Expr::Record { fields, base } => {
                let start = index(self.out.field_inits.len());
                for mut field in source.field_inits[fields.range()].iter().copied() {
                    field.expr = self.expr(field.expr);
                    self.out.field_inits.push(field);
                }
                fields.start = start;
                if let StructBase::Expr(id) = base {
                    *id = self.expr(*id);
                }
            }
            Expr::Closure { params, param_tys, body, .. } => {
                *params = self.patterns(*params);
                *param_tys = append(&mut self.out.opt_types, source.opt_types[param_tys.range()].iter().copied());
                *body = self.expr(*body);
            }
            Expr::FormatArgs { args, uses } => {
                *args = self.expressions(*args);
                *uses = append(&mut self.out.fmt_uses, source.fmt_uses[uses.range()].iter().copied());
            }
            Expr::OffsetOf { fields, .. } => *fields = self.segments(*fields),
            Expr::Asm { pieces, operands, clobber_abis, .. } => self.assembly(pieces, operands, clobber_abis),
        }
        if let Expr::Struct { path, .. } = &mut node {
            *path = self.path(*path, PathNs::Type);
        }
        node
    }

    fn copy_pat(&mut self, mut node: Pat) -> Pat using alloc: Alloc<'_> {
        match &mut node {
            Pat::Missing | Pat::Wild | Pat::Lit(_) | Pat::NegLit(_) => {}
            Pat::Bind { sub, .. } => *sub = sub.map(|id| self.pat(id)),
            Pat::Ref { inner, .. } => *inner = self.pat(*inner),
            Pat::Path(path) => *path = self.path(*path, PathNs::Value),
            Pat::Tuple { elems, .. } | Pat::Or { alts: elems } | Pat::Slice { elems, .. } => {
                *elems = self.patterns(*elems);
            }
            Pat::TupleStruct { path, elems, .. } => {
                *path = self.path(*path, PathNs::Value);
                *elems = self.patterns(*elems);
            }
            Pat::Struct { fields, .. } | Pat::Record { fields, .. } => {
                let start = index(self.out.field_pats.len());
                for mut field in self.source.field_pats[fields.range()].iter().copied() {
                    field.pat = self.pat(field.pat);
                    self.out.field_pats.push(field);
                }
                fields.start = start;
            }
            Pat::Range { lo, hi, .. } => {
                *lo = lo.map(|id| self.pat(id));
                *hi = hi.map(|id| self.pat(id));
            }
            Pat::Regex { first, len } => *first = self.text(*first, *len),
        }
        if let Pat::Struct { path, .. } = &mut node {
            *path = self.path(*path, PathNs::Type);
        }
        node
    }

    fn copy_nodes(&mut self) using alloc: Alloc<'_> {
        let body = self.source;
        let ids = self.ids;
        if let Some(original) = self.original {
            // Const gaps carry source ranges, not dense IDs. Erasing a clause cannot
            // turn an unresolved constant into a successful check.
            self.out.const_gaps.extend_from_slice(&original.const_gaps);
            for site in original.inline_fors.iter() {
                if let Some(expr) = ids.exprs[site.expr.ix()] {
                    let kind = match site.kind {
                        InlineForKind::Single { iter } => InlineForKind::Single { iter: self.expr(iter) },
                        InlineForKind::Zip { lhs, rhs } => InlineForKind::Zip {
                            lhs: self.expr(lhs),
                            rhs: self.expr(rhs),
                        },
                        InlineForKind::Variants { .. } | InlineForKind::Fields { .. } => site.kind,
                    };
                    let row = InlineForSite {
                        expr,
                        pat: self.pat(site.pat),
                        iter: self.expr(site.iter),
                        body: self.expr(site.body),
                        kind,
                    };
                    self.out.inline_fors.push(row);
                }
            }
        }
        for &param in body.params {
            let id = self.pat(param);
            self.out.params.push(id);
        }
        for (i, &new) in ids.exprs.iter().enumerate() {
            if let Some(id) = new {
                let old = ExprId(index(i));
                let node = if ids.units.binary_search(&old).is_ok() {
                    Expr::Tuple { elems: List::EMPTY }
                } else {
                    self.copy_expr(body.exprs[i])
                };
                self.out.exprs.push(node);
                self.out.source_exprs.push(body.source_expr(old));
                self.out.expr_ranges.push(body.expr_range(old));
                push_run(&mut self.out.expr_editions, id, body.expr_edition(old), body.edition);
            }
        }
        for (i, &new) in ids.pats.iter().enumerate() {
            if let Some(id) = new {
                let old = PatId(index(i));
                let node = self.copy_pat(body.pats[i]);
                self.out.pats.push(node);
                self.out.source_pats.push(body.source_pat(old));
                self.out.pat_ranges.push(body.pat_range(old));
                push_run(&mut self.out.pat_editions, id, body.pat_edition(old), body.edition);
            }
        }
        for (i, new) in ids.stmts.iter().enumerate() {
            if new.is_some() {
                let node = match body.stmts[i] {
                    Stmt::Let { pat, ty, init, else_ } => Stmt::Let {
                        pat: self.pat(pat),
                        ty,
                        init: init.map(|id| self.expr(id)),
                        else_: else_.map(|id| self.expr(id)),
                    },
                    Stmt::Expr { expr, semi } => Stmt::Expr { expr: self.expr(expr), semi },
                    Stmt::Item => Stmt::Item,
                };
                self.out.stmts.push(node);
            }
        }
    }
}

fn side_columns(body: &BodyView<'_>, ids: &Remap<'_>, out: &mut TypeckBody) using alloc: Alloc<'_> {
    let expr = |id: ExprId| -> Option<ExprId> {
        ids.exprs[id.ix()].filter(|_| ids.units.binary_search(&id).is_err())
    };
    let stmt = |id: &StmtId| ids.stmts[id.ix()];
    out.coroutine = body.coroutine;
    out.super_lets.extend_from_iter(body.super_lets.iter().filter_map(stmt));
    out.region_stmts.extend_from_iter(body.region_stmts.iter().filter_map(stmt));
    out.with_stmts.extend_from_iter(body.with_stmts.iter().filter_map(stmt));
    out.with_blocks.extend_from_iter(body.with_blocks.iter().copied().filter_map(expr));
    out.unsafe_blocks.extend_from_iter(body.unsafe_blocks.iter().copied().filter_map(expr));
    out.synthetic_matches.extend_from_iter(body.synthetic_matches.iter().copied().filter_map(expr));
    for &(old, name) in body.pat_regions {
        if let Some(id) = ids.pats[old.ix()] {
            out.pat_regions.push((id, name));
        }
    }
    macro_rules! copy_rows {
        ($field:ident) => {
            for &(old, value) in body.$field {
                if let Some(id) = expr(old) {
                    out.$field.push((id, value));
                }
            }
        };
    }
    copy_rows!(method_name_ranges);
    copy_rows!(call_arg_ints);
    copy_rows!(legacy_args);
    copy_rows!(record_expr_schemas);
    copy_rows!(loop_marks);
    copy_rows!(mut_method_bases);
    copy_rows!(expr_regions);
    for &row in body.closure_param_regions {
        if let Some(closure) = expr(row.closure) {
            out.closure_param_regions.push(crate::ClosureParamRegion { closure, ..row });
        }
    }
    for row in body.for_indices_loops {
        if let Some(loop_expr) = expr(row.loop_expr) {
            out.for_indices_loops.push(crate::ForIndicesLoop {
                loop_expr,
                pat: ids.pats[row.pat.ix()].expect("retained for loop pattern"),
                col_root: ids.pats[row.col_root.ix()].expect("retained for loop collection"),
            });
        }
    }
}

pub(super) fn compact<'a>(
    body: &BodyView<'_>,
    original: Option<&TypeckBody>,
) -> (Guarded<'a, TypeckBody>, Remap<'a>) using alloc: Alloc<'a> {
    let inline_fors: &[InlineForSite] = original.map_or(&[], |item| item.inline_fors.as_slice());
    let ids = reachable(body, inline_fors);
    let root = ids.exprs[body.root.ix()].expect("runtime root is always retained");
    let mut out = Guarded::new(TypeckBody::empty(body.owner, body.edition, root), alloc);
    let mut paths: Vec<Option<PathIdx>, Alloc<'a>> = Vec::new_in(alloc);
    paths.resize(body.paths.len(), None);
    CopyNodes { source: body, original, ids: &ids, paths, out: out.value_mut() }.copy_nodes();
    side_columns(body, &ids, out.value_mut());
    (out, ids)
}

#[cfg(test)]
#[test]
fn compact_keeps_shared_runtime_nodes_and_rebuilds_lists_in_source_order() {
    use crate::{Edition, ItemKey, fixture::Bb};

    let mut b = Bb::new();
    b.body_edition(Edition::E2024);
    let clause = b.bool();
    let hidden = b.bind("hidden");
    let secret = b.path(&["verification_only"]);
    let ghost = b.let_(hidden, None, secret);
    let read = b.local(hidden);
    let discarded = b.tuple(&[read, read]);
    let proof = b.block(&[], Some(discarded));
    let proof_stmt = b.semi(proof);
    let slot = b.block(&[], Some(read));
    let param = b.bind("live");
    let value = b.path(&["runtime"]);
    let keep = b.let_(param, None, value);
    let local = b.local(param);
    let tail = b.tuple(&[local, slot, local]);
    let root = b.block(&[ghost, proof_stmt, keep], Some(tail));
    let body = BodyView {
        ghost_lets: &[ghost],
        ghost_blocks: &[slot],
        proof_blocks: &[proof],
        requires: &[clause],
        expr_editions: &[(proof, Edition::E2018), (local, Edition::E2024)],
        ..b.view(ItemKey(1), root)
    };
    let alloc = blaze_own::testing::heap().alloc();
    let (result, ids) = with alloc = alloc { compact(&body, None) };
    let v = result.view(body.types);
    assert_eq!(v.source_exprs, &[slot, value, local, tail, root]);
    assert_eq!(v.source_pats, &[param]);
    assert_eq!(ids.units.as_slice(), &[slot]);
    assert_eq!(v.root, ExprId(4));
    assert_eq!(v.exprs[0], Expr::Tuple { elems: List::EMPTY });
    assert_eq!(v.exprs[1], Expr::Path(PathIdx(0)));
    assert_eq!(v.exprs[2], Expr::Local(PatId(0)));
    assert_eq!(v.expr_lists, &[ExprId(2), ExprId(0), ExprId(2)]);
    assert_eq!(v.expr_editions, &[(ExprId(0), Edition::E2018), (ExprId(2), Edition::E2024)]);
    assert_eq!(v.stmt_lists, &[StmtId(0)]);
    assert_eq!(v.stmts, &[Stmt::Let { pat: PatId(0), ty: None, init: Some(ExprId(1)), else_: None }]);
    assert_eq!(v.paths.len(), 1);
    assert_eq!(v.segments.len(), 1);
    assert!(v.ghost_lets.is_empty() && v.ghost_blocks.is_empty() && v.proof_blocks.is_empty());
    assert!(v.requires.is_empty());
}

#[cfg(test)]
#[test]
fn compact_rewrites_nested_patterns_arms_and_captured_locals() {
    use crate::{ItemKey, fixture::Bb};

    let mut b = Bb::new();
    let g = b.bind("g");
    let skip_pat = b.record_pat(&[("x", g)], false);
    let hidden = b.bool();
    let skip = b.let_(skip_pat, None, hidden);
    let p = b.bind("p");
    let x = b.bind("x");
    let arm = b.record_pat(&[("x", x)], false);
    let arg = b.local(p);
    let read = b.local(x);
    let nested = b.closure(&[], read);
    let matched = b.match_(arg, &[(arm, nested)]);
    let f = b.closure(&[p], matched);
    let root = b.block(&[skip], Some(f));
    let body = BodyView { ghost_lets: &[skip], ..b.view(ItemKey(2), root) };
    let alloc = blaze_own::testing::heap().alloc();
    let (result, _) = with alloc = alloc { compact(&body, None) };
    let v = result.view(body.types);
    assert_eq!(v.source_pats, &[p, x, arm]);
    assert_eq!(v.pat_lists, &[PatId(0)]);
    assert_eq!(v.field_pats.len(), 1);
    assert_eq!(v.field_pats[0].pat, PatId(1));
    assert_eq!(v.exprs[0], Expr::Local(PatId(0)));
    assert_eq!(v.exprs[1], Expr::Local(PatId(1)));
    assert_eq!(v.arms, &[crate::Arm { pat: PatId(2), guard: None, body: ExprId(2) }]);
    assert!(matches!(v.exprs[4], Expr::Closure { body: ExprId(3), .. }));
    assert!(v.stmts.is_empty() && v.stmt_lists.is_empty());
}

#[cfg(test)]
#[test]
fn wired_inline_for_block_retains_its_unlinked_placeholders() {
    use crate::{Edition, ItemKey, fixture::Bb};

    let mut b = Bb::new();
    let ghost_pat = b.bind("g");
    let hidden = b.bool();
    let ghost = b.let_(ghost_pat, None, hidden);
    let pat = b.bind("item");
    let lhs = b.bool();
    let rhs = b.bool();
    let iter = b.e(Expr::Missing);
    let template = b.e(Expr::Missing);
    let left = b.semi(lhs);
    let right = b.semi(rhs);
    let site = b.block(&[left, right], None);
    let root = b.block(&[ghost], Some(site));
    let owner = ItemKey(3);
    let body = BodyView { ghost_lets: &[ghost], ..b.view(owner, root) };
    let alloc = blaze_own::testing::heap().alloc();
    let mut original = Guarded::new(TypeckBody::empty(owner, Edition::E2024, root), alloc);
    let (result, _) = with alloc = alloc {
        original.value_mut().inline_fors.push(InlineForSite {
            expr: site, pat, iter, body: template, kind: InlineForKind::Zip { lhs, rhs },
        });
        compact(&body, Some(&original))
    };
    assert_eq!(result.source_exprs.as_slice(), &[lhs, rhs, iter, template, site, root]);
    assert_eq!(result.source_pats.as_slice(), &[pat]);
    assert_eq!(result.inline_fors.as_slice(), &[InlineForSite {
        expr: ExprId(4), pat: PatId(0), iter: ExprId(2), body: ExprId(3),
        kind: InlineForKind::Zip { lhs: ExprId(0), rhs: ExprId(1) },
    }]);
}

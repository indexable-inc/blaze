//! Compact the runtime graph in original column order. Reachability follows ownership
//! edges only: a local use cannot resurrect its discarded declaration and a jump does
//! not start a second walk of its enclosing loop.

use blaze_own::Alloc;
use blaze_own::cap::Vec as Column;

use super::Remap;
use crate::error::table_alloc;
use crate::portable::BodyMetadata;
use crate::table_index as index;
use crate::zir::{Guarded, InlineForKind, InlineForSite, PathNs, TypeckBody, push_run};
use crate::{
    AsmPiece, AsmReg, BodyView, CheckError, Expr, ExprId, Limit, List, Malformed, Pat, PatId,
    PathIdx, Stmt, StmtId, StructBase,
};

fn number<I>(rows: &mut [Option<I>], make: fn(u32) -> I) {
    let mut next = 0;
    for row in rows {
        if row.is_some() {
            *row = Some(make(next));
            next += 1;
        }
    }
}

fn reachable<'a>(body: &BodyView<'_>, inline_fors: &[InlineForSite]) -> Result<Guarded<'a, Remap>, CheckError> using alloc: Alloc<'a> {
    // Dense numbering of each retained subset is bounded by its input column.
    index(body.exprs.len())?;
    index(body.pats.len())?;
    index(body.stmts.len())?;
    let mut map = Guarded::new(Remap {
        exprs: Column::new(),
        pats: Column::new(),
        stmts: Column::new(),
        units: Column::new(),
    }, alloc);
    let ids = map.value_mut();
    ids.exprs.try_resize(body.exprs.len(), None).map_err(table_alloc)?;
    ids.pats.try_resize(body.pats.len(), None).map_err(table_alloc)?;
    ids.stmts.try_resize(body.stmts.len(), None).map_err(table_alloc)?;
    let mut exprs = crate::scratch_vec::<ExprId>(alloc);
    let mut pats = crate::scratch_vec::<PatId>(alloc);
    exprs.try_push(body.root).map_err(|r| table_alloc(r.why))?;
    pats.try_extend_from_slice(body.params).map_err(table_alloc)?;
    while let Some(id) = exprs.pop() {
        let slot = ids.exprs.get_mut(id.ix()).ok_or(CheckError::Malformed(Malformed::Expr(id)))?;
        if slot.is_none() {
            *slot = Some(id);
            if body.verification_block(id) {
                ids.units.try_push(id).map_err(|r| table_alloc(r.why))?;
            } else {
                let node = body.expr(id)?;
                // wire_inline_fors replaces sites with blocks. Their placeholder body,
                // pattern and synthetic iterator are reachable only through the site.
                if let Ok(at) = inline_fors.binary_search_by_key(&id, |site| site.expr) {
                    let site = inline_fors.get(at).ok_or(CheckError::Malformed(Malformed::Expr(id)))?;
                    pats.try_push(site.pat).map_err(|r| table_alloc(r.why))?;
                    exprs.try_push(site.iter).map_err(|r| table_alloc(r.why))?;
                    exprs.try_push(site.body).map_err(|r| table_alloc(r.why))?;
                    if let InlineForKind::Zip { lhs, rhs } = site.kind {
                        exprs.try_push(lhs).map_err(|r| table_alloc(r.why))?;
                        exprs.try_push(rhs).map_err(|r| table_alloc(r.why))?;
                    }
                }
                if let Expr::Block { stmts, tail, .. } | Expr::ConstBlock { stmts, tail, .. } = node {
                    for &s in body.stmt_list(stmts)? {
                        let stmt = body.stmt(s)?;
                        // A statement slot can vanish. An expression slot needs a unit node.
                        let skip = match stmt {
                            Stmt::Let { .. } => body.ghost_let(s),
                            Stmt::Expr { expr, .. } => body.verification_block(expr),
                            Stmt::Item => false,
                        };
                        if !skip {
                            *ids.stmts.get_mut(s.ix()).ok_or(CheckError::Malformed(Malformed::Stmt(s)))? = Some(s);
                            match stmt {
                                Stmt::Let { pat, init, else_, .. } => {
                                    pats.try_push(pat).map_err(|r| table_alloc(r.why))?;
                                    exprs.try_extend_from_iter(init).map_err(table_alloc)?;
                                    exprs.try_extend_from_iter(else_).map_err(table_alloc)?;
                                }
                                Stmt::Expr { expr, .. } => exprs.try_push(expr).map_err(|r| table_alloc(r.why))?,
                                Stmt::Item => {}
                            }
                        }
                    }
                    exprs.try_extend_from_iter(tail).map_err(table_alloc)?;
                } else {
                    body.children(node, &mut exprs, alloc)?;
                    if let Expr::Let { pat, .. } = node {
                        pats.try_push(pat).map_err(|r| table_alloc(r.why))?;
                    }
                    if let Expr::Match { arms, .. } = node {
                        for arm in body.arm_list(arms)? {
                            pats.try_push(arm.pat).map_err(|r| table_alloc(r.why))?;
                        }
                    }
                    if let Expr::Closure { params, .. } = node {
                        pats.try_extend_from_slice(body.pat_list(params)?).map_err(table_alloc)?;
                    }
                }
            }
        }
    }
    while let Some(id) = pats.pop() {
        let slot = ids.pats.get_mut(id.ix()).ok_or(CheckError::Malformed(Malformed::Pat(id)))?;
        if slot.is_none() {
            *slot = Some(id);
            match body.pat(id)? {
                Pat::Missing | Pat::Wild | Pat::Lit(_) | Pat::NegLit(_) | Pat::Path(_) | Pat::Regex { .. } => {}
                Pat::Bind { sub, .. } => pats.try_extend_from_iter(sub).map_err(table_alloc)?,
                Pat::Ref { inner, .. } => pats.try_push(inner).map_err(|r| table_alloc(r.why))?,
                Pat::Tuple { elems, .. } | Pat::TupleStruct { elems, .. } | Pat::Or { alts: elems }
                | Pat::Slice { elems, .. } => pats.try_extend_from_slice(body.pat_list(elems)?).map_err(table_alloc)?,
                Pat::Struct { fields, .. } | Pat::Record { fields, .. } => {
                    for field in body.field_pat_list(fields)? {
                        pats.try_push(field.pat).map_err(|r| table_alloc(r.why))?;
                    }
                }
                Pat::Range { lo, hi, .. } => {
                    pats.try_extend_from_iter(lo).map_err(table_alloc)?;
                    pats.try_extend_from_iter(hi).map_err(table_alloc)?;
                }
            }
        }
    }
    ids.units.as_mut_slice().sort_unstable();
    number(ids.exprs.as_mut_slice(), ExprId);
    number(ids.pats.as_mut_slice(), PatId);
    number(ids.stmts.as_mut_slice(), StmtId);
    Ok(map)
}

fn append<T: Copy>(column: &mut Column<T>, rows: &[T]) -> Result<List, CheckError> using alloc: Alloc<'_> {
    let start = index(column.len())?;
    for row in rows {
        column.try_push(row?).map_err(|r| table_alloc(r.why))?;
    }
    Ok(List { start, len: index(column.len())? - start })
}

struct CopyNodes<'b> {
    source: &'b BodyView<'b>,
    original: Option<&'b TypeckBody>,
    ids: &'b Remap,
    paths: &'b mut [Option<PathIdx>],
    out: &'b mut TypeckBody,
}

impl CopyNodes<'_> {
    fn expr(&self, id: ExprId) -> Result<ExprId, CheckError> {
        self.ids.expr(id)?.ok_or(CheckError::Malformed(Malformed::Expr(id)))
    }

    fn pat(&self, id: PatId) -> Result<PatId, CheckError> {
        self.ids.pat(id)?.ok_or(CheckError::Malformed(Malformed::Pat(id)))
    }

    fn expressions(&mut self, list: List) -> Result<List, CheckError> using alloc: Alloc<'_> {
        let start = index(self.out.expr_lists.len())?;
        start.checked_add(list.len).ok_or(CheckError::Limit(Limit::Table))?;
        for &id in self.source.expr_list(list)? {
            let mapped = self.expr(id)?;
            self.out.expr_lists.push(mapped);
        }
        Ok(List { start, len: list.len })
    }

    fn patterns(&mut self, list: List) -> Result<List, CheckError> using alloc: Alloc<'_> {
        let start = index(self.out.pat_lists.len())?;
        start.checked_add(list.len).ok_or(CheckError::Limit(Limit::Table))?;
        for &id in self.source.pat_list(list)? {
            let mapped = self.pat(id)?;
            self.out.pat_lists.push(mapped);
        }
        Ok(List { start, len: list.len })
    }

    fn generic_args(&mut self, list: List) -> Result<List, CheckError> using alloc: Alloc<'_> {
        let types = self.source.type_list(list)?;
        for i in list.range() {
            self.out.type_list_ranges.try_push(self.source.type_list_ranges.get(i).copied().unwrap_or_default()).map_err(|r| table_alloc(r.why))?;
        }
        append(&mut self.out.type_lists, types)
    }

    fn segments(&mut self, list: List) -> Result<List, CheckError> using alloc: Alloc<'_> {
        let start = index(self.out.segments.len())?;
        start.checked_add(list.len).ok_or(CheckError::Limit(Limit::Table))?;
        let segments = self.source.segment_list(list)?;
        for (i, mut segment) in list.range().zip(segments.iter().copied()) {
            segment.generic_args = self.generic_args(segment.generic_args)?;
            self.out.segments.try_push(segment).map_err(|r| table_alloc(r.why))?;
            self.out.segment_ranges.try_push(self.source.segment_ranges.get(i).copied().unwrap_or_default()).map_err(|r| table_alloc(r.why))?;
        }
        Ok(List { start, len: list.len })
    }

    fn path(&mut self, old: PathIdx, ns: PathNs) -> Result<PathIdx, CheckError> using alloc: Alloc<'_> {
        let bad = CheckError::Malformed(Malformed::ExecProjection { owner: self.source.owner });
        if let Some(id) = *self.paths.get(old.ix()).ok_or(bad)? {
            return Ok(id);
        }
        let mut path = self.source.path(old)?;
        if let Some(anchor) = &mut path.anchor {
            if let Some(trait_id) = anchor.trait_ {
                // A qualified path's trait has no anchor of its own.
                if self.source.path(trait_id)?.anchor.is_some() {
                    return Err(bad);
                }
                anchor.trait_ = Some(self.path(trait_id, PathNs::Type)?);
            }
        }
        path.segments = self.segments(path.segments)?;
        let id = PathIdx(index(self.out.paths.len())?);
        *self.paths.get_mut(old.ix()).ok_or(bad)? = Some(id);
        self.out.paths.try_push(path).map_err(|r| table_alloc(r.why))?;
        // Publication retains hygiene for subsequent lookups. AIR-only views have
        // already resolved their paths and carry no source marks.
        if let Some(original) = self.original {
            self.out.path_ns.try_push(*original.path_ns.as_slice().get(old.ix()).ok_or(bad)?).map_err(|r| table_alloc(r.why))?;
            self.out.path_marks.try_push(*original.path_marks.as_slice().get(old.ix()).ok_or(bad)?).map_err(|r| table_alloc(r.why))?;
        } else {
            self.out.path_ns.try_push(ns).map_err(|r| table_alloc(r.why))?;
            self.out.path_marks.try_push(None).map_err(|r| table_alloc(r.why))?;
        }
        Ok(id)
    }

    fn text(&mut self, first: u32, len: u32) -> Result<u32, CheckError> using alloc: Alloc<'_> {
        let start = index(self.out.asm_text.len())?;
        start.checked_add(len).ok_or(CheckError::Limit(Limit::Table))?;
        self.out.asm_text.push_str(self.source.asm_text_at(first, len)?);
        Ok(start)
    }

    fn assembly(&mut self, pieces: &mut List, operands: &mut List, abis: &mut List) -> Result<(), CheckError> using alloc: Alloc<'_> {
        let source = self.source;
        let start = index(self.out.asm_pieces.len())?;
        start.checked_add(pieces.len).ok_or(CheckError::Limit(Limit::Table))?;
        for mut piece in crate::body::slice("asm_pieces", source.asm_pieces, *pieces)?.iter().copied() {
            if let AsmPiece::Text { first, len } = &mut piece {
                *first = self.text(*first, *len)?;
            }
            self.out.asm_pieces.try_push(piece).map_err(|r| table_alloc(r.why))?;
        }
        pieces.start = start;
        let start = index(self.out.asm_operands.len())?;
        start.checked_add(operands.len).ok_or(CheckError::Limit(Limit::Table))?;
        for mut operand in source.asm_operand_list(*operands)?.iter().copied() {
            if let Some(reg) = &mut operand.reg {
                match reg {
                    AsmReg::Class { first, len } | AsmReg::Explicit { first, len } => {
                        *first = self.text(*first, *len)?;
                    }
                }
            }
            operand.expr = self.expr(operand.expr)?;
            operand.out_expr = operand.out_expr.map(|id| self.expr(id)).transpose()?;
            self.out.asm_operands.try_push(operand).map_err(|r| table_alloc(r.why))?;
        }
        operands.start = start;
        let start = index(self.out.asm_clobbers.len())?;
        start.checked_add(abis.len).ok_or(CheckError::Limit(Limit::Table))?;
        for &(first, len) in crate::body::slice("asm_clobbers", source.asm_clobbers, *abis)? {
            let first = self.text(first, len)?;
            self.out.asm_clobbers.try_push((first, len)).map_err(|r| table_alloc(r.why))?;
        }
        abis.start = start;
        Ok(())
    }

    fn copy_expr(&mut self, mut node: Expr) -> Result<Expr, CheckError> using alloc: Alloc<'_> {
        let source = self.source;
        let ids = self.ids;
        match &mut node {
            Expr::Missing | Expr::Lit(_) | Expr::Underscore => {}
            Expr::Local(p) => *p = self.pat(*p)?,
            Expr::Path(path) => *path = self.path(*path, PathNs::Value)?,
            Expr::Paren(x) | Expr::Await(x) | Expr::Do(x) | Expr::Defer(x)
            | Expr::Loop { body: x } | Expr::Continue { target: x } | Expr::Become { value: x }
            | Expr::Field { base: x, .. } | Expr::TupleField { base: x, .. }
            | Expr::Unary { operand: x, .. } | Expr::Ref { operand: x, .. }
            | Expr::RawRef { operand: x, .. } | Expr::OutRef { operand: x }
            | Expr::Cast { operand: x, .. } | Expr::AsyncBlock { body: x, .. } => *x = self.expr(*x)?,
            Expr::Block { stmts, tail, .. } | Expr::ConstBlock { stmts, tail, .. } => {
                let start = index(self.out.stmt_lists.len())?;
                for &id in source.stmt_list(*stmts)? {
                    if let Some(stmt) = ids.stmt(id)? {
                        self.out.stmt_lists.push(stmt);
                    }
                }
                *stmts = List { start, len: index(self.out.stmt_lists.len())? - start };
                *tail = tail.map(|id| self.expr(id)).transpose()?;
            }
            Expr::If { cond, then, else_ } => {
                *cond = self.expr(*cond)?;
                *then = self.expr(*then)?;
                *else_ = else_.map(|id| self.expr(id)).transpose()?;
            }
            Expr::Let { pat, init } => {
                *pat = self.pat(*pat)?;
                *init = self.expr(*init)?;
            }
            Expr::Match { scrutinee, arms } => {
                *scrutinee = self.expr(*scrutinee)?;
                let start = index(self.out.arms.len())?;
                start.checked_add(arms.len).ok_or(CheckError::Limit(Limit::Table))?;
                for mut arm in source.arm_list(*arms)?.iter().copied() {
                    arm.pat = self.pat(arm.pat)?;
                    arm.guard = arm.guard.map(|id| self.expr(id)).transpose()?;
                    arm.body = self.expr(arm.body)?;
                    self.out.arms.try_push(arm).map_err(|r| table_alloc(r.why))?;
                }
                arms.start = start;
            }
            Expr::Break { value, target } => {
                *value = value.map(|id| self.expr(id)).transpose()?;
                *target = self.expr(*target)?;
            }
            Expr::Return { value } => *value = value.map(|id| self.expr(id)).transpose()?,
            Expr::Call { callee, args } => {
                *callee = self.expr(*callee)?;
                *args = self.expressions(*args)?;
            }
            Expr::MethodCall { receiver, generic_args, args, .. } => {
                *receiver = self.expr(*receiver)?;
                *generic_args = self.generic_args(*generic_args)?;
                *args = self.expressions(*args)?;
            }
            Expr::Binary { lhs, rhs, .. } | Expr::Assign { lhs, rhs } | Expr::AssignOp { lhs, rhs, .. }
            | Expr::Index { base: lhs, index: rhs } => {
                *lhs = self.expr(*lhs)?;
                *rhs = self.expr(*rhs)?;
            }
            Expr::Tuple { elems } | Expr::Array { elems } => *elems = self.expressions(*elems)?,
            Expr::Repeat { elem, count, .. } => {
                *elem = self.expr(*elem)?;
                *count = count.map(|id| self.expr(id)).transpose()?;
            }
            Expr::Struct { fields, base, .. } | Expr::Record { fields, base } => {
                let start = index(self.out.field_inits.len())?;
                start.checked_add(fields.len).ok_or(CheckError::Limit(Limit::Table))?;
                for mut field in source.field_init_list(*fields)?.iter().copied() {
                    field.expr = self.expr(field.expr)?;
                    self.out.field_inits.try_push(field).map_err(|r| table_alloc(r.why))?;
                }
                fields.start = start;
                if let StructBase::Expr(id) = base {
                    *id = self.expr(*id)?;
                }
            }
            Expr::Closure { params, param_tys, body, .. } => {
                *params = self.patterns(*params)?;
                *param_tys = append(&mut self.out.opt_types, source.opt_type_list(*param_tys)?)?;
                *body = self.expr(*body)?;
            }
            Expr::FormatArgs { args, uses } => {
                *args = self.expressions(*args)?;
                *uses = append(&mut self.out.fmt_uses, source.fmt_use_list(*uses)?)?;
            }
            Expr::OffsetOf { fields, .. } => *fields = self.segments(*fields)?,
            Expr::Asm { pieces, operands, clobber_abis, .. } => self.assembly(pieces, operands, clobber_abis)?,
        }
        if let Expr::Struct { path, .. } = &mut node {
            *path = self.path(*path, PathNs::Type)?;
        }
        Ok(node)
    }

    fn copy_pat(&mut self, mut node: Pat) -> Result<Pat, CheckError> using alloc: Alloc<'_> {
        match &mut node {
            Pat::Missing | Pat::Wild | Pat::Lit(_) | Pat::NegLit(_) => {}
            Pat::Bind { sub, .. } => *sub = sub.map(|id| self.pat(id)).transpose()?,
            Pat::Ref { inner, .. } => *inner = self.pat(*inner)?,
            Pat::Path(path) => *path = self.path(*path, PathNs::Value)?,
            Pat::Tuple { elems, .. } | Pat::Or { alts: elems } | Pat::Slice { elems, .. } => {
                *elems = self.patterns(*elems)?;
            }
            Pat::TupleStruct { path, elems, .. } => {
                *path = self.path(*path, PathNs::Value)?;
                *elems = self.patterns(*elems)?;
            }
            Pat::Struct { fields, .. } | Pat::Record { fields, .. } => {
                let start = index(self.out.field_pats.len())?;
                start.checked_add(fields.len).ok_or(CheckError::Limit(Limit::Table))?;
                for mut field in self.source.field_pat_list(*fields)?.iter().copied() {
                    field.pat = self.pat(field.pat)?;
                    self.out.field_pats.try_push(field).map_err(|r| table_alloc(r.why))?;
                }
                fields.start = start;
            }
            Pat::Range { lo, hi, .. } => {
                *lo = lo.map(|id| self.pat(id)).transpose()?;
                *hi = hi.map(|id| self.pat(id)).transpose()?;
            }
            Pat::Regex { first, len } => *first = self.text(*first, *len)?,
        }
        if let Pat::Struct { path, .. } = &mut node {
            *path = self.path(*path, PathNs::Type)?;
        }
        Ok(node)
    }

    fn copy_nodes(&mut self) -> Result<(), CheckError> using alloc: Alloc<'_> {
        let body = self.source;
        let ids = self.ids;
        if let Some(original) = self.original {
            // Const gaps carry source ranges, not dense IDs. Erasing a clause cannot
            // turn an unresolved constant into a successful check.
            self.out.const_gaps.try_extend_from_slice(&original.const_gaps).map_err(table_alloc)?;
            for site in original.inline_fors.iter() {
                if let Some(expr) = ids.expr(site.expr)? {
                    let kind = match site.kind {
                        InlineForKind::Single { iter } => InlineForKind::Single { iter: self.expr(iter)? },
                        InlineForKind::Zip { lhs, rhs } => InlineForKind::Zip {
                            lhs: self.expr(lhs)?,
                            rhs: self.expr(rhs)?,
                        },
                        InlineForKind::Variants { .. } | InlineForKind::Fields { .. } => site.kind,
                    };
                    let row = InlineForSite {
                        expr,
                        pat: self.pat(site.pat)?,
                        iter: self.expr(site.iter)?,
                        body: self.expr(site.body)?,
                        kind,
                    };
                    self.out.inline_fors.try_push(row).map_err(|r| table_alloc(r.why))?;
                }
            }
        }
        for &param in body.params {
            let id = self.pat(param)?;
            self.out.params.try_push(id).map_err(|r| table_alloc(r.why))?;
        }
        // Removing nodes in source order cannot introduce more edition runs.
        // Reserve before push_run, whose append is infallible at the call site.
        self.out.expr_editions.try_reserve_exact(body.expr_editions.len()).map_err(table_alloc)?;
        self.out.pat_editions.try_reserve_exact(body.pat_editions.len()).map_err(table_alloc)?;
        for (i, &new) in ids.exprs.iter().enumerate() {
            if let Some(id) = new {
                let old = ExprId(index(i)?);
                let node = if ids.units.binary_search(&old).is_ok() {
                    Expr::Tuple { elems: List::EMPTY }
                } else {
                    self.copy_expr(body.expr(old)?)?
                };
                self.out.exprs.try_push(node).map_err(|r| table_alloc(r.why))?;
                self.out.source_exprs.try_push(body.source_expr(old)).map_err(|r| table_alloc(r.why))?;
                self.out.expr_ranges.try_push(body.expr_range(old)).map_err(|r| table_alloc(r.why))?;
                push_run(&mut self.out.expr_editions, id, body.expr_edition(old), body.edition);
            }
        }
        for (i, &new) in ids.pats.iter().enumerate() {
            if let Some(id) = new {
                let old = PatId(index(i)?);
                let node = self.copy_pat(body.pat(old)?)?;
                self.out.pats.try_push(node).map_err(|r| table_alloc(r.why))?;
                self.out.source_pats.try_push(body.source_pat(old)).map_err(|r| table_alloc(r.why))?;
                self.out.pat_ranges.try_push(body.pat_range(old)).map_err(|r| table_alloc(r.why))?;
                push_run(&mut self.out.pat_editions, id, body.pat_edition(old), body.edition);
            }
        }
        for (i, new) in ids.stmts.iter().enumerate() {
            if new.is_some() {
                let node = match body.stmt(StmtId(index(i)?))? {
                    Stmt::Let { pat, ty, init, else_ } => Stmt::Let {
                        pat: self.pat(pat)?,
                        ty,
                        init: init.map(|id| self.expr(id)).transpose()?,
                        else_: else_.map(|id| self.expr(id)).transpose()?,
                    },
                    Stmt::Expr { expr, semi } => Stmt::Expr { expr: self.expr(expr)?, semi },
                    Stmt::Item => Stmt::Item,
                };
                self.out.stmts.try_push(node).map_err(|r| table_alloc(r.why))?;
            }
        }
        Ok(())
    }
}

fn copy_rows<T: Copy>(
    ids: &Remap,
    source: &[(ExprId, T)],
    dest: &mut Column<(ExprId, T)>,
) -> Result<(), CheckError> using alloc: Alloc<'_> {
    for &(old, value) in source {
        if let Some(id) = ids.operation(old)? {
            dest.try_push((id, value)).map_err(|r| table_alloc(r.why))?;
        }
    }
    Ok(())
}

fn side_columns(body: &BodyView<'_>, ids: &Remap, out: &mut TypeckBody) -> Result<(), CheckError>
using alloc: Alloc<'_> {
    out.coroutine = body.coroutine;
    for (source, dest) in [
        (body.super_lets, &mut out.super_lets),
        (body.region_stmts, &mut out.region_stmts),
        (body.with_stmts, &mut out.with_stmts),
    ] {
        for &old in source {
            if let Some(id) = ids.stmt(old)? {
                dest.try_push(id).map_err(|r| table_alloc(r.why))?;
            }
        }
    }
    for (source, dest) in [
        (body.with_blocks, &mut out.with_blocks),
        (body.unsafe_blocks, &mut out.unsafe_blocks),
        (body.synthetic_matches, &mut out.synthetic_matches),
    ] {
        for &old in source {
            if let Some(id) = ids.operation(old)? {
                dest.try_push(id).map_err(|r| table_alloc(r.why))?;
            }
        }
    }
    for &(old, name) in body.pat_regions {
        if let Some(id) = ids.pat(old)? {
            out.pat_regions.try_push((id, name)).map_err(|r| table_alloc(r.why))?;
        }
    }
    copy_rows(ids, body.method_name_ranges, &mut out.method_name_ranges)?;
    let mut previous = None;
    for &(key, value) in body.call_arg_ints {
        if previous.is_some_and(|old| old > key) {
            return Err(CheckError::Malformed(Malformed::ExecProjection { owner: body.owner }));
        }
        previous = Some(key);
        let mapped = match key.0.checked_sub(crate::body::PAT_INT_BASE) {
            Some(index) => ids.pat(PatId(index))?.map(crate::body::pat_int_key).transpose()?,
            None => ids.operation(key)?,
        };
        if let Some(id) = mapped {
            out.call_arg_ints.try_push((id, value)).map_err(|r| table_alloc(r.why))?;
        }
    }
    copy_rows(ids, body.legacy_args, &mut out.legacy_args)?;
    copy_rows(ids, body.record_expr_schemas, &mut out.record_expr_schemas)?;
    copy_rows(ids, body.loop_marks, &mut out.loop_marks)?;
    copy_rows(ids, body.mut_method_bases, &mut out.mut_method_bases)?;
    copy_rows(ids, body.expr_regions, &mut out.expr_regions)?;
    for &row in body.closure_param_regions {
        if let Some(closure) = ids.operation(row.closure)? {
            out.closure_param_regions.try_push(crate::ClosureParamRegion { closure, ..row }).map_err(|r| table_alloc(r.why))?;
        }
    }
    for row in body.for_indices_loops {
        if let Some(loop_expr) = ids.operation(row.loop_expr)? {
            out.for_indices_loops.try_push(crate::ForIndicesLoop {
                loop_expr,
                pat: ids.pat(row.pat)?.ok_or(CheckError::Malformed(Malformed::Pat(row.pat)))?,
                col_root: ids.pat(row.col_root)?.ok_or(CheckError::Malformed(Malformed::Pat(row.col_root)))?,
            }).map_err(|r| table_alloc(r.why))?;
        }
    }
    Ok(())
}

pub(super) fn compact<'a>(
    body: &BodyView<'_>,
    original: Option<&TypeckBody>,
) -> Result<(Guarded<'a, TypeckBody>, Guarded<'a, Remap>), CheckError> using alloc: Alloc<'a> {
    let inline_fors: &[InlineForSite] = original.map_or(&[], |item| item.inline_fors.as_slice());
    let ids = reachable(body, inline_fors)?;
    let root = ids.expr(body.root)?.ok_or(CheckError::Malformed(Malformed::Expr(body.root)))?;
    let mut out = Guarded::new(TypeckBody::empty(body.owner, body.edition, root), alloc);
    index(body.paths.len())?;
    let mut paths = crate::scratch_vec::<Option<PathIdx>>(alloc);
    paths.try_resize(body.paths.len(), None).map_err(table_alloc)?;
    CopyNodes {
        source: body,
        original,
        ids: &ids,
        paths: paths.as_mut_slice(),
        out: out.value_mut(),
    }.copy_nodes()?;
    side_columns(body, &ids, out.value_mut())?;
    // Only occurrence IDs change. Keep the source table available to verification.
    let types = body.types;
    if types.fn_hazards.is_some() || !types.param_callables.is_empty() || !types.block_hazards.is_empty()
        || !types.callables.is_empty() || !types.is_patterns.is_empty()
    {
        let mut rows = BodyMetadata::new_in(alloc);
        rows.fn_hazards = body.fn_hazards();
        rows.param_callables.try_extend_from_slice(types.param_callables).map_err(table_alloc)?;
        for &(old, hazards) in types.block_hazards {
            if let Some(id) = ids.operation(old)? {
                rows.block_hazards.try_push((id, hazards)).map_err(|r| table_alloc(r.why))?;
            }
        }
        for &(old, contract) in types.callables {
            if let Some(id) = ids.operation(old)? {
                rows.callables.try_push((id, contract)).map_err(|r| table_alloc(r.why))?;
            }
        }
        for &(old, origin) in types.is_patterns {
            if let Some(id) = ids.operation(old)? {
                let scrutinee = ids.expr(origin.scrutinee)?.ok_or(CheckError::Malformed(Malformed::Expr(origin.scrutinee)))?;
                let pat = ids.pat(origin.pat)?.ok_or(CheckError::Malformed(Malformed::Pat(origin.pat)))?;
                let mapped = blaze_zir::body::view::IsPatternExpr { scrutinee, pat, ..origin };
                rows.is_patterns.try_push((id, mapped)).map_err(|r| table_alloc(r.why))?;
            }
        }
        out.projected = Some(blaze_own::Box::try_new_in(rows, alloc).map_err(|r| table_alloc(r.why))?);
    }
    Ok((out, ids))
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
    let hazards = [(root, blaze_zir::UnsafeHazards::Invalid)];
    let mut body = BodyView {
        unsafe_blocks: &[root],
        ghost_lets: &[ghost],
        ghost_blocks: &[slot],
        proof_blocks: &[proof],
        requires: &[clause],
        expr_editions: &[(proof, Edition::E2018), (local, Edition::E2024)],
        ..b.view(ItemKey(1), root)
    };
    let alloc = blaze_own::testing::heap().alloc();
    body.types = body.types.with_hazards(&hazards, None);
    let (result, ids) = with alloc = alloc { crate::tests::success(compact(&body, None)) };
    let copy = crate::tests::success(blaze_own::CloneIn::try_clone_in(&result, alloc));
    let v = copy.view(crate::PTys::EMPTY);
    assert_eq!(v.block_hazards(v.root), Some(blaze_zir::UnsafeHazards::Invalid));
    assert_eq!(body.block_hazards(root), v.block_hazards(v.root));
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
fn compact_remaps_integer_patterns_separately_from_expressions() {
    use crate::{ItemKey, fixture::Bb, tests::success};

    let mut b = Bb::new();
    let _discarded = success(b.int_pat_value(17));
    let kept = success(b.int_pat_value(255));
    let input = b.int_valued(None, 42);
    let value = b.bool();
    let root = b.match_(input, &[(kept, value)]);
    let body = b.view(ItemKey(2), root);
    let alloc = blaze_own::testing::heap().alloc();
    let (result, _) = with alloc = alloc { success(compact(&body, None)) };
    let view = result.view(body.types);
    assert_eq!(view.source_pats, &[kept]);
    assert_eq!(view.call_arg_int(input), Some(42));
    assert_eq!(success(view.pat_int(PatId(0))), Some(255));
    assert_eq!(view.call_arg_ints.len(), 2);
}

#[cfg(test)]
#[test]
fn compact_rejects_expression_key_after_integer_patterns() {
    use crate::{ItemKey, body::PAT_INT_BASE, fixture::Bb, tests::success};

    let mut b = Bb::new();
    for value in 0..3 {
        let _pat = success(b.int_pat_value(value));
    }
    let root = b.int_valued(None, 42);
    let body = BodyView {
        call_arg_ints: &[
            (ExprId(PAT_INT_BASE), 0),
            (ExprId(PAT_INT_BASE + 1), 1),
            (ExprId(PAT_INT_BASE + 2), 2),
            (ExprId(0), 42),
        ],
        ..b.view(ItemKey(2), root)
    };
    let alloc = blaze_own::testing::heap().alloc();
    let result = with alloc = alloc { compact(&body, None) };
    assert!(matches!(result, Err(CheckError::Malformed(Malformed::ExecProjection { owner: ItemKey(2) }))));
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
    let (result, _) = with alloc = alloc { crate::tests::success(compact(&body, None)) };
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
        crate::tests::success(compact(&body, Some(&original)))
    };
    assert_eq!(result.source_exprs.as_slice(), &[lhs, rhs, iter, template, site, root]);
    assert_eq!(result.source_pats.as_slice(), &[pat]);
    assert_eq!(result.inline_fors.as_slice(), &[InlineForSite {
        expr: ExprId(4), pat: PatId(0), iter: ExprId(2), body: ExprId(3),
        kind: InlineForKind::Zip { lhs: ExprId(0), rhs: ExprId(1) },
    }]);
}

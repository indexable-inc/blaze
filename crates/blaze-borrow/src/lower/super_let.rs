//! `super let` in the flow (async plan P11, D-A11): a binding's `StorageDead` (and its drop)
//! goes to the scope the builder drops it in (blaze-build walk/super_let.rs), so the flow
//! checks borrows of it against the scope it really lives in.
//!
//! The library's `pin!` (core/src/pin.rs) is `{ super let mut pinned: PinMacroHelper<_> =
//! PinMacroHelper { value: $value }; .. }`, whose value borrows `pinned` past the block. The
//! rule, as for a temporary of the block's value (the Reference, "Temporary lifetime
//! extension": "The temporary scopes for expressions in `let` statements are sometimes extended
//! to the scope of the block containing the `let` statement"; "Temporary scopes": "the temporary
//! scope of an expression is the smallest scope that contains the expression"):
//! - the block is an extending expression of a `let` initializer (`mark_extended` reached it):
//!   the binding joins the variables of the block holding that `let`, before that `let`'s own
//!   bindings, and dies at that block's end;
//! - otherwise: it joins the temporaries of the innermost temporary scope holding the block (its
//!   statement's, or an edition-2024 tail's) and dies at that scope's end.
//!
//! `super let .. else`, and a `super let` with no temporary scope around its block, are refused
//! by name ([`Form::SuperLet`]).

use core::alloc::Allocator;

use blaze_typeck::{Expr, ExprId, StmtId};

use crate::lower::{Facts, Form, Lower, Refusal};

impl<F: Facts, A: Allocator + Copy, R: crate::lower::one_call::CallRule> Lower<'_, '_, F, A, R> {
    /// `mark_extended` met block `e` as an extending expression of the `let` being lowered:
    /// the drop scope its `super let` bindings join is the one opened after the `let`'s block
    /// (`scope_marks[d]` with `d` the count open now, while that block is the innermost).
    pub(crate) fn note_extending_block(&mut self, e: ExprId) {
        if !self.body.super_lets.is_empty() {
            self.super_ext.insert(e, self.scope_marks.len());
        }
    }

    /// Whether statement `s` was written `super let` (`BodyView::super_lets`, sorted).
    fn is_super_let(&self, s: StmtId) -> bool {
        self.body.super_lets.binary_search_by(|q| q.0.cmp(&s.0)).is_ok()
    }

    /// Record the owning block while scheduling its statements. Each nested flow
    /// visits only its own blocks, even when many closures contain `super let`.
    pub(crate) fn note_super_stmt(&mut self, s: StmtId, block: ExprId) -> Result<(), Refusal> {
        if self.is_super_let(s) {
            if let Some(previous) = self.super_blocks.insert(s.0, block) {
                if previous != block {
                    return self.refuse(Form::Malformed, block);
                }
            }
        }
        Ok(())
    }

    /// A `let`-`else` statement `s` (its `else` block `x`): refused when written `super let`.
    pub(crate) fn super_let_else(&self, s: StmtId, x: ExprId) -> Result<(), Refusal> {
        if self.is_super_let(s) {
            return self.refuse(Form::SuperLet, x);
        }
        Ok(())
    }

    /// After `let` statement `s` bound its pattern (its bindings are `vars[from..]`): when it is
    /// a `super let`, moves them to the scope the module's rule names. Only an initializer
    /// opens a temporary scope of its own.
    pub(crate) fn place_super_let(&mut self, s: StmtId, from: usize, init: Option<ExprId>) -> Result<(), Refusal> {
        if !self.is_super_let(s) {
            return Ok(());
        }
        let e = self.body.root;
        let Some(bindings) = self.vars.get(from..) else {
            return self.refuse(Form::Malformed, e);
        };
        let n = bindings.len();
        if n == 0 {
            return Ok(());
        }
        let Some(&block) = self.super_blocks.get(&s.0) else {
            return self.refuse(Form::Malformed, e);
        };
        // A `super let` in an inline const block's own statements, lowered as that block's flow
        // (const_block.rs, `const_init`): the block is the constant's initializer, an extending
        // expression whose extended scope is `'static` (rustc region.rs `resolve_body`), so its
        // bindings are in no scope, never dropped or ended, as an extended temporary of a
        // constant initializer is (lib.rs `extend_temp`, `STATIC_EXTENDED`).
        if self.const_init && matches!(self.body.exprs.get(block.ix()), Some(Expr::ConstBlock { .. })) {
            self.vars.truncate(from);
            return Ok(());
        }
        match self.super_ext.get(&block).copied() {
            Some(d) => {
                let Some(&m) = self.scope_marks.get(d) else { return self.refuse(Form::Malformed, block) };
                if m > from {
                    return self.refuse(Form::Malformed, block);
                }
                // The parent cannot bind another ordinary local before its
                // child closes. Queue only these bindings, leaving every
                // physical scope boundary and younger binding in place.
                let Some(tail) = self.var_tails.get_mut(d) else { return self.refuse(Form::Malformed, block) };
                let Some(total) = self.var_tail_count.checked_add(n) else { return self.refuse(Form::Bound, block) };
                tail.extend_from_slice(bindings);
                self.var_tail_count = total;
                self.vars.truncate(from);
            }
            None => {
                let k = self.temp_marks.len();
                if k == 0 || (init.is_some() && k < 2) {
                    return self.refuse(Form::SuperLet, block);
                }
                let depth = if init.is_some() {
                    // CloseTemps follows LetInit. Move only the initializer's
                    // mark past the bindings, keeping its temporaries above it.
                    let Some(mark) = self.temp_marks.last_mut() else { return self.refuse(Form::Malformed, block) };
                    let m = crate::index32(*mark);
                    if m > self.temps.len() || self.temps.insertions.last().map_or(false, |x| x.logical >= m) {
                        return self.refuse(Form::Malformed, block);
                    }
                    let Ok(count) = u32::try_from(n) else { return self.refuse(Form::Bound, block) };
                    let Some(next) = mark.checked_add(count) else {
                        return self.refuse(Form::Bound, block);
                    };
                    self.temps.insert_before_temps(k, m, bindings);
                    *mark = next;
                    k - 1
                } else {
                    // The top mark already belongs to the enclosing statement.
                    // Append inside it so CloseTemps ends these bindings too.
                    self.temps.extend_from_slice(bindings);
                    k
                };
                self.vars.truncate(from);
                // Only variable scopes opened inside the destination frame
                // gain these surrounding temporaries (one or two depths).
                if self.temp_growth.len() <= k {
                    self.temp_growth.resize(k + 1, 0);
                }
                for d in depth..=k {
                    let Some(next) = self.temp_growth[d].checked_add(n) else { return self.refuse(Form::Bound, block) };
                    self.temp_growth[d] = next;
                }
            }
        }
        Ok(())
    }
}

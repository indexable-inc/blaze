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
    /// a `super let`, moves them to the scope the module's rule names; `e` is where a refusal
    /// points.
    pub(crate) fn place_super_let(&mut self, s: StmtId, from: usize, e: ExprId) -> Result<(), Refusal> {
        if !self.is_super_let(s) {
            return Ok(());
        }
        if from > self.vars.len() {
            return self.refuse(Form::Malformed, e);
        }
        let n = self.vars.len() - from;
        if n == 0 {
            return Ok(());
        }
        let Ok(count) = u32::try_from(n) else {
            return self.refuse(Form::Bound, e);
        };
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
                let m = m as usize;
                if m > from {
                    return self.refuse(Form::Malformed, block);
                }
                // vars[from..from + n] to vars[m..m + n]; every scope opened from `d` on starts
                // `n` later.
                self.vars.as_mut_slice()[m..].rotate_right(n);
                for x in self.scope_marks.iter_mut().skip(d) {
                    let Some(next) = x.checked_add(count) else {
                        return self.refuse(Form::Bound, block);
                    };
                    *x = next;
                }
            }
            None => {
                // The innermost temporary scope is the `super let` statement's own (its
                // `CloseTemps` follows `LetInit`); the one under it holds the block.
                let k = self.temp_marks.len();
                if k < 2 {
                    return self.refuse(Form::SuperLet, block);
                }
                let m = self.temp_marks[k - 1] as usize;
                if m > self.temps.locals.len() {
                    return self.refuse(Form::Malformed, block);
                }
                self.temps.extend_from_slice(&self.vars.as_slice()[from..]);
                self.vars.truncate(from);
                self.temps.locals.as_mut_slice()[m..].rotate_right(n);
                self.temps.reindex(m);
                let Some(next) = self.temp_marks[k - 1].checked_add(count) else {
                    return self.refuse(Form::Bound, block);
                };
                self.temp_marks[k - 1] = next;
                // A variable scope opened inside temporary scope `k - 2` (the block's, so after
                // its temporaries so far) has these `n` around it too (`Lower::scope_temps`).
                for x in self.scope_temps.iter_mut() {
                    if x.1 as usize > k - 2 {
                        let Some(next) = x.0.checked_add(count) else {
                            return self.refuse(Form::Bound, block);
                        };
                        x.0 = next;
                    }
                }
            }
        }
        Ok(())
    }
}

//! An inline `const { .. }` block in a body's flow. The Reference, "Const blocks": "A const
//! block is a variant of a block expression whose body evaluates at compile-time instead of at
//! runtime." The owner's flow takes the block's value as a constant (`eval`'s
//! `Val { at: At::Const }`) and lowers nothing inside it, so whatever the block's own code could
//! get wrong (a move out of a borrow, a conflicting borrow of one of its locals) no flow checks.
//! rustc borrow-checks an inline const as a body of its own; until blaze lowers one as a nested
//! flow (as a closure's, borrows_nested.rs `nested_inner_first`), a block is taken only when
//! nothing in it can make a move or borrow finding, and refused by what it holds otherwise
//! (`Form::ConstBlockUnchecked`), never taken unchecked.
//!
//! What can make no finding: literals, paths, calls, constructors and operators over
//! temporaries (each value used once, nothing named, nothing borrowed but a temporary that a
//! call or a comparison takes for its own duration), `if` over such conditions, nested blocks
//! of expression statements, and a closure that captures nothing and put no requirement on its
//! maker (its body is checked as its own flow, `nested_inner_first` lists it; its value is a
//! constant here, never made, so a capture or a requirement would go unchecked). std's
//! `thread_local!` (`LocalKey::new(const { if needs_drop::<T>() { |init| .. } else { |init| ..
//! } })`), `[const { AtomicUsize::new(0) }; N]` and `const { Cell::new(false) }` are all such.
//! A binding, a use of one, a borrow, a deref, a field (it may read through an autoderef), a
//! method call (its receiver autoref'd), a write or control flow is refused by name.

use blaze_own::Vec;
use blaze_typeck::{Expr, ExprId, Stmt as TStmt, UnOp};
use core::alloc::Allocator;

use crate::{ClosureRefused, ConstHolds, Facts, Form, Lower, Refusal};

impl<F: Facts, A: Allocator + Copy, R: crate::one_call::CallRule> Lower<'_, '_, F, A, R> {
    /// Whether inline const block `block` holds only what can make no move or borrow finding
    /// (module doc): `Ok` to take its value as a constant, else the refusal naming what it
    /// holds, at that expression. A bounded walk: each expression once, the body's count.
    pub(crate) fn const_block_checked(&self, block: ExprId) -> Result<(), Refusal> {
        let held = |holds| Form::ConstBlockUnchecked { holds };
        let bound = self.body.exprs.len() + 1;
        let mut stack: Vec<ExprId, A> = Vec::new_in(self.alloc);
        stack.push(block);
        let mut steps = 0usize;
        while let Some(cur) = stack.pop() {
            steps += 1;
            if steps > bound {
                return self.refuse(Form::Bound, block);
            }
            let list = |l: blaze_typeck::List| match self.body.expr_lists.get(l.range()) {
                Some(es) => Ok(es),
                None => self.refuse(Form::Malformed, cur),
            };
            match self.expr(cur)? {
                Expr::Lit(_) | Expr::Path(_) | Expr::OffsetOf { .. } => {}
                Expr::Paren(inner) => stack.push(inner),
                Expr::Block { stmts, tail, .. } | Expr::ConstBlock { stmts, tail, .. } => {
                    let Some(ss) = self.body.stmt_lists.get(stmts.range()) else {
                        return self.refuse(Form::Malformed, cur);
                    };
                    for &s in ss {
                        match self.body.stmts.get(s.ix()) {
                            Some(&TStmt::Expr { expr, .. }) => stack.push(expr),
                            Some(TStmt::Item) => {}
                            Some(TStmt::Let { .. }) => return self.refuse(held(ConstHolds::Binding), cur),
                            None => return self.refuse(Form::Malformed, cur),
                        }
                    }
                    if let Some(t) = tail {
                        stack.push(t);
                    }
                }
                Expr::If { cond, then, else_ } => {
                    stack.push(cond);
                    stack.push(then);
                    if let Some(x) = else_ {
                        stack.push(x);
                    }
                }
                Expr::Call { callee, args } => {
                    stack.push(callee);
                    stack.extend_from_slice(list(args)?);
                }
                Expr::Tuple { elems } | Expr::Array { elems } | Expr::FormatArgs { args: elems, .. } => {
                    stack.extend_from_slice(list(elems)?);
                }
                Expr::Repeat { elem, count, .. } => {
                    stack.push(elem);
                    if let Some(c) = count {
                        stack.push(c);
                    }
                }
                Expr::Struct { fields, base, .. } | Expr::Record { fields, base } => {
                    let Some(fs) = self.body.field_inits.get(fields.range()) else {
                        return self.refuse(Form::Malformed, cur);
                    };
                    for f in fs {
                        stack.push(f.expr);
                    }
                    if let Some(b) = base.expr() {
                        stack.push(b);
                    }
                }
                Expr::Unary { op: UnOp::Deref, .. } => return self.refuse(held(ConstHolds::Borrow), cur),
                Expr::Unary { operand, .. } | Expr::Cast { operand, .. } => stack.push(operand),
                Expr::Binary { lhs, rhs, .. } => {
                    stack.push(lhs);
                    stack.push(rhs);
                }
                Expr::Closure { is_async: true, .. } => return self.refuse(Form::AsyncClosure, cur),
                Expr::Closure { .. } => self.const_block_closure(cur)?,
                Expr::Let { .. } | Expr::Match { .. } => return self.refuse(held(ConstHolds::Binding), cur),
                Expr::Local(_) => return self.refuse(held(ConstHolds::Local), cur),
                Expr::Ref { .. }
                | Expr::RawRef { .. }
                | Expr::Index { .. }
                | Expr::MethodCall { .. }
                | Expr::Field { .. }
                | Expr::TupleField { .. } => return self.refuse(held(ConstHolds::Borrow), cur),
                Expr::Assign { .. } | Expr::AssignOp { .. } => return self.refuse(held(ConstHolds::Write), cur),
                Expr::Loop { .. } | Expr::Break { .. } | Expr::Continue { .. } | Expr::Return { .. } | Expr::Become { .. } => {
                    return self.refuse(held(ConstHolds::Control), cur);
                }
                Expr::Await(_) | Expr::AsyncBlock { .. } | Expr::Asm { .. } | Expr::Underscore | Expr::Missing => {
                    return self.refuse(held(ConstHolds::Other), cur);
                }
            }
        }
        Ok(())
    }

    /// A closure inside an inline const block: its body is checked as its own flow only when
    /// the caller checks closure bodies (`Facts::closure_bodies_checked`); its value is never
    /// made (the block is a constant), so it is taken only when it captures nothing and its own
    /// check required nothing of its maker (`Facts::closure_requirements`, filled before this
    /// flow: borrows.rs `borrows_of` checks every closure first).
    fn const_block_closure(&self, c: ExprId) -> Result<(), Refusal> {
        if !self.facts.closure_bodies_checked() {
            return self.refuse(Form::Closure { why: ClosureRefused::BodiesUnchecked }, c);
        }
        let captures = self.ck.env_fields_by::<blaze_typeck::Places>(c).next().is_some();
        if captures || !self.facts.closure_requirements(c).is_empty() {
            return self.refuse(Form::Closure { why: ClosureRefused::InConstBlock { captures } }, c);
        }
        Ok(())
    }
}

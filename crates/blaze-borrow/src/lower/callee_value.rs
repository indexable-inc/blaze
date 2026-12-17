//! A call through a value of a closure type (`PNode::Closure`): `c()`, `c(x)`, `(&c)(x)`.
//!
//! The use of the closure value itself is made by `call_done` (a shared borrow for `Fn`, a
//! mutable one for `FnMut`, a move for `FnOnce`: the Reference, "Closure types", "Call traits
//! and coercions"), so calling an `FnMut` closure while a capture's loan is held conflicts, and
//! calling an `FnOnce` twice is a use after move (E0382).
//!
//! Checked slot-grain closures prove the body's capture requirements at the closure
//! expression. Calls relate arguments and results only to signature slots. Without those
//! requirements, the conservative relation also equates every capture with every result
//! position, including the invariant inner regions of a result such as `&mut Vec<&'c u8>`.
//!
//! The control `Plant::ClosureCallUnrelated` relates nothing: `let r = c(); drop(s); r` with
//! `c = || &s` is then accepted (callee_value_tests.rs).

use blaze_flow::flow::Place;
use blaze_typeck::{ExprId, PNode};
use core::alloc::Allocator;

use crate::lower::{At, Facts, Form, Lower, Plant, Refusal, Val};

impl<F: Facts, A: Allocator + Copy, R: crate::lower::one_call::CallRule> Lower<'_, '_, F, A, R> {
    /// When the callee `vs[0]` is a closure value (or a reference to one, as `call_done` leaves
    /// an `Fn`/`FnMut` callee): relates the value's positions with `dest`'s (the module doc)
    /// and answers `true`; any other callee answers `false`, untouched.
    pub(crate) fn call_of_closure_value(&mut self, e: ExprId, vs: &[Val], dest: Place) -> Result<bool, Refusal> {
        let Some((&c, args)) = vs.split_first() else { return self.refuse(Form::Malformed, e) };
        // How many leading positions of the callee's place are references to the closure (the
        // borrow `call_done` made, or a `&c` written), not the closure's own.
        let mut skip = u32::from(c.ty.wrap.is_some());
        let mut t = c.ty.ty;
        if c.ty.wrap.is_none() {
            if let PNode::Ref(_, inner) = self.node(t, e)? {
                skip = 1;
                t = inner;
            }
        }
        if !matches!(self.node(t, e)?, PNode::Closure { .. }) {
            return Ok(false);
        }
        let At::Place(cp) = c.at else { return self.refuse(Form::Malformed, e) };
        if self.plant == Plant::ClosureCallUnrelated {
            return Ok(true);
        }
        let (ci, di) = (self.info(cp), self.info(dest));
        if ci.len < skip {
            return self.refuse(Form::Malformed, e);
        }
        let facts: &F = self.facts;
        if !<R::Grain as crate::lower::grain::Grain>::SLOTS || !facts.closure_bodies_checked() {
            // More than one position on either side makes the conservative relation
            // stricter than the signature by equating positions on that side.
            let held = ci.len - skip;
            if held > 0 && di.len > 0 {
                if held > 1 || di.len > 1 {
                    self.coarse_step(Form::Unified { why: crate::lower::Unified::ClosureValueCall }, e);
                }
                let (Some(ce), Some(de)) = (ci.start.checked_add(ci.len), di.start.checked_add(di.len)) else {
                    return self.refuse(Form::Bound, e);
                };
                let (Ok(c_start), Ok(c_end), Ok(d_start), Ok(d_end)) = (
                    usize::try_from(ce - held), usize::try_from(ce), usize::try_from(di.start), usize::try_from(de),
                ) else { return self.refuse(Form::Bound, e) };
                let (Some(captures), Some(results)) = (self.origs.get(c_start..c_end), self.origs.get(d_start..d_end)) else {
                    return self.refuse(Form::Malformed, e);
                };
                // Bidirectional subset makes one equivalence class. The first
                // capture connects all remaining slots at this same point.
                let Some((&first, rest)) = captures.split_first() else { return self.refuse(Form::Malformed, e) };
                for &other in rest.iter().chain(results.iter()) {
                    self.b.subset(first, other);
                    self.b.subset(other, first);
                }
            }
        }
        self.closure_call_sig(t, cp, skip, args, dest, e)?;
        Ok(true)
    }
}

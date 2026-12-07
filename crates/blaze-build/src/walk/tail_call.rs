//! Explicit tail calls (`become <call_expr>`, RFC 3407): evaluates the callee and arguments,
//! runs all active scope drops BEFORE transferring control, reuses incoming caller-owned
//! `Pass::Ref` parameter buffers for outgoing `Pass::Ref` arguments (e.g. `evm2::interpreter::dispatch`'s
//! `RawStack<'_>`), and emits real `Op::TailCall` / `Op::TailCallIndirect` for O(1) stack execution.
//!
//! A `become` that cannot be a real tail call is refused by name ([`BuildError::Become`] with a
//! [`BecomeRefusal`]), never built as a call and a return: that would drop the caller's locals
//! after the callee runs and grow the stack on every recursive `become`.
//!
//! Taken as tail calls: a direct fn item (not a tuple constructor, not an intrinsic, not
//! dispatched through a vtable), a fn pointer, and a method resolved to an instance (not
//! through a vtable), a `"rust-call"` callee with its tuple spread, outside a coroutine, with
//! no adjustment on the operand or the call, within 16 parentheses; then the ABI must let the
//! callee reuse the caller's frame (no C-variadic callee, no argument in stack memory, no
//! `byval` parameter, the same return lowering and hidden result pointer, a caller buffer for
//! every by-reference argument). Whether every argument fits the target's argument registers
//! is the emitter's check, made for the target the code is emitted for (`emit_tail_call`).
//! blaze-body-lower and
//! blaze-body-build refuse the same shapes and ABI reasons, except two the body path takes
//! (RFC 3407 allows both): an intrinsic, which it builds in place and returns (no frame is
//! grown), and a method through a vtable, tail-called through the slot's loaded pointer. The
//! walk keeps [`BecomeRefusal::Intrinsic`] and [`BecomeRefusal::DynMethod`]: its intrinsic and
//! vtable-call paths (walk.rs `intrinsic`, `dyn_call`) end in a value or an ordinary call, and
//! taking either would mean a second copy of them; the walk is the old side of the switch.

use core::alloc::Allocator;

use blaze_lir::builder::Variadic;
use blaze_lir::func::{Conv, Ext, RefKind, SlotId};
use blaze_lir::{Flags, Ty, Value};
use blaze_own::Vec;
use blaze_typeck::{CtorKind, Def, Expr, ExprId, PNode};

use super::{Callee, Pass, Repr, Task, V, Walk, malformed, pointer_abi, unsupported};
use crate::{Abi, BecomeRefusal, BuildError, Instance};

/// Most parentheses `become` looks through for its call.
const MOST_BECOME_PARENS: u32 = 16;

impl<A: Allocator + Copy> Walk<'_, '_, '_, '_, A> {
    /// Evaluates `become value` (RFC 3407 explicit tail call): schedules `Task::BecomeCall` for
    /// the shapes the module doc lists, and refuses every other by name at `value`.
    pub(super) fn eval_become(&mut self, value: ExprId) -> Result<(), BuildError> {
        let refuse = |why| Err(BuildError::Become { expr: value, why });
        if self.co.is_some() {
            return refuse(BecomeRefusal::Coroutine);
        }
        let mut call_e = value;
        let mut parens = 0u32;
        while let Expr::Paren(inner) = self.expr(call_e)? {
            if parens == MOST_BECOME_PARENS {
                return refuse(BecomeRefusal::Parens);
            }
            parens += 1;
            call_e = inner;
        }
        if !self.adjust_rows(value).is_empty() || !self.adjust_rows(call_e).is_empty() {
            return refuse(BecomeRefusal::Adjusted);
        }
        match self.expr(call_e)? {
            Expr::Call { callee, args } => {
                let list = self.body.expr_lists.get(args.range()).ok_or(malformed("a call's arguments past `expr_lists`"))?;
                let t = self.adjusted_ty(callee)?;
                match self.node_at(callee, t)? {
                    PNode::FnPtr(..) => {
                        with alloc = self.cap_alloc {
                            self.work.0.push(Task::BecomeCall(call_e));
                        }
                        for &a in list.iter().rev() {
                            if let Repr::Agg(_) = self.adjusted_repr(a)? {
                                with alloc = self.cap_alloc {
                                    self.work.0.push(Task::ArgCopy(a));
                                }
                            }
                            with alloc = self.cap_alloc {
                                self.work.0.push(Task::Eval(a));
                            }
                        }
                        with alloc = self.cap_alloc {
                            self.work.0.push(Task::Eval(callee));
                        }
                        Ok(())
                    }
                    PNode::FnDef(item, fn_args) => {
                        if matches!(self.expr_def(callee), Some(Def::Ctor { kind: CtorKind::Tuple, .. })) {
                            return refuse(BecomeRefusal::Ctor);
                        }
                        if self.adts.intrinsic(item).is_some() {
                            return refuse(BecomeRefusal::Intrinsic);
                        }
                        if self.dyn_slot(call_e, Instance { item, args: fn_args })?.is_some() {
                            return refuse(BecomeRefusal::DynMethod);
                        }
                        let listed = self.legacy_listed(callee, item, list.len())?;
                        with alloc = self.cap_alloc {
                            self.work.0.push(Task::BecomeCall(call_e));
                        }
                        for (k, &a) in list.iter().enumerate().rev() {
                            if listed.iter().any(|&x| usize::try_from(x).ok() == Some(k)) {
                                continue;
                            }
                            if let Repr::Agg(_) = self.adjusted_repr(a)? {
                                with alloc = self.cap_alloc {
                                    self.work.0.push(Task::ArgCopy(a));
                                }
                            }
                            with alloc = self.cap_alloc {
                                self.work.0.push(Task::Eval(a));
                            }
                        }
                        with alloc = self.cap_alloc {
                            self.work.0.push(Task::Discard);
                            self.work.0.push(Task::Eval(callee));
                        }
                        Ok(())
                    }
                    _ => refuse(BecomeRefusal::CalleeNotFn),
                }
            }
            Expr::MethodCall { receiver, args, .. } => {
                let instance = self.method_callee(call_e)?;
                if self.dyn_slot(call_e, instance)?.is_some() {
                    return refuse(BecomeRefusal::DynMethod);
                }
                let list = self.body.expr_lists.get(args.range()).ok_or(malformed("a call's arguments past `expr_lists`"))?;
                with alloc = self.cap_alloc {
                    self.work.0.push(Task::BecomeCall(call_e));
                }
                for &a in list.iter().rev() {
                    if let Repr::Agg(_) = self.adjusted_repr(a)? {
                        with alloc = self.cap_alloc {
                            self.work.0.push(Task::ArgCopy(a));
                        }
                    }
                    with alloc = self.cap_alloc {
                        self.work.0.push(Task::Eval(a));
                    }
                }
                if let Repr::Agg(_) = self.adjusted_repr(receiver)? {
                    with alloc = self.cap_alloc {
                        self.work.0.push(Task::ArgCopy(receiver));
                    }
                }
                with alloc = self.cap_alloc {
                    self.work.0.push(Task::Eval(receiver));
                }
                Ok(())
            }
            _ => refuse(BecomeRefusal::NotACall),
        }
    }

    /// Completes `Task::BecomeCall(e)` by resolving the callee and arguments and emitting a real
    /// `Op::TailCall` / `Op::TailCallIndirect`, or refusing by name ([`Self::emit_tail_call`]).
    pub(super) fn become_call(&mut self, e: ExprId) -> Result<(), BuildError> {
        let mut list = crate::guarded::guard(blaze_own::cap::Vec::new(), self.cap_alloc);
        let (is_ptr, abi, instance_opt, declared) = match self.expr(e)? {
            Expr::Call { callee, args } => {
                let written = self.body.expr_lists.get(args.range()).ok_or(malformed("a call's arguments past `expr_lists`"))?;
                let t = self.adjusted_ty(callee)?;
                match self.node_at(callee, t)? {
                    PNode::FnDef(item, fn_args) => {
                        let listed = self.legacy_listed(callee, item, written.len())?;
                        for (k, &a) in written.iter().enumerate() {
                            if !listed.iter().any(|&x| usize::try_from(x).ok() == Some(k)) {
                                with alloc = self.cap_alloc {
                                    list.0.push(a);
                                }
                            }
                        }
                        let instance = Instance { item, args: fn_args };
                        let abi = self.adts.abi(item).ok_or(BuildError::NoAbi { item })?;
                        let declared = self.adts.c_variadic(item).and_then(|d| usize::try_from(d).ok());
                        if declared.is_some() {
                            Self::c_variadic_abi(e, abi, self.adts.nounwind(item))?;
                        }
                        (false, abi, Some(instance), declared)
                    }
                    PNode::FnPtr(sig_list, header) => {
                        let abi = pointer_abi(header.abi)
                            .ok_or_else(|| unsupported(e, "a fn pointer outside the Rust, rust-call and C-family calling conventions"))?;
                        for &a in written {
                            with alloc = self.cap_alloc {
                                list.0.push(a);
                            }
                        }
                        let declared = if header.c_variadic {
                            let len = self.ground.view().list(sig_list).map_err(|_| malformed("a fn pointer past the ground table"))?.len();
                            Some(len.saturating_sub(1))
                        } else {
                            None
                        };
                        (true, abi, None, declared)
                    }
                    _ => return Err(malformed("a `become` call task on an unexpected callee")),
                }
            }
            Expr::MethodCall { receiver, args, .. } => {
                with alloc = self.cap_alloc {
                    list.0.push(receiver);
                }
                let args_slice = self.body.expr_lists.get(args.range()).ok_or(malformed("a call's arguments past `expr_lists`"))?;
                for &a in args_slice {
                    with alloc = self.cap_alloc {
                        list.0.push(a);
                    }
                }
                let instance = self.method_callee(e)?;
                let item = instance.item;
                let abi = self.adts.abi(item).ok_or(BuildError::NoAbi { item })?;
                let declared = self.adts.c_variadic(item).and_then(|d| usize::try_from(d).ok());
                if declared.is_some() {
                    Self::c_variadic_abi(e, abi, self.adts.nounwind(item))?;
                }
                (false, abi, Some(instance), declared)
            }
            _ => return Err(malformed("a `become` call task on another expression")),
        };

        let item_opt = instance_opt.map(|i| i.item);
        let n = list.0.len();
        let (mut reprs, mut passes) = with alloc = self.cap_alloc {
            (
                super::guard(super::CapVec::with_capacity(n + 1), self.cap_alloc),
                super::guard(super::CapVec::with_capacity(n + 1), self.cap_alloc),
            )
        };
        for (k, &a) in list.0.iter().enumerate() {
            let t = self.adjusted_ty(a)?;
            let g = self.ground_ty(t).map_err(|error| Self::ty_err(a, error))?;
            let repr = self.repr_at(a, t)?;
            let pass = match declared {
                Some(d) if k >= d => self.unnamed_c_pass(a, g, repr)?,
                _ => self.pass(g, repr, abi, item_opt)?,
            };
            with alloc = self.cap_alloc {
                reprs.0.push(repr);
                passes.0.push(pass);
            }
        }
        // A "rust-call" callee written with its tuple whole (`become f(a, (b, c))`, a fn item, a
        // method or a pointer): its fields are the arguments, as on every call (walk.rs
        // `spread_tuple`, the one home), before a `#[track_caller]` location is appended.
        if abi == Abi::RustCall {
            self.spread_tuple(&mut reprs.0, &mut passes.0)?;
        }
        let ty = self.expr_ty(e)?;
        let g = self.ground_ty(ty).map_err(|error| Self::ty_err(e, error))?;
        let rrepr = self.repr_at(e, ty)?;
        let rpass = self.pass(g, rrepr, abi, item_opt)?;

        let lir_callee = if is_ptr {
            let at = self.vals.0.len().checked_sub(reprs.0.len() + 1).ok_or(malformed("a call's pointer missing from the value stack (a build bug)"))?;
            let p = self.remove_val(at);
            let p = self.scalar(p, Ty::PTR)?;
            Callee::Pointer(p)
        } else {
            let instance = instance_opt.ok_or(malformed("a direct `become` call without an instance"))?;
            let loc = self.caller_arg(Some(e), instance)?;
            let place = self.ref_place(instance);
            let reference = self.b.reference(RefKind::Func, place);
            if let Some(loc) = loc {
                if declared.is_some() {
                    return Err(malformed("a C-variadic fn that is `#[track_caller]` (E0737)"));
                }
                with alloc = self.cap_alloc {
                    reprs.0.push(Repr::Ptr);
                    passes.0.push(Pass::Scalar { ty: Ty::PTR, ext: Ext::None, agg: false });
                }
                self.push_val(V::Scalar(loc), None);
            }
            Callee::Direct(reference)
        };

        self.emit_tail_call(e, lir_callee, &reprs.0, &passes.0, declared, rpass)
    }

    /// Emits `Op::TailCall` / `Op::TailCallIndirect`, or refuses `become` call `e` by the first
    /// ABI reason the callee cannot reuse the caller's frame ([`BecomeRefusal`]).
    fn emit_tail_call(
        &mut self,
        e: ExprId,
        callee: Callee,
        reprs: &[Repr],
        passes: &[Pass],
        declared: Option<usize>,
        rpass: Pass,
    ) -> Result<(), BuildError> {
        let refuse = |why| Err(BuildError::Become { expr: e, why });
        if declared.is_some() {
            return refuse(BecomeRefusal::CVariadic);
        }
        if self.co.is_some() {
            return refuse(BecomeRefusal::Coroutine);
        }
        crate::abi::check_c_hfa_args(passes).map_err(|why| BuildError::CAbi { item: None, why })?;
        let (params, rets) = self.sig_of(passes, rpass);
        let (_, own_rets) = self.sig_of(&[], self.ret_pass);
        if rets.0.as_slice() != own_rets.0.as_slice() {
            return refuse(BecomeRefusal::ReturnDiffers);
        }
        let need_sret = matches!(rpass, Pass::Ref | Pass::Memory { .. });
        let have_sret = matches!(self.ret_pass, Pass::Ref | Pass::Memory { .. }) && self.sret.is_some();
        if need_sret != have_sret {
            return refuse(BecomeRefusal::SretDiffers);
        }
        if let (
            Pass::Memory { size: need_sz, align: need_al },
            Pass::Memory { size: have_sz, align: have_al },
        ) = (rpass, self.ret_pass)
            && (need_sz > have_sz || need_al > have_al)
        {
            return refuse(BecomeRefusal::SretDiffers);
        }

        // Whether the arguments fit the target's argument registers (or caller's incoming stacked
        // argument frame) is the target emitter's check (`blaze-emit pass.rs::tail_call`;
        // `opt/x86_64.rs::check_x64_sig`): this LIR is target-neutral.
        //
        // Match every outgoing indirect (`Pass::Ref` or C `Pass::Memory` / `byval`) argument
        // against caller-owned incoming indirect parameter buffers (`self.ref_params`):
        // 1. Prefer direct zero-copy forwarding when an argument already lives at an unused
        //    incoming buffer of sufficient size and alignment.
        // 2. Match remaining indirect arguments in descending `(size, align)` order with best-fit
        //    so reordered or swapped aggregates (`become f(b, a)`) always find a valid assignment.
        let n = reprs.len();
        let base = self.vals.0.len().checked_sub(n).ok_or(malformed("a `become` call's arguments missing from the value stack (a build bug)"))?;
        let mut ref_match: Vec<Option<Value>, A> = Vec::with_capacity_in(n, self.alloc);
        ref_match.resize(n, None);
        let mut used = with alloc = self.cap_alloc {
            crate::guarded::guard(blaze_own::cap::Vec::with_capacity(self.ref_params.0.len()), self.cap_alloc)
        };
        with alloc = self.cap_alloc {
            used.0.resize(self.ref_params.0.len(), false);
        }
        let mut pending = crate::guarded::guard(blaze_own::cap::Vec::new(), self.cap_alloc);

        for (i, (&p, &repr)) in passes.iter().zip(reprs.iter()).enumerate() {
            let (need_size, need_align, is_mem) = match p {
                Pass::Ref => {
                    let (sz, al) = self.size_align(repr);
                    (sz, al, false)
                }
                Pass::Memory { size, align } => (size, align, true),
                _ => continue,
            };
            // Fast path: direct forwarding of an incoming caller buffer at offset 0.
            let mut matched_self = false;
            if let Some(&V::Place(src_ptr, 0)) = self.vals.0.get(base + i) {
                for (used_slot, &(ptr, in_size, in_align)) in used.0.iter_mut().zip(self.ref_params.0.iter()) {
                    if !*used_slot && ptr == src_ptr && in_size >= need_size && in_align >= need_align {
                        *used_slot = true;
                        ref_match[i] = Some(ptr);
                        matched_self = true;
                        break;
                    }
                }
            }
            if !matched_self {
                with alloc = self.cap_alloc {
                    pending.0.push((i, need_size, need_align, is_mem));
                }
            }
        }
        // Sort remaining indirect args by descending `(need_size, need_align)` and pick best-fit.
        pending.0.sort_unstable_by(|a, b| (b.1, b.2).cmp(&(a.1, a.2)));
        for &(i, need_size, need_align, is_mem) in pending.0.iter() {
            let mut best: Option<(usize, Value, u32, u8)> = None;
            for (slot_idx, (&is_used, &(ptr, in_size, in_align))) in used.0.iter().zip(self.ref_params.0.iter()).enumerate() {
                if !is_used && in_size >= need_size && in_align >= need_align {
                    let better = match best {
                        None => true,
                        Some((_, _, best_sz, best_al)) => (in_size, in_align) < (best_sz, best_al),
                    };
                    if better {
                        best = Some((slot_idx, ptr, in_size, in_align));
                    }
                }
            }
            let Some((slot_idx, ptr, _, _)) = best else {
                return refuse(if is_mem { BecomeRefusal::MemoryArg } else { BecomeRefusal::RefArgUnmatched });
            };
            used.0[slot_idx] = true;
            ref_match[i] = Some(ptr);
        }

        let mut values = with alloc = self.cap_alloc {
            crate::guarded::guard(blaze_own::cap::Vec::with_capacity(params.0.len()), self.cap_alloc)
        };
        if matches!(rpass, Pass::Ref | Pass::Memory { .. }) {
            let sret = self.sret.ok_or(malformed("an aggregate `become` result without its pointer"))?;
            with alloc = self.cap_alloc {
                values.0.push(sret);
            }
        }
        let mut arg_temps: Vec<SlotId, A> = Vec::new_in(self.alloc);
        let mut ref_copies: Vec<(Repr, (Value, i32), Value), A> = Vec::new_in(self.alloc);
        for i in 0..n {
            let v = *self.vals.0.get(base + i).ok_or(malformed("a `become` argument value missing"))?;
            let &pass = passes.get(i).ok_or(malformed("a `become` argument pass missing"))?;
            let &repr = reprs.get(i).ok_or(malformed("a `become` argument repr missing"))?;
            if matches!(pass, Pass::Ref | Pass::Memory { .. }) {
                let dst_ptr = ref_match
                    .get(i)
                    .copied()
                    .flatten()
                    .ok_or(malformed("an indirect tail-call arg without a matched buffer"))?;
                let mut src = self.place(v, repr)?;
                if src == (dst_ptr, 0) {
                    // Zero-copy direct forwarding: argument already lives in its target buffer.
                    with alloc = self.cap_alloc {
                        values.0.push(dst_ptr);
                    }
                    continue;
                }
                if self.ref_params.0.iter().any(|&(rp, _, _)| rp == src.0) {
                    let tmp = self.temp(repr);
                    self.copy(repr, src, tmp)?;
                    src = tmp;
                }
                if let Some(slot) = self.whole_slot(src) {
                    arg_temps.push(slot);
                }
                with alloc = self.cap_alloc {
                    values.0.push(dst_ptr);
                }
                ref_copies.push((repr, src, dst_ptr));
            } else {
                if let V::Place(p, off) = v
                    && let Some(slot) = self.whole_slot((p, off))
                {
                    arg_temps.push(slot);
                }
                let cap_alloc = self.cap_alloc;
                let _ = self.pass_arg_into(v, repr, pass, |x| with alloc = cap_alloc { values.0.push(x) })?;
            }
        }
        // Drop all active locals and parameters BEFORE transferring control (RFC 3407).
        self.drop_from(0)?;
        self.truncate_vals(base);
        for (repr, src, dst_ptr) in ref_copies {
            self.copy(repr, src, (dst_ptr, 0))?;
        }
        for slot in arg_temps {
            self.end_temp_slot(slot);
        }
        let sig = self.b.sig(Conv::C, Variadic::No, &params.0, &rets.0);
        match callee {
            Callee::Direct(reference) => self.b.tail_call(Flags::NONE, reference, sig, &values.0),
            Callee::Pointer(p) => self.b.tail_call_indirect(Flags::NONE, p, sig, &values.0),
        }
        self.dead_block();
        self.push_val(V::None, None);
        Ok(())
    }
}

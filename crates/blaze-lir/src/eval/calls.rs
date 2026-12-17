//! Calls in the reference evaluator (docs/plan/design/backend-next.md, "Evidence, gap and
//! pieces", C1): a direct `call` whose callee [`Bodies`] gives is run, so a function with a
//! callee inlined into it can be compared with itself before the inlining.
//!
//! The run keeps a stack of the callers waiting on a call, never Rust's own stack: a call
//! saves the caller's view, values and slot base in a [`Frame`], opens the callee's stack
//! slots at fresh ids of the run's one memory (eval/memory.rs) and starts the callee's entry
//! block; the callee's `return` closes its slots, puts the caller back and hands its values
//! to the call: one as it is, several as a `Val::Tuple` that `project` reads. A pointer passes
//! into and out of a call as any value does; one into a returned callee's slot is undefined
//! behaviour at its next access. Fuel is shared by every frame. At most [`MAX_DEPTH`] frames
//! run at once; a deeper call is [`EvalError::Depth`]. A trap, undefined behaviour or running
//! out of fuel in a callee ends the whole run with that outcome (an `Undefined` names the
//! callee's instruction).
//!
//! A `call_indirect` through a function's pointer enters its callee here too (`enter`;
//! eval/data.rs). Refused by name, in this version: `invoke`, the tail calls (the step's
//! "this operation"); a `call` whose callee `bodies` does not give (an outside function), or
//! that names no function.

use alloc::vec::Vec;
use core::alloc::Allocator;

use super::{EvalError, Memory, Outcome, Run, Val};
use crate::{
    Block, Op, View,
    arith::{mask, sext},
    func::{RefId, RefKind, SigId},
    op::CallKind,
    ty::Form,
};

/// Moved to [`crate::body`] (one home: the inliner runs in a build, the evaluator only in tests).
pub use crate::body::{Bodies, BodyId};

/// The bodies of a run that follows no call: [`super::run_in`]'s.
pub(super) struct NoBodies;

impl Bodies for NoBodies {
    fn callee(&self, _from: BodyId, _reference: RefId) -> Option<(BodyId, View<'_>)> {
        None
    }
}

/// The most frames a run holds at once, the root's included.
pub(super) const MAX_DEPTH: usize = 64;

/// A caller waiting on its call: what the run puts back when the callee returns.
pub(super) struct Frame<'a, 's> {
    body: BodyId,
    view: View<'a>,
    values: crate::GuardedVec<'s, Option<Val>>,
    /// The id of its slot 0 in the run's memory.
    base: u32,
    /// The `call` instruction it waits at; the run goes on at the next.
    call: usize,
}

/// Where the run continues after an instruction, or how it ends.
pub(super) enum Resume<A: Allocator> {
    /// The next instruction in the active frame.
    At(usize),
    /// The run is over.
    Done(Outcome<A>),
}

/// Runs `view`, the body `root`, from its entry block with `args` for its parameters, at most
/// `fuel` instructions over every frame, following each direct `call` whose callee `bodies`
/// gives, every buffer in `alloc`. Verify each body before reading its layout.
pub fn run_calls_in<A: Allocator + Clone>(
    view: View<'_>,
    root: BodyId,
    args: &[Val],
    fuel: u64,
    bodies: &dyn Bodies,
    alloc: A,
) -> Result<Outcome<A>, EvalError> {
    let proof = crate::verify_in(view, &alloc)
        .map_err(|error| EvalError::InvalidBody { body: root, error })?;
    let view = proof.view();
    let entry = view.params(Block(0));
    if entry.len() != args.len() {
        return Err(EvalError::Args { want: entry.len(), given: args.len() });
    }
    let scratch = blaze_own::Erased::new(alloc.clone());
    let grant = scratch.handle();
    let mut values = fresh(view, grant)?;
    for (inst, &arg) in entry.zip(args) {
        // The verifier checks the function, not these external values. Arithmetic relies
        // on zero high bits and tuple indices can only originate in this run.
        let ty = view.tys.get(inst).copied().map(crate::Ty).ok_or(EvalError::Unsupported {
            inst, op: Op::Param, what: "a missing parameter type",
        })?;
        let valid = match arg {
            Val::Int(bits) => {
                let width = ty.bits(view.head.ptr_bits);
                (ty.is_scalar() || ty.form() == Form::Vector) && (ty.is_int() || ty.is_float())
                    && width <= 128 && bits & !mask(width) == 0
            }
            Val::Ptr { .. } => ty.is_scalar() && ty.is_ptr(),
            Val::Uninit => ty.is_scalar(),
            Val::Pair(..) | Val::Tuple { .. } => false,
        };
        if !valid {
            return Err(EvalError::Unsupported { inst, op: Op::Param, what: "an argument outside its parameter type" });
        }
        // Use the same canonical representation as a pointer load or wrapping add.
        *values.get_mut(inst).ok_or(EvalError::Unsupported {
            inst, op: Op::Param, what: "a parameter outside its frame",
        })? = Some(match arg {
            Val::Ptr { slot, offset } => {
                let width = view.head.ptr_bits;
                let offset = if slot == Val::NO_SLOT {
                    i128::from_ne_bytes((u128::from_ne_bytes(offset.to_ne_bytes()) & mask(width)).to_ne_bytes())
                } else {
                    sext(u128::from_ne_bytes(offset.to_ne_bytes()), width)
                };
                Val::Ptr { slot, offset }
            }
            Val::Int(_) | Val::Uninit | Val::Pair(..) | Val::Tuple { .. } => arg,
        });
    }
    let mut memory = Memory::new_in(alloc.clone(), grant);
    memory.reserve_inputs(args).ok_or_else(|| EvalError::Unsupported {
        inst: 0, op: view.op(0), what: "input provenance beyond the evaluator's capacity",
    })?;
    let Some(base) = memory.open(view) else {
        return Err(EvalError::Unsupported { inst: 0, op: view.op(0), what: "stack slots beyond the evaluator's capacity" });
    };
    let frames = crate::guard_vec(blaze_own::cap::Vec::new(), grant);
    let tuples = crate::guard_vec(blaze_own::cap::Vec::new(), grant);
    let mut verified = crate::guard_vec(blaze_own::cap::Vec::new(), grant);
    if verified.try_reserve_exact(1).is_err() {
        return Err(EvalError::Unsupported {
            inst: 0, op: view.op(0), what: "a verification cache beyond the evaluator's capacity",
        });
    }
    verified.push((root, proof));
    let mut run = Run { view, values, memory, base, tuples, alloc, body: root, verified, frames, bodies };
    run.go(Block(0), fuel)
}

/// A body's values, none set. Its stack slots are opened in the run's memory.
fn fresh<'s>(view: View<'_>, grant: blaze_own::Alloc<'s>) -> Result<crate::GuardedVec<'s, Option<Val>>, EvalError> {
    let mut values = crate::guard_vec(blaze_own::cap::Vec::new(), grant);
    if values.try_reserve_exact(view.len()).is_err() {
        return Err(EvalError::Unsupported {
            inst: 0, op: view.op(0), what: "a frame beyond the evaluator's capacity",
        });
    }
    values.resize(view.len(), None);
    Ok(values)
}

impl<'a, A: Allocator + Clone> Run<'a, '_, A> {
    /// Direct and indirect calls share a proof, never applying it to fresh bytes.
    pub(super) fn verified_callee(
        &mut self,
        inst: usize,
        body: BodyId,
        view: View<'a>,
    ) -> Result<View<'a>, EvalError> {
        match self.verified.binary_search_by_key(&body, |entry| entry.0) {
            Ok(at) => self.verified.get(at).map(|entry| entry.1.view())
                .ok_or_else(|| self.refuse(inst, "a missing verification record")),
            Err(at) => {
                let proof = crate::verify_in(view, &self.alloc)
                    .map_err(|error| EvalError::InvalidBody { body, error })?;
                if self.verified.try_reserve(1).is_err() {
                    return Err(self.refuse(inst, "a verification cache beyond the evaluator's capacity"));
                }
                with alloc = self.memory.grant { self.verified.insert_shift(at, (body, proof)); }
                Ok(proof.view())
            }
        }
    }

    /// The direct call `inst`: the caller waits in a frame and the callee's entry block takes
    /// the arguments. Returns the callee's first instruction.
    pub(super) fn call(&mut self, inst: usize) -> Result<usize, EvalError> {
        let op = Op::Call;
        let mut o = self.view.operands(inst);
        let reference = o.reference();
        let sig = o.sig();
        let args = o.values();
        if !matches!(RefKind::from_word(self.view.reference(reference).kind), Some(RefKind::Func)) {
            return Err(EvalError::Unsupported { inst, op, what: "a call of a reference that is not a function" });
        }
        let bodies = self.bodies;
        let Some((callee, view)) = bodies.callee(self.body, reference) else {
            return Err(EvalError::Unsupported { inst, op, what: "a call whose callee the run's bodies do not give" });
        };
        let view = self.verified_callee(inst, callee, view)?;
        let want = self.view.sig(sig);
        let have = view.sig(SigId(view.head.sig));
        if self.view.head.ptr_bits != view.head.ptr_bits
            || !crate::interp::same_sig(want, have).map_err(|what| self.refuse(inst, what))?
        {
            return Err(self.refuse(inst, "a direct callee with a different signature or pointer width"));
        }
        self.enter_call(inst, op, callee, view, args)
    }

    /// Call `inst` (`op`, direct or indirect) of `view`, the body `callee`, with `args`: the
    /// caller waits in a frame and the callee's entry block takes the arguments. Returns the
    /// callee's first instruction.
    pub(super) fn enter_call(
        &mut self,
        inst: usize,
        op: Op,
        callee: BodyId,
        view: View<'a>,
        args: crate::op::Values<'_>,
    ) -> Result<usize, EvalError> {
        // The running frame is one more than those waiting; the callee would be one more again.
        if self.frames.len() + 2 > MAX_DEPTH {
            return Err(EvalError::Depth { inst });
        }
        let entry = view.params(Block(0));
        let first = entry.end;
        if entry.len() != args.len() {
            return Err(EvalError::Unsupported {
                inst,
                op,
                what: "a call passing another number of arguments than its callee's entry takes",
            });
        }
        let mut values = fresh(view, self.memory.grant)?;
        for (param, value) in entry.zip(args.iter()) {
            *values.get_mut(param).ok_or_else(|| self.refuse(inst, "a parameter outside its frame"))?
                = Some(self.get(inst, value)?);
        }
        if self.frames.try_reserve(1).is_err() {
            return Err(self.refuse(inst, "a call stack beyond the evaluator's capacity"));
        }
        let Some(base) = self.memory.open(view) else {
            return Err(EvalError::Unsupported { inst, op, what: "callee stack slots beyond the evaluator's capacity" });
        };
        let caller = Frame {
            body: self.body,
            view: self.view,
            values: core::mem::replace(&mut self.values, values),
            base: core::mem::replace(&mut self.base, base),
            call: inst,
        };
        self.frames.push(caller);
        self.body = callee;
        self.view = view;
        Ok(first)
    }

    /// Record a compound result. Prove the entire extent fits before publishing its handle.
    pub(super) fn tuple(&mut self, inst: usize, members: &[Val]) -> Result<Val, EvalError> {
        let at = self.tuples.len();
        let Some(end) = at.checked_add(members.len()) else {
            return Err(self.refuse(inst, "a tuple beyond host address space"));
        };
        if u32::try_from(end).is_err() || self.tuples.try_reserve(members.len()).is_err() {
            return Err(self.refuse(inst, "a tuple beyond the evaluator's capacity"));
        }
        let Ok(at) = u32::try_from(at) else {
            return Err(self.refuse(inst, "a tuple offset beyond u32"));
        };
        let Ok(len) = u32::try_from(members.len()) else {
            return Err(self.refuse(inst, "a tuple length beyond u32"));
        };
        self.tuples.extend_from_slice(members);
        Ok(Val::Tuple { at, len })
    }

    /// Pass the returned values to the waiting caller, or finish the run at the root.
    pub(super) fn resume(&mut self, returned: Vec<Val, A>) -> Result<Resume<A>, EvalError> {
        let Some(caller) = self.frames.pop() else { return Ok(Resume::Done(Outcome::Returned(returned))) };
        let Frame { body, view, values, base, call } = caller;
        self.memory.close(self.base);
        self.body = body;
        self.view = view;
        self.values = values;
        self.base = base;
        let op = self.view.op(call);
        let mut o = self.view.operands(call);
        // A direct call's callee is a reference; an indirect call's a value (eval/data.rs).
        match op.call_kind() {
            CallKind::IndirectCall => {
                let _callee = o.value();
            }
            CallKind::DirectCall => {
                let _reference = o.reference();
            }
            CallKind::None | CallKind::DirectInvoke | CallKind::IndirectInvoke
            | CallKind::DirectTailCall | CallKind::IndirectTailCall => {
                return Err(EvalError::Unsupported { inst: call, op, what: "a caller waiting at a non-call instruction" });
            }
        }
        let want = self.view.sig(o.sig()).rets.len();
        if returned.len() != want {
            return Err(EvalError::Unsupported {
                inst: call,
                op,
                what: "a callee returning another number of values than its call's signature",
            });
        }
        match returned.as_slice() {
            [] => {}
            [value] => self.set(call, *value)?,
            [_, _, ..] => {
                let tuple = self.tuple(call, &returned)?;
                self.set(call, tuple)?;
            }
        }
        Ok(Resume::At(call + 1))
    }
}

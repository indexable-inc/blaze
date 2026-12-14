//! Unwinding in the record form (docs/plan/design/run.md, "End state", "Panics"): `invoke`,
//! `resume` and landing blocks lowered, and the record's unwind rows made of them
//! (blaze-code unwind.rs says what the rows mean).
//!
//! - **The frame.** Every function has pass.rs `run`'s prologue, `stp x29, x30, [sp, #-16]!;
//!   mov x29, sp`, and saves no other register (every value lives in its frame cell), so its
//!   frame word is `Frame::PLAIN`.
//! - **A call's row.** Each `blr` of a `call` or `invoke` (not of a runtime routine: `memcpy`
//!   and the rest never unwind) gets a row covering that one instruction: the personality
//!   routine looks up the return address minus one, which is inside it. An `invoke` lands at its
//!   landing block with the block's kind as the action (cleanup, catch, terminate); a `call`
//!   outside a cleanup lands nowhere (`Continue`: unwinding goes on to the caller). A `call`
//!   inside a cleanup gets no row, so an unwind out of it ends the program (the pinned
//!   library's eh.rs: "Ip is not present in the table. This indicates a nounwind call.", then
//!   `EHAction::Terminate`, "Process should be terminated as the call site does not permit
//!   unwinding"): a destructor that panics while the stack unwinds ends the process, as rustc's
//!   own cleanups do with their terminate edge. The one exception is `resume`'s call,
//!   whose row continues even in cleanup code.
//! - **Cleanup code** is every block reached from a `cleanup` or `terminate` landing block by
//!   ordinary edges (a drop flag's test makes ordinary blocks inside a cleanup). A `catch`
//!   landing block's code is not: the unwind has stopped there, and a call in it unwinds as any.
//! - **A landing block** is entered by the unwinder with the exception pointer in `x0` (the
//!   pinned library's gcc.rs: `UNWIND_DATA_REG: (i32, i32) = (0, 1); // R0, R1 / X0, X1` and
//!   `_Unwind_SetGR(context, UNWIND_DATA_REG.0, exception_object.cast())`) and `sp`, `x29` as
//!   at the call (restored from the callee's frame): its one parameter's cell is stored first.
//! - **`resume`** calls `_Unwind_Resume` or re-raises a Windows Rust panic. Both unwind
//!   through the call site and require an explicit `Continue` row there.
//!
//! The literal-word form refuses all of it by name: it places no unwind entry.

use core::alloc::Allocator;
use core::num::NonZeroU32;
use blaze_own::{Erased, cap::Vec};

use blaze_code::unwind::{Action, Frame, INST, Row};
use blaze_lir::{Block, BlockKind, Op, Value, op::Operands};
use blaze_tier::Emitted;

use super::{EmitError, Label, Pass, unsupported};
use crate::{
    Routine,
    enc::{self, Field, X0},
};

/// One call's row as the pass sees it: its `blr`'s offset and, for an `invoke`, its landing
/// block (resolved to an offset once every block is placed).
#[derive(Clone, Copy)]
struct Call {
    at: u32,
    /// One-based block index. Zero is reserved for calls without a landing.
    landing: Option<NonZeroU32>,
}

#[cfg(not(mblaze))]
const _: () = assert!(core::mem::size_of::<Call>() == 8);

/// The rows a function's calls make, kept in the record form's `Form`.
#[blaze::linear]
pub(crate) struct Rows<A: Allocator> {
    calls: Vec<Call>,
    /// Per block: whether it is cleanup code (the module's doc).
    cleanup: Vec<bool>,
    /// The resolved rows, in the order of their calls.
    rows: Vec<Row>,
    pub(super) alloc: Erased<A>,
}

#[cfg(target_pointer_width = "64")]
const _: () = assert!(core::mem::size_of::<Rows<blaze_own::Alloc<'static>>>() <= 88);

impl<A: Allocator> Rows<A> {
    pub(crate) fn new_in(alloc: A) -> Rows<A> {
        Rows { calls: Vec::new(), cleanup: Vec::new(), rows: Vec::new(), alloc: Erased::new(alloc) }
    }
}

impl<A: Allocator> Rows<A> {
    #[blaze::consumes]
    pub(crate) fn free(self) {
        with alloc = self.alloc.handle() {
            self.calls.free();
            self.cleanup.free();
            self.rows.free();
        }
    }
}

/// Writes the frame word and the rows into `record` (emit_record's one hook).
pub(crate) fn into_record<A: Allocator>(rows: &Rows<A>, record: &mut Emitted<'_>) -> Result<(), EmitError> using alloc: blaze_own::Alloc<'_> {
    let Ok(word) = Frame::PLAIN.word() else {
        return Err(EmitError::Record { why: "the plain frame sets unused register-pair bits in its unwind word" });
    };
    record.frame = word;
    record.unwind_frame = Some(Frame::PLAIN);
    for &row in rows.rows.iter() {
        record.unwind.push(row);
        record.pads.push(row.pad());
    }
    Ok(())
}

impl<A: Allocator> Pass<'_, '_, A> {
    /// Before any block: finds the cleanup code. A function with a landing block is refused in
    /// the literal-word form.
    pub(super) fn unwind_begin(&mut self) -> Result<(), EmitError> {
        let view = self.view;
        let blocks = view.blocks();
        let Ok(count) = u32::try_from(blocks) else {
            return Err(EmitError::TooLarge { what: "the unwind block count (u32)" });
        };
        let Some(rows) = self.record.as_deref_mut().map(|form| &mut form.unwind) else {
            return match (0..count).map(Block).find(|&b| view.block_kind(b).is_landing()) {
                None => Ok(()),
                Some(b) => {
                    let inst = view.block(b).start;
                    Err(unsupported(inst, view.op(inst), "unwinding in the literal-word form (the record form carries landing pads)"))
                }
            };
        };
        rows.cleanup.clear();
        with alloc = rows.alloc.handle() { rows.cleanup.resize(blocks, false); }
        let scratch = self.scratch;
        let mut todo = blaze_own::LinearGuard::new(blaze_own::cap::Vec::<Block>::new(), |v| {
            with alloc = scratch { v.free(); }
        });
        for (block, cleanup) in (0..count).map(Block).zip(rows.cleanup.iter_mut()) {
            if matches!(view.block_kind(block), BlockKind::Cleanup | BlockKind::Terminate) {
                *cleanup = true;
                with alloc = scratch { todo.push(block); }
            }
        }
        while let Some(block) = todo.pop() {
            let mut successors = Ok(());
            blaze_lir::cfg::for_each_succ(&view, block.0, |to| {
                let next = Block(to);
                // Verified LIR reserves landing blocks for unwind edges.
                let Some(cleanup) = rows.cleanup.get_mut(next.index()) else {
                    successors = Err(EmitError::Record { why: "cleanup successor outside the function" });
                    return;
                };
                if !*cleanup && !view.block_kind(next).is_landing() {
                    *cleanup = true;
                    with alloc = scratch { todo.push(next); }
                }
            });
            successors?;
        }
        Ok(())
    }

    /// At a landing block's first byte, store the exception pointer from `x0` to its cell.
    pub(super) fn block_entry(&mut self) {
        let view = self.view;
        let block = self.block;
        if view.block_kind(block).is_landing() {
            // `sp` as at the call, lower when it had stacked arguments: put back first
            // (pass/stack.rs); `x0` is untouched by it.
            self.restore_sp();
            let param = view.params(block).start;
            self.st(X0, param);
        }
    }

    /// Reads an `invoke`'s two blocks between its signature and its arguments (`call` reads the
    /// rest); `None` for a `call`.
    pub(super) fn invoke_blocks(&mut self, op: Op, o: &mut Operands<'_>) -> Option<(Block, Block)> {
        if matches!(op, Op::Invoke | Op::InvokeIndirect) {
            Some((o.block(), o.block()))
        } else {
            None
        }
    }

    /// The `blr` at `at` of instruction `inst` was just put: its row (none inside cleanup code,
    /// none in the literal-word form, which refused landing blocks already).
    pub(super) fn call_row(&mut self, at: u32, blocks: Option<(Block, Block)>) {
        let Some(form) = self.record.as_deref_mut() else { return };
        let rows = &mut form.unwind;
        let landing = match blocks {
            Some((_, landing)) => {
                let Some(index) = landing.0.checked_add(1).and_then(NonZeroU32::new) else {
                    self.fail(EmitError::Record { why: "unwind landing block outside the function" });
                    return;
                };
                Some(index)
            }
            None => match rows.cleanup.get(self.block.index()) {
                Some(true) => return,
                Some(false) => None,
                None => {
                    self.fail(EmitError::Record { why: "call outside the unwind block table" });
                    return;
                }
            },
        };
        with alloc = rows.alloc.handle() { rows.calls.push(Call { at, landing }); }
    }

    /// After an `invoke`'s call and its results: the edge to the block it returns to.
    pub(super) fn invoke_normal(&mut self, normal: Block, next: Option<u32>) {
        if next != Some(normal.0) {
            self.put_to(enc::b(0), Field::Imm26, Label::Block(normal.0));
        }
    }

    /// `resume exception` re-raises the same payload on Windows. On other targets it calls
    /// `_Unwind_Resume(exception)`, which does not return. Its `blr` gets a
    /// row that lands nowhere (`Continue`), though it is in cleanup code: `_Unwind_Resume` goes
    /// on with phase 2 from its caller, this frame at this call, and asks the personality
    /// routine of it. With no row the pinned library's eh.rs gives `EHAction::Terminate` ("Ip is
    /// not present in the table. This indicates a nounwind call."), gcc.rs answers phase 2's
    /// call with `_URC_FATAL_PHASE2_ERROR`, and libunwind's `_Unwind_Resume` stops the process:
    /// "libunwind: _Unwind_Resume - _Unwind_Resume() can't return" and SIGABRT, after every
    /// panic whose unwind passed a cleanup (tempo's tests, t1500, 2026-11-21). LLVM gives its
    /// `_Unwind_Resume` call a call-site entry with no landing pad, which is this row.
    pub(super) fn resume(&mut self, inst: usize) {
        let exception: Value = self.view.operands(inst).value();
        let windows = self.isa.os == crate::Os::Windows;
        if windows {
            // The landing argument points at the two exception information words.
            self.ld(3, exception);
            self.mov_imm(X0, crate::WINDOWS_RUST_PANIC);
            self.mov_imm(enc::X1, 1);
            self.mov_imm(enc::X2, 2);
        } else {
            self.ld(X0, exception);
        }
        self.call_routine(Routine::UnwindResume);
        // `call_routine` ends with the `blr`.
        let at = self.here() - INST;
        if let Some(form) = self.record.as_deref_mut() {
            with alloc = form.unwind.alloc.handle() { form.unwind.calls.push(Call { at, landing: None }); }
        }
        if windows {
            self.put(enc::brk(super::BRK_UNREACHABLE));
        }
    }

    /// Once every block is placed: each call's row, its landing an offset.
    pub(super) fn unwind_end(&mut self) -> Result<(), EmitError> {
        let view = self.view;
        let Some(form) = self.record.as_deref_mut() else { return Ok(()) };
        let rows = &mut form.unwind;
        rows.rows.clear();
        for call in rows.calls.iter() {
            let row = match call.landing {
                None => Row { start: call.at, len: INST, landing: 0, action: Action::Continue },
                Some(index) => {
                    let block = Block(index.get() - 1);
                    let action = match view.block_kind(block) {
                        BlockKind::Cleanup => Action::Cleanup,
                        BlockKind::Catch => Action::Catch,
                        BlockKind::Terminate => Action::Terminate,
                        BlockKind::Normal | BlockKind::Cold => {
                            return Err(EmitError::Record { why: "an unwind edge to a block that is not a landing block" });
                        }
                    };
                    let &landing = self.block_at.get(block.index())
                        .ok_or(EmitError::Record { why: "unwind landing block outside the function" })?;
                    if landing == blaze_lir::func::NONE {
                        return Err(EmitError::Record { why: "an unwind edge to a block never placed" });
                    }
                    Row { start: call.at, len: INST, landing, action }
                }
            };
            with alloc = rows.alloc.handle() { rows.rows.push(row); }
        }
        Ok(())
    }
}

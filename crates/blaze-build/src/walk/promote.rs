//! A promoted borrow (ASYNC.md D-A10, P10): `&expr` that the checker listed in
//! `Checked::promoted` (blaze-typeck rules/promote.rs) is the address of a read-only constant
//! row, never of a frame temporary.
//!
//! The Reference, "Destructors", "Constant promotion": "Promotion of a value expression to a
//! `'static` slot occurs when the expression could be written in a constant and borrowed, and
//! that borrow could be dereferenced where the expression was originally written, without
//! changing the runtime behavior." So the borrow outlives the fn that made it: tokio's
//! `waker_vtable::<W>()` returns `&RawWakerVTable::new(clone_arc_raw::<W>, ..)` as
//! `&'static RawWakerVTable`, and its callers read the four words long after the frame is gone.
//!
//! The value is the constant evaluator's, as a `const { .. }` block's is: one record per
//! (instance, borrow), evaluated at the instance's ground arguments and answered by
//! [`crate::Adts::promoted_value`]; no answer is refused by name
//! ([`BuildError::NoPromotedValue`]), and the operand's code is never built in its place (no
//! fallback to a temporary: that is the wrong code this replaces). The record's allocations are
//! the function's data rows (the walk's `data_rows`, one home with a constant path's), so two
//! promotions of equal bytes in one function share nothing promised: Rust promises no address
//! equality between promotions.
//!
//! A fn pointer in the value (the vtable's four entries) is a relocation to a fn instance by
//! its key, read back to an `Instance` as a constant path's or a const block's is: the
//! evaluator's record names the instance of each of its fn words (blaze-consteval
//! `ConstRecord::fns`), and [`crate::Adts::const_fn_instance`] answers from it. A key no record
//! names is refused by name ([`BuildError::NoConstFnInstance`]). The instance is a `Func`
//! reference of the function, so the run reaches it by `Built::refs` as a fn coerced in a body:
//! a lazy front end with no row for it yet tables it there (run/make_one.rs `Step::Table`).
//! Before (tempo tests t0850, 2026-11-21): the fn items the operand names were keyed first by a
//! second answer (`Adts::promoted_fn_key`, the program's row of the fn), and a fn the body
//! names only as a value has no row on the lazy path before the build (eyre's
//! `&ErrorVTable { object_drop: object_drop::<E>, .. }`), so the build was refused.

use core::alloc::Allocator;

use blaze_lir::Value;
use blaze_lir::builder::DataReloc;
use blaze_lir::func::{RefId, RefKind};
use blaze_typeck::ExprId;

use super::{V, Walk, malformed, unsupported};
use crate::BuildError;
use crate::data::{DataRead, DataTarget};

const TODO: u8 = 0;
const OPEN: u8 = 1;

impl<A: Allocator + Copy> Walk<'_, '_, '_, '_, A> {
    /// Whether the checker listed borrow `e` as promoted (`Checked::promoted`, sorted).
    pub(super) fn is_promoted(&self, e: ExprId) -> bool {
        self.checked.promoted.binary_search_by_key(&e.0, |x| x.0).is_ok()
    }

    /// `&operand` promoted (the module doc): pushes the address of the value's constant row.
    pub(super) fn promoted_ref(&mut self, e: ExprId) -> Result<(), BuildError> {
        let adts = self.adts;
        let owner = self.body.owner;
        let record = adts.promoted_record(owner, e, self.args).ok_or(BuildError::NoPromotedValue { expr: e, owner })?;
        record.check().map_err(|_| malformed("a promoted borrow's record that breaks the data form"))?;
        let at = self.data_rows(e, record)?;
        self.push_val(V::Scalar(at), None);
        Ok(())
    }

    /// Promoted base place of a shared index expression (`&[..][i]`): pushes `V::Place(at, 0)`
    /// pointing at the constant row instead of evaluating the base into a frame temporary.
    pub(super) fn promoted_place(&mut self, e: ExprId) -> Result<(), BuildError> {
        let adts = self.adts;
        let owner = self.body.owner;
        let record = adts.promoted_record(owner, e, self.args).ok_or(BuildError::NoPromotedValue { expr: e, owner })?;
        record.check().map_err(|_| malformed("a promoted borrow's record that breaks the data form"))?;
        let at = self.data_rows(e, record)?;
        self.push_val(V::Place(at, 0), None);
        Ok(())
    }

    /// Each allocation of `record` as a data row of the function, its relocations resolved;
    /// returns the root's address: the one home of a promoted borrow's rows and of a constant
    /// path's or a const block's (walk.rs `const_record_value`). A fn target is a `Func`
    /// reference of this function to the instance [`crate::Adts::const_fn_instance`] says the
    /// evaluator keyed (a fn the operand or the constant's own body names, or one a `const fn`
    /// it called made), else refused with [`BuildError::NoConstFnInstance`]. Rows are made
    /// targets first, by an explicit stack; a cycle among the allocations is refused.
    pub(super) fn data_rows(&mut self, e: ExprId, record: &dyn DataRead) -> Result<Value, BuildError> {
        let n = record.allocs();
        let mut state = with alloc = self.cap_alloc {
            crate::guarded::guard(blaze_own::cap::Vec::with_capacity(n), self.cap_alloc)
        };
        with alloc = self.cap_alloc {
            state.0.resize(n, TODO);
        }
        let mut rows = with alloc = self.cap_alloc {
            crate::guarded::guard(blaze_own::cap::Vec::with_capacity(n), self.cap_alloc)
        };
        with alloc = self.cap_alloc {
            rows.0.resize(n, None);
        }
        let mut stack = crate::guarded::guard(blaze_own::cap::Vec::new(), self.cap_alloc);
        with alloc = self.cap_alloc {
            stack.0.push(0usize);
        }
        let mut relocs = crate::guarded::guard(blaze_own::cap::Vec::new(), self.cap_alloc);
        while let Some(&k) = stack.0.last() {
            if rows.0[k].is_some() {
                stack.0.pop();
                continue;
            }
            let a = record.alloc(k).ok_or(malformed("a const's allocation index past its record"))?;
            if state.0[k] == TODO {
                state.0[k] = OPEN;
                for r in a.relocs.iter() {
                    if let DataTarget::Local(t) = r.target {
                        let t = t as usize;
                        match (rows.0.get(t), state.0.get(t)) {
                            (Some(Some(_)), _) => {}
                            (Some(None), Some(&OPEN)) => {
                                return Err(unsupported(e, "a const whose allocations point at each other in a cycle"));
                            }
                            (Some(None), _) => with alloc = self.cap_alloc { stack.0.push(t) },
                            (None, _) => return Err(malformed("a const's relocation to an allocation past its record")),
                        }
                    }
                }
                continue;
            }
            // Every local target is made: this allocation's row.
            relocs.0.clear();
            for r in a.relocs.iter() {
                let off = r.offset as usize;
                let word = a.bytes.get(off..off + 8).ok_or(malformed("a const's relocation past its bytes"))?;
                let addend = i64::from_le_bytes(word.try_into().map_err(|_| malformed("a relocation word not of 8 bytes"))?);
                let target = match r.target {
                    DataTarget::Local(t) => rows.0[t as usize].ok_or(malformed("a const's row made before its target"))?,
                    DataTarget::Static(s) => {
                        let place = self.static_place(s, false)?;
                        self.b.reference(RefKind::Static, place)
                    }
                    // It becomes a `Func` reference of this function exactly as a fn item
                    // coerced to a fn pointer here does, so the run reaches it by `Built::refs`.
                    DataTarget::Fn(key) => {
                        let adts = self.adts;
                        let instance = adts.const_fn_instance(key, self.ground).ok_or(BuildError::NoConstFnInstance { expr: e, key })?;
                        let target = self.reify_target(instance)?;
                        let place = self.ref_place(target);
                        self.b.reference(RefKind::Func, place)
                    }
                    DataTarget::Vtable(key) => {
                        let adts = self.adts;
                        let vtable = adts.const_vtable_ref(key, self.ground).ok_or(BuildError::NoConstVtable { expr: e, key })?;
                        let place = self.vtable_place(vtable)?;
                        self.b.reference(RefKind::Vtable, place)
                    }
                };
                with alloc = self.cap_alloc {
                    relocs.0.push(DataReloc { offset: r.offset, target, addend });
                }
            }
            if a.mutable {
                return Err(unsupported(e, "a const with a mutable allocation"));
            }
            let mut bytes = with alloc = self.cap_alloc {
                crate::guarded::guard(blaze_own::cap::Vec::with_capacity(a.bytes.len()), self.cap_alloc)
            };
            with alloc = self.cap_alloc {
                bytes.0.extend_from_slice(a.bytes);
            }
            // The word's addend is in the relocation: the row's bytes hold zero there.
            for r in relocs.0.iter() {
                bytes.0[r.offset as usize..r.offset as usize + 8].fill(0);
            }
            rows.0[k] = Some(self.b.data(&bytes.0, u32::from(a.align), &relocs.0));
            stack.0.pop();
        }
        let root = rows.0[0].ok_or(malformed("a const's root row not made"))?;
        Ok(self.b.data_addr(root))
    }
}

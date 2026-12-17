//! Resolve evaluated constant allocations into the function's LIR data rows.
//!
//! LowerCx constructs the default 64-bit layouts. DataRecord has no width field,
//! so the provider must supply records for that ABI. Checking relocation spans
//! alone cannot distinguish a padded 32-bit record from a 64-bit one.

use core::alloc::Allocator;

use blaze_own::Int;
use blaze_own::cap::Vec as CapVec;
use crate::guarded::scratch as scratch_vec;
use crate::u32_to_usize;

use crate::lower_lir::{LayoutKind, StageBError};
use crate::layout::PtrBytes;
use blaze_typeck::typed_body::{AirTy, ConstDecl, ConstId, ConstKind};
use blaze_lir::builder::{DataReloc, Sink};
use blaze_lir::func::{RefId, RefKind};
use blaze_lir::{Builder, Value};
use blaze_typeck::{ExprId, ItemKey, PNode};

use super::LowerCx;
use crate::data::{DataRead, DataTarget};
use crate::{BuildError, Instance};

pub(super) fn scalar_layout(size: u64, kind: LayoutKind<'_>) -> bool {
    size == 0 || matches!(kind, LayoutKind::Scalar(scalar) if !scalar.is_ptr())
}

fn malformed(what: &'static str) -> BuildError {
    BuildError::Malformed { what }
}

pub(super) fn check_address_width(ptr_bytes: PtrBytes, ptr_bits: u32) -> Result<(), BuildError> {
    if ptr_bytes != PtrBytes::B8 || ptr_bits != ptr_bytes.bits() {
        return Err(BuildError::UnsupportedSig {
            what: "a constant address without both a 64-bit layout and a 64-bit LIR builder",
        });
    }
    Ok(())
}

fn take_addend(bytes: &mut [u8], offset: u32) -> Result<i64, BuildError> {
    let word = bytes.get_mut(u32_to_usize(offset)..).and_then(|tail| tail.first_chunk_mut::<8>())
        .ok_or(malformed("a relocation past the constant allocation"))?;
    Ok(i64::from_le_bytes(core::mem::take(word)))
}

struct Evaluated<'a> {
    record: &'a dyn DataRead,
    expr: Option<ExprId>,
}

#[derive(Clone, Copy)]
enum Allocation {
    Unvisited,
    Visiting,
    Emitted(RefId),
}

impl<'g, A: Allocator + Copy> LowerCx<'_, 'g, '_, A> {
    /// The frozen direct selector retains scalar facts and cannot read evaluator records.
    pub(super) fn needs_const_data(&mut self) -> Result<bool, BuildError> {
        let body = self.body;
        for row in body.view().consts {
            match row.kind {
                ConstKind::Promoted(_) | ConstKind::StaticAddr(_) => return Ok(true),
                ConstKind::Item { .. } | ConstKind::Anon(_) => {
                    let id = self.layout_id(row.ty).map_err(|error| {
                        self.failure.take().unwrap_or(BuildError::AirStageB(error))
                    })?;
                    let layout = self.storage(id, row.ty).map_err(BuildError::AirStageB)?;
                    if !scalar_layout(layout.size, layout.kind) {
                        return Ok(true);
                    }
                }
                ConstKind::Scalar { .. }
                | ConstKind::Bytes(_)
                | ConstKind::FnItem { .. }
                | ConstKind::Param(_)
                | ConstKind::CStr(_) => {}
            }
        }
        Ok(false)
    }

    fn evaluated(&self, constant: ConstDecl) -> Result<Evaluated<'g>, BuildError> {
        let adts = self.adts;
        let (record, expr) = match constant.kind {
            ConstKind::Item { item, args } => {
                let key = *self.air_refs.get(item.index())
                    .ok_or(malformed("an AIR constant with no item identity"))?;
                let args = self.body.tys().list(args)
                    .ok_or(malformed("an AIR constant with invalid arguments"))?;
                let scratch = self.layout_cx.scratch;
                let args_buf = with alloc = scratch { CapVec::try_with_capacity(args.len()) }
                    .map_err(|cause| BuildError::AirStageB(StageBError::LayoutAllocation { ty: constant.ty, cause }))?;
                let mut ground = scratch_vec(args_buf, scratch);
                for arg in args {
                    let ty = self.ground_ty(arg)
                        .ok_or(malformed("an AIR constant argument without a ground type"))?;
                    with alloc = scratch { ground.push(ty); }
                }
                (adts.const_record(key, &ground).ok_or(BuildError::MissingRecord { item: key })?, None)
            }
            ConstKind::Anon(index) => {
                let expr = ExprId(index);
                let record = adts.const_block_record(self.owner, expr, self.args)
                    .ok_or(BuildError::NoConstBlockValue { expr, owner: self.owner })?;
                (record, Some(expr))
            }
            ConstKind::Promoted(index) => {
                let expr = ExprId(index);
                let record = adts.promoted_record(self.owner, expr, self.args)
                    .ok_or(BuildError::NoPromotedValue { expr, owner: self.owner })?;
                (record, Some(expr))
            }
            ConstKind::Scalar { .. }
            | ConstKind::Bytes(_)
            | ConstKind::FnItem { .. }
            | ConstKind::StaticAddr(_)
            | ConstKind::Param(_)
            | ConstKind::CStr(_) => return Err(malformed("an AIR constant without an evaluator record")),
        };
        record.check_for_ptr_size(self.target.ptr_bytes.bytes_u64())
            .map_err(|error| malformed(error.reason()))?;
        Ok(Evaluated { record, expr })
    }

    pub(super) fn evaluated_scalar(&self, constant: ConstDecl, size: usize) -> Result<u128, BuildError> {
        let evaluated = self.evaluated(constant)?;
        let root = evaluated.record.alloc(0)
            .ok_or(malformed("a constant record with no root allocation"))?;
        let Some(bytes) = root.bytes.get(..size).filter(|_| root.relocs.is_empty()) else {
            return Err(malformed("a scalar constant with relocations or insufficient bytes"));
        };
        let mut bits = [0u8; 16];
        bits.get_mut(..size).ok_or(malformed("a scalar constant wider than 128 bits"))?.copy_from_slice(bytes);
        Ok(u128::from_le_bytes(bits))
    }

    pub(super) fn reify_target(&mut self, instance: Instance) -> Result<Instance, BuildError> {
        if self.adts.using_caps(instance, self.layout_cx.ground)?.tracks_caller() {
            crate::reify_shim_instance(instance, self.layout_cx.ground)
        } else {
            Ok(instance)
        }
    }

    fn static_reference<B: Allocator + Clone, S: Sink<B>>(
        &mut self, builder: &mut Builder<B, S>, item: ItemKey,
    ) -> Result<RefId, BuildError> {
        let hash = crate::instance::hash_item_key(item);
        let existing = self.static_slots.find_by(&self.statics, hash, |&key| key == item);
        let place = u32::try_from(existing.unwrap_or(self.statics.len()))
            .map_err(|_| malformed("an AIR function with more than 2^32 static references"))?;
        if existing.is_none() {
            let new_idx = self.statics.len();
            self.statics.push(item);
            self.static_slots.record_push(&self.statics, new_idx, hash, |&key| {
                crate::instance::hash_item_key(key)
            });
        }
        Ok(builder.reference(RefKind::Static, place))
    }

    pub(super) fn emit_const_address<B: Allocator + Clone, S: Sink<B>>(
        &mut self, builder: &mut Builder<B, S>, id: ConstId, constant: ConstDecl,
    ) -> Result<Value, StageBError> {
        let result = (|| {
            if let ConstKind::StaticAddr(item) = constant.kind {
                let key = *self.air_refs.get(item.index())
                    .ok_or(malformed("an AIR static address with no item identity"))?;
                let reference = self.static_reference(builder, key)?;
                return Ok(builder.data_addr(reference));
            }
            let evaluated = self.evaluated(constant)?;
            // A promotion returns the root address directly. Its allocation
            // stores the borrowed value, even when that value is a ZST.
            let mut stored = self.ground_ty(constant.ty)
                .ok_or(malformed("a constant without a ground type"))?;
            let promoted = matches!(constant.kind, ConstKind::Promoted(_));
            if promoted {
                let PNode::Ref(_, pointee) = self.ground_node(stored)? else {
                    return Err(malformed("a promoted borrow without a reference type"));
                };
                stored = pointee;
            }
            let layout = self.layouts.of(stored, &mut self.layout_cx)
                .map_err(crate::shims::layout_error)?;
            let required = self.layouts.get(layout);
            if required.tail != crate::layout::Tail::Sized {
                return Err(BuildError::UnsupportedSig {
                    what: "an unsized constant allocation without pointer metadata",
                });
            }
            let root = evaluated.record.alloc(0)
                .ok_or(malformed("a constant record with no root allocation"))?;
            if root.bytes.len().widen_to::<u64>() < required.size {
                return Err(malformed("a constant record whose root is shorter than its type"));
            }
            if promoted && root.align < required.align {
                return Err(malformed("a promoted allocation under-aligned for its borrowed type"));
            }
            let root = self.emit_const_rows(builder, evaluated, constant.ty)?;
            Ok(builder.data_addr(root))
        })();
        result.map_err(|error| {
            self.failure = Some(error);
            StageBError::MissingConstantData { constant: id }
        })
    }

    fn emit_const_rows<B: Allocator + Clone, S: Sink<B>>(
        &mut self, builder: &mut Builder<B, S>, evaluated: Evaluated<'g>, ty: AirTy,
    ) -> Result<RefId, BuildError> {
        let Evaluated { record, expr } = evaluated;
        let scratch = self.layout_cx.scratch;
        let mut rows = scratch_vec(CapVec::new(), scratch);
        let count = record.allocs();
        let refused = |cause| BuildError::AirStageB(StageBError::LayoutAllocation { ty, cause });
        with alloc = scratch { rows.try_resize(count, Allocation::Unvisited) }.map_err(refused)?;
        *rows.first_mut().ok_or(malformed("a constant without a root row"))? = Allocation::Visiting;
        // Walk dependencies depth-first so every local target has a LIR row
        // when its referring allocation is emitted. A back edge is a cycle.
        let mut pending = scratch_vec(CapVec::new(), scratch);
        with alloc = scratch { pending.try_push((0usize, 0usize)) }.map_err(|e| refused(e.why))?;
        let mut bytes = scratch_vec(CapVec::new(), scratch);
        let mut relocs = scratch_vec(CapVec::new(), scratch);
        while let Some((index, next)) = pending.last_mut() {
            let allocation = record.alloc(*index)
                .ok_or(malformed("a constant's allocation index past its record"))?;
            if let Some(reloc) = allocation.relocs.get(*next) {
                *next += 1;
                if let DataTarget::Local(target) = reloc.target {
                    let target = u32_to_usize(target);
                    let slot = rows.get_mut(target).ok_or(malformed("a local relocation beyond the allocation table"))?;
                    match *slot {
                        Allocation::Unvisited => {
                            *slot = Allocation::Visiting;
                            with alloc = scratch { pending.try_push((target, 0)) }.map_err(|e| refused(e.why))?;
                        }
                        Allocation::Visiting => return Err(BuildError::UnsupportedSig {
                            what: "a constant with a cycle among its allocations",
                        }),
                        Allocation::Emitted(_) => {}
                    }
                }
                continue;
            }
            if allocation.mutable {
                return Err(BuildError::UnsupportedSig { what: "a constant with a mutable allocation" });
            }
            bytes.clear();
            with alloc = scratch { bytes.try_extend_from_slice(allocation.bytes) }.map_err(refused)?;
            relocs.clear();
            with alloc = scratch { relocs.try_reserve(allocation.relocs.len()) }.map_err(refused)?;
            for reloc in allocation.relocs {
                let target = match reloc.target {
                    DataTarget::Local(target) => {
                        let Some(Allocation::Emitted(reference)) = rows.get(u32_to_usize(target)).copied() else {
                            return Err(malformed("a constant allocation emitted before its target"));
                        };
                        reference
                    }
                    DataTarget::Static(item) => self.static_reference(builder, item)?,
                    DataTarget::Fn(key) => {
                        let instance = self.adts.const_fn_instance(key, self.layout_cx.ground)
                            .ok_or(BuildError::NoConstFnInstance { expr, key })?;
                        let target = self.reify_target(instance)?;
                        builder.reference(RefKind::Func, self.reference(target)?)
                    }
                    DataTarget::Vtable(key) => {
                        let table = self.adts.const_vtable_ref(key, self.layout_cx.ground)
                            .ok_or(BuildError::NoConstVtable { expr, key })?;
                        builder.reference(RefKind::Vtable, self.record_vtable(table)?)
                    }
                };
                let addend = take_addend(&mut bytes, reloc.offset)?;
                with alloc = scratch { relocs.push(DataReloc { offset: reloc.offset, target, addend }); }
            }
            let slot = rows.get_mut(*index).ok_or(malformed("a constant row beyond the allocation table"))?;
            *slot = Allocation::Emitted(builder.data(&bytes, u32::from(allocation.align), &relocs));
            pending.pop();
        }
        match rows.first().copied().ok_or(malformed("a constant without a root row"))? {
            Allocation::Emitted(root) => Ok(root),
            Allocation::Unvisited | Allocation::Visiting => {
                Err(malformed("a constant whose root allocation was not emitted"))
            }
        }
    }
}

#[test]
fn constant_addresses_require_native_width_on_both_sides() {
    assert!(check_address_width(PtrBytes::B8, 64).is_ok());
    for (bytes, bits) in [(PtrBytes::B4, 32), (PtrBytes::B4, 64), (PtrBytes::B8, 32)] {
        assert!(matches!(check_address_width(bytes, bits), Err(BuildError::UnsupportedSig { .. })));
    }
}

#[test]
fn packed_addend_is_signed_and_clears_only_its_word() {
    let mut bytes = [1, 0xfe, 0xff, 0xff, 0xff, 0xfe, 0xff, 0xff, 0xff, 2];
    assert!(matches!(take_addend(&mut bytes, 1), Ok(-4_294_967_298)));
    assert_eq!(bytes, [1, 0, 0, 0, 0, 0, 0, 0, 0, 2]);
    let mut short = [1; 4];
    assert!(matches!(take_addend(&mut short, 0), Err(BuildError::Malformed { .. })));
    assert_eq!(short, [1; 4]);
}

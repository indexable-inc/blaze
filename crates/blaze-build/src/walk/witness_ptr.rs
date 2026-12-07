//! Pointer and memory operations on types whose size is supplied by a witness table.

use super::*;
use crate::WitnessBuiltin;

impl<A: Allocator + Copy> Walk<'_, '_, '_, '_, A> {
    /// Find a by-value type backed by this body's witness, including witness enum payloads.
    fn witness_memory_repr(&mut self, e: ExprId, ty: PTy) -> Result<Option<Repr>, BuildError> {
        if self.witness_bounds_spec.0.is_empty() {
            return Ok(None);
        }
        let is_witness = |ty| match self.ground.view().get(ty) {
            Some(PNode::Foreign(key)) => crate::vtable::witness_byval_param_index(*key)
                .is_some_and(|p| self.has_witness_bound_for(p)),
            _ => false,
        };
        let candidate = match self.ground.view().get(ty) {
            Some(PNode::Adt(_, args)) => self.ground.view().list(*args).is_ok_and(|args| args.iter().copied().any(is_witness)),
            _ => is_witness(ty),
        };
        if !candidate {
            return Ok(None);
        }
        let repr = self.repr(ty).map_err(|error| Self::ty_err(e, error))?;
        Ok(match repr {
            Repr::Agg(l) if self.layouts.0[l as usize].shape.dynamic() => Some(repr),
            _ => None,
        })
    }

    /// The memory layout shared with concrete code, as used by size queries and raw pointers.
    pub(super) fn witness_memory_layout(&mut self, e: ExprId, ty: PTy) -> Result<Option<(Repr, Value, Value)>, BuildError> {
        let Some(repr @ Repr::Agg(l)) = self.witness_memory_repr(e, ty)? else { return Ok(None) };
        if matches!(self.layouts.0[l as usize].shape, Shape::WitnessMultiPayloadEnum { .. }) {
            return Err(unsupported(e, "querying a witness multi-payload enum's concrete memory layout"));
        }
        Ok(self.runtime_size_align(repr).map(|(size, align)| (repr, size, align)))
    }

    /// Lower the core wrapper at the call site while the element is still described by the
    /// caller's witness. In particular, keep the same pointer on zero-sized element offsets.
    pub(super) fn witness_builtin_call(
        &mut self,
        e: ExprId,
        instance: Instance,
        args: &[ExprId],
        builtin: WitnessBuiltin,
    ) -> Result<bool, BuildError> {
        use WitnessBuiltin as W;
        let is_owned = matches!(builtin, W::Drop | W::Forget);
        let ty = match builtin {
            W::SizeOf | W::AlignOf => {
                let Ok(&[ty]) = self.ground.view().list(instance.args) else { return Ok(false) };
                ty
            }
            W::Drop | W::Forget => {
                let Some(&arg) = args.first() else { return Ok(false) };
                let ty = self.adjusted_ty(arg)?;
                self.ground_ty(ty).map_err(|error| Self::ty_err(e, error))?
            }
            _ => {
                let Some(&arg) = args.first() else { return Ok(false) };
                let ty = self.adjusted_ty(arg)?;
                let ty = self.ground_ty(ty).map_err(|error| Self::ty_err(e, error))?;
                match self.ground_node(ty).map_err(|error| Self::ty_err(arg, error))? {
                    PNode::Ptr(_, pointee) | PNode::Ref(_, pointee) => pointee,
                    _ => return Ok(false),
                }
            }
        };
        let elem = match self.ground.view().get(ty) {
            Some(PNode::Slice(elem)) if matches!(builtin, W::SizeOfVal | W::AlignOfVal) => *elem,
            _ => ty,
        };
        let (repr, layout) = if is_owned {
            let Some(repr) = self.witness_memory_repr(e, elem)? else { return Ok(false) };
            (repr, None)
        } else {
            let Some((repr, size, align)) = self.witness_memory_layout(e, elem)? else { return Ok(false) };
            (repr, Some((size, align)))
        };

        let v = match (builtin, args, layout) {
            (W::SizeOf, [], Some((size, _))) | (W::AlignOf, [], Some((_, size))) => V::Scalar(size),
            (W::SizeOfVal | W::AlignOfVal, [_], Some((size, align))) => {
                let v = self.pop()?;
                let value = if builtin == W::AlignOfVal {
                    align
                } else if elem != ty {
                    let at = self.place_any(v)?;
                    let len = self.b.load(Ty::I64, Flags::NONE, at.0, at.1 + 8, MemAttrs::aligned(3));
                    self.b.binary(Op::Mul, Flags::NONE, len, size)
                } else {
                    size
                };
                self.end_temp_val(v);
                V::Scalar(value)
            }
            (W::PtrAdd | W::PtrSub | W::PtrOffset, [_, _], Some((size, _))) => {
                let delta = self.pop()?;
                let delta = self.scalar(delta, Ty::I64)?;
                let base = self.pop()?;
                let base = self.scalar(base, Ty::PTR)?;
                let bytes = self.b.binary(Op::Mul, Flags::NONE, delta, size);
                let bytes = if builtin == W::PtrSub {
                    let zero = self.b.iconst(Ty::I64, 0);
                    self.b.binary(Op::Sub, Flags::NONE, zero, bytes)
                } else {
                    bytes
                };
                V::Scalar(self.b.ptr_add(Flags::INBOUNDS, base, bytes))
            }
            (W::PtrRead, [_], Some(_)) => {
                let src = self.pop()?;
                let src = self.scalar(src, Ty::PTR)?;
                let dst = self.temp(repr);
                self.copy(repr, (src, 0), dst)?;
                V::Place(dst.0, dst.1)
            }
            (W::PtrWrite, [_, _], Some(_)) => {
                let value = self.pop()?;
                let dst = self.pop()?;
                let dst = self.scalar(dst, Ty::PTR)?;
                self.store(value, repr, (dst, 0))?;
                self.end_temp_val(value);
                V::None
            }
            (W::Copy | W::CopyNonoverlapping, [_, _, _], Some((size, _))) => {
                let count = self.pop()?;
                let count = self.scalar(count, Ty::I64)?;
                let dst = self.pop()?;
                let dst = self.scalar(dst, Ty::PTR)?;
                let src = self.pop()?;
                let src = self.scalar(src, Ty::PTR)?;
                let bytes = self.b.binary(Op::Mul, Flags::NONE, count, size);
                let op = if builtin == W::Copy { Op::Memmove } else { Op::Memcpy };
                self.b.bulk(op, Flags::NONE, dst, src, bytes, MemAttrs::aligned(0));
                V::None
            }
            (W::DropInPlace, [_], Some(_)) => {
                let ptr = self.pop()?;
                let ptr = self.scalar(ptr, Ty::PTR)?;
                self.drop_at(ty, (ptr, 0))?;
                V::None
            }
            (W::Drop | W::Forget, [_], None) => {
                let value = self.pop()?;
                if builtin == W::Drop {
                    let at = self.place(value, repr)?;
                    self.drop_at(ty, at)?;
                }
                self.end_temp_val(value);
                V::None
            }
            _ => return Err(malformed("a core witness builtin with a mismatched signature")),
        };
        let owned = if builtin == W::PtrRead { self.owned_arg(repr) } else { None };
        self.push_val(v, owned);
        Ok(true)
    }
}

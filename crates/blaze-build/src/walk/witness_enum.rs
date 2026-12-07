//! Runtime storage of enums holding an erased witness value.

use super::*;
use crate::vtable::{
    WITNESS_ALIGN_OFFSET, WITNESS_EXTRA_INHABITANTS_OFFSET, WITNESS_GET_TAG_OFFSET, WITNESS_SIZE_OFFSET,
    WITNESS_STORE_TAG_OFFSET,
};

#[derive(Clone, Copy)]
pub(super) enum PayloadLayout {
    Empty,
    Concrete { size: u64, align: u8 },
    Witness(u32),
}

impl<A: Allocator + Copy> Walk<'_, '_, '_, '_, A> {
    pub(super) fn layout_witness_enum(&mut self, g: PTy, parts: &[(Name, PTy)], ends: &[u32]) -> Result<(), TyErr> {
        let [middle, end] = *ends else { return Err(TyErr::Malformed("a witness enum without two variants")) };
        let refuse = || TyErr::Unsupported("a witness enum variant with a payload other than one sized field");
        let mut payloads = [PayloadLayout::Empty; 2];
        let mut fields = [None; 2];
        for (i, range) in [0..middle as usize, middle as usize..end as usize].into_iter().enumerate() {
            let [(name, ty)] = parts[range.clone()] else {
                if range.is_empty() {
                    continue;
                }
                return Err(refuse());
            };
            let repr = self.repr(ty)?;
            fields[i] = Some((name, ty, repr));
            payloads[i] = if let Some(param) = self.witness_byval_param(repr) {
                PayloadLayout::Witness(param)
            } else {
                if self.dynamic_repr(repr) {
                    return Err(refuse());
                }
                let id = self.ls_of(ty)?;
                let l = self.ls.get(id);
                if l.tail != Tail::Sized || l.uninhabited {
                    return Err(refuse());
                }
                if l.size == 0 && l.align == 0 && !self.repr_needs_drop(repr) {
                    PayloadLayout::Empty
                } else {
                    PayloadLayout::Concrete { size: l.size, align: l.align }
                }
            };
        }
        let first = self.layout_variants.0.len() as u32;
        let shape = match payloads {
            [PayloadLayout::Witness(param_index), PayloadLayout::Empty] => Shape::WitnessSinglePayloadEnum { first, param_index, payload_variant: 0 },
            [PayloadLayout::Empty, PayloadLayout::Witness(param_index)] => Shape::WitnessSinglePayloadEnum { first, param_index, payload_variant: 1 },
            [PayloadLayout::Witness(_), _] | [_, PayloadLayout::Witness(_)] => Shape::WitnessMultiPayloadEnum { first, payloads },
            _ => return Err(refuse()),
        };
        for field in fields {
            let start = self.layout_fields.0.len() as u32;
            with alloc = self.cap_alloc {
                if let Some((name, ty, repr)) = field {
                    self.layout_fields.0.push((name, 0, repr));
                    self.layout_field_tys.0.push(ty);
                }
                self.layout_variants.0.push((start, u32::from(field.is_some())));
            }
        }
        with alloc = self.cap_alloc {
            self.layouts.0.push(Layout {
                id: LayoutId(u32::MAX),
                ty: g,
                size: 0,
                align: 0,
                leaves: u64::MAX,
                shape,
                needs_drop: true,
                placed: true,
                drop_fn: None,
                is_union: false,
            });
        }
        Ok(())
    }

    pub(super) fn dynamic_repr(&self, repr: Repr) -> bool {
        matches!(repr, Repr::Agg(l) if self.layouts.0[l as usize].shape.dynamic())
    }

    fn payload_size_align(&mut self, layout: PayloadLayout) -> Option<(Value, Value)> {
        Some(match layout {
            PayloadLayout::Witness(param) => {
                let witness = self.witness_val_for_opt(param)?;
                let size = self.b.load(Ty::I64, Flags::NONE, witness, WITNESS_SIZE_OFFSET, MemAttrs::aligned(3));
                let align = self.b.load(Ty::I64, Flags::NONE, witness, WITNESS_ALIGN_OFFSET, MemAttrs::aligned(3));
                (size, align)
            }
            PayloadLayout::Concrete { size, align } => {
                (self.b.iconst(Ty::I64, u128::from(size)), self.b.iconst(Ty::I64, 1u128 << align))
            }
            PayloadLayout::Empty => (self.b.iconst(Ty::I64, 0), self.b.iconst(Ty::I64, 1)),
        })
    }

    pub(super) fn runtime_size_align(&mut self, repr: Repr) -> Option<(Value, Value)> {
        let Repr::Agg(l) = repr else { return None };
        let shape = self.layouts.0[l as usize].shape;
        if let Shape::WitnessByVal { param_index } = shape {
            return self.payload_size_align(PayloadLayout::Witness(param_index));
        }
        let (payload_size, align, payload_off) = self.runtime_enum_payload(shape)?;
        // Every layout is a multiple of its own alignment, but the wider of two payload
        // sizes need not be a multiple of their maximum alignment.
        let end = self.b.binary(Op::Add, Flags::NONE, payload_off, payload_size);
        let one = self.b.iconst(Ty::I64, 1);
        let mask = self.b.binary(Op::Sub, Flags::NONE, align, one);
        let padded = self.b.binary(Op::Add, Flags::NONE, end, mask);
        let zero = self.b.iconst(Ty::I64, 0);
        let neg_align = self.b.binary(Op::Sub, Flags::NONE, zero, align);
        let size = self.b.binary(Op::And, Flags::NONE, padded, neg_align);
        Some((size, align))
    }

    /// The backing payload's byte size, byte alignment, and byte offset inside the enum.
    fn runtime_enum_payload(&mut self, shape: Shape) -> Option<(Value, Value, Value)> {
        Some(match shape {
            Shape::WitnessSinglePayloadEnum { param_index, .. } => {
                let witness = self.witness_val_for_opt(param_index)?;
                let (size, align) = self.payload_size_align(PayloadLayout::Witness(param_index))?;
                let extra = self.b.load(Ty::I64, Flags::NONE, witness, WITNESS_EXTRA_INHABITANTS_OFFSET, MemAttrs::aligned(3));
                let zero = self.b.iconst(Ty::I64, 0);
                let has_niche = self.b.icmp(IntCond::Ne, extra, zero);
                let off = self.b.select(Flags::NONE, has_niche, zero, align);
                (size, align, off)
            }
            Shape::WitnessMultiPayloadEnum { payloads: [left, right], .. } => {
                let (left_size, left_align) = self.payload_size_align(left)?;
                let (right_size, right_align) = self.payload_size_align(right)?;
                let bigger_size = self.b.icmp(IntCond::Ugt, left_size, right_size);
                let bigger_align = self.b.icmp(IntCond::Ugt, left_align, right_align);
                let size = self.b.select(Flags::NONE, bigger_size, left_size, right_size);
                let align = self.b.select(Flags::NONE, bigger_align, left_align, right_align);
                (size, align, align)
            }
            _ => return None,
        })
    }

    pub(super) fn variant_field_place(&mut self, l: u32, row: u32, at: (Value, i32)) -> Result<(Value, i32), BuildError> {
        let shape = self.layouts.0[l as usize].shape;
        let (_, off, _) = self.layout_fields.0[row as usize];
        if shape.witness_enum() {
            if let Shape::WitnessSinglePayloadEnum { first, payload_variant, .. } = shape
                && row != self.layout_variants.0[(first + payload_variant) as usize].0
            {
                // An alignment-one ZST in the empty variant has no storage.
                return Ok(at);
            }
            let (_, _, off) = self.runtime_enum_payload(shape).ok_or(malformed("a witness enum missing its layout witness"))?;
            let base = self.address(at);
            return Ok((self.b.ptr_add(Flags::NONE, base, off), 0));
        }
        let off = i32::try_from(i64::from(at.1) + i64::from(off)).map_err(|_| malformed("a variant field past an i32 offset"))?;
        Ok((at.0, off))
    }

    pub(super) fn variant_case(&self, l: u32, variant: u32) -> Result<u128, BuildError> {
        match self.layouts.0[l as usize].shape {
            Shape::Enum { id, .. } => self.discriminant_case(id, variant),
            shape if shape.witness_enum() => Ok(u128::from(variant)),
            _ => Err(malformed("a discriminant case of other than an enum")),
        }
    }

    pub(super) fn read_variant_discriminant(&mut self, l: u32, at: (Value, i32)) -> Result<Value, BuildError> {
        let tag = match self.layouts.0[l as usize].shape {
            Shape::Enum { id, .. } => return self.read_discriminant(id, at),
            Shape::WitnessSinglePayloadEnum { param_index, payload_variant, .. } => {
                let witness = self.witness_val_for(param_index)?;
                let get_tag = self.b.load(Ty::PTR, Flags::NONE, witness, WITNESS_GET_TAG_OFFSET, MemAttrs::aligned(3));
                let addr = self.address(at);
                let payload = self.b.iconst(Ty::I32, u128::from(payload_variant));
                let sig = self.b.sig(Conv::C, Variadic::No, &[Param::of(Ty::PTR), Param::of(Ty::I32)], &[Param::of(Ty::I32)]);
                self.b.call_indirect(Flags::NONE, get_tag, sig, &[addr, payload])
            }
            Shape::WitnessMultiPayloadEnum { .. } => self.b.load(Ty::I8, Flags::NONE, at.0, at.1, MemAttrs::aligned(0)),
            _ => return Err(malformed("a discriminant read of other than an enum")),
        };
        Ok(self.b.convert(Op::Zext, Flags::NONE, Ty::I64, tag))
    }

    pub(super) fn write_variant_tag(&mut self, l: u32, id: Option<LayoutId>, variant: u32, at: (Value, i32)) -> Result<(), BuildError> {
        match self.layouts.0[l as usize].shape {
            Shape::WitnessSinglePayloadEnum { param_index, payload_variant, .. } => {
                let witness = self.witness_val_for(param_index)?;
                let store_tag = self.b.load(Ty::PTR, Flags::NONE, witness, WITNESS_STORE_TAG_OFFSET, MemAttrs::aligned(3));
                let addr = self.address(at);
                let variant = self.b.iconst(Ty::I32, u128::from(variant));
                let payload = self.b.iconst(Ty::I32, u128::from(payload_variant));
                let sig = self.b.sig(Conv::C, Variadic::No, &[Param::of(Ty::PTR), Param::of(Ty::I32), Param::of(Ty::I32)], &[]);
                self.b.call_indirect(Flags::NONE, store_tag, sig, &[addr, variant, payload]);
            }
            Shape::WitnessMultiPayloadEnum { .. } => {
                let tag = self.b.iconst(Ty::I8, u128::from(variant));
                self.b.store(Flags::NONE, tag, at.0, at.1, MemAttrs::aligned(0));
            }
            _ => self.write_tag(id, variant, at),
        }
        Ok(())
    }
}

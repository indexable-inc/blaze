use core::alloc::Allocator;

use blaze_air::tys::{
    AirTy, Callee, ConstKind, ItemId, PortableTy, PortableTys, Range, RefEntry, ref_kind,
};
use blaze_own::{Alloc, LinearGuard, Vec, replace_linear};
use blaze_typeck::infer::assoc_def;
use blaze_typeck::{FloatTy, IntTy, ItemKey, List, Mutbl, PNode, PTy, UintTy};

use super::{Lower, guard, ix, malformed};
use crate::BuildError;

impl<'a, A: Allocator + Copy> Lower<'a, '_, '_, '_, '_, '_, '_, A> {
    pub(super) fn air_type(&mut self, ground: PTy) -> Result<AirTy, BuildError> using alloc: Alloc<'a>
    {
        self.convert_type(ground, 0)
    }

    fn convert_type(&mut self, ground: PTy, depth: u32) -> Result<AirTy, BuildError>
using alloc: Alloc<'a> {
        if let Some(air) = self.air_types.get(ground) {
            return Ok(air);
        }
        if depth == 256 {
            return Err(BuildError::UnsupportedSig { what: "AIR type nesting exceeds 256 levels" });
        }
        let node =
            self.subst.ground.view().node(ground).map_err(|_| malformed("ground AIR type"))?;
        let depth = depth + 1;
        let ty = match node {
            PNode::Bool => PortableTy::Bool,
            PNode::Char => PortableTy::Char,
            PNode::Never => PortableTy::Never,
            PNode::Str => PortableTy::Str,
            PNode::Int(ty) => match ty {
                IntTy::I8 => PortableTy::I8,
                IntTy::I16 => PortableTy::I16,
                IntTy::I32 => PortableTy::I32,
                IntTy::I64 => PortableTy::I64,
                IntTy::I128 => PortableTy::I128,
                IntTy::Isize => PortableTy::Isize,
                IntTy::Bits(w) => PortableTy::BitInt { signed: true, bits: w.get() },
            },
            PNode::Uint(ty) => match ty {
                UintTy::U8 => PortableTy::U8,
                UintTy::U16 => PortableTy::U16,
                UintTy::U32 => PortableTy::U32,
                UintTy::U64 => PortableTy::U64,
                UintTy::U128 => PortableTy::U128,
                UintTy::Usize => PortableTy::Usize,
                UintTy::Bits(w) => PortableTy::BitInt { signed: false, bits: w.get() },
            },
            PNode::Float(ty) => match ty {
                FloatTy::F16 => PortableTy::F16,
                FloatTy::F32 => PortableTy::F32,
                FloatTy::F64 => PortableTy::F64,
                FloatTy::F128 => PortableTy::F128,
            },
            PNode::Tuple(list) => {
                let fields = self.type_list(list, depth)?;
                if fields.is_empty() { PortableTy::Unit } else { PortableTy::Tuple(fields) }
            }
            PNode::Record(schema, list) => {
                PortableTy::Record { schema: schema.0, fields: self.type_list(list, depth)? }
            }
            PNode::Union(list) => PortableTy::Union(self.type_list(list, depth)?),
            PNode::Ref(mutbl, ty) => {
                let pointee = self.convert_type(ty, depth)?;
                match mutbl {
                    Mutbl::Not => PortableTy::SharedRef(pointee),
                    Mutbl::Mut => PortableTy::MutRef(pointee),
                }
            }
            PNode::Ptr(mutbl, ty) => {
                let pointee = self.convert_type(ty, depth)?;
                match mutbl {
                    Mutbl::Not => PortableTy::RawConst(pointee),
                    Mutbl::Mut => PortableTy::RawMut(pointee),
                }
            }
            PNode::OutRef(ty) => PortableTy::OutRef(self.convert_type(ty, depth)?),
            PNode::Slice(ty) => PortableTy::Slice(self.convert_type(ty, depth)?),
            PNode::Array(ty, len) => {
                let elem = self.convert_type(ty, depth)?;
                match self.subst.ground.view().node(len) {
                    Ok(PNode::ConstValue { bits, .. }) => PortableTy::Array(
                        elem,
                        u64::try_from(bits).map_err(|_| malformed("array length past u64"))?,
                    ),
                    Ok(PNode::ConstParam(_)) => {
                        PortableTy::ArrayGeneric(elem, self.convert_type(len, depth)?)
                    }
                    _ => return Err(malformed("an AIR array length without a value or parameter")),
                }
            }
            PNode::Pat(ty, list) => PortableTy::Pattern {
                base: self.convert_type(ty, depth)?,
                members: self.type_list(list, depth)?,
            },
            PNode::Adt(item, args) => PortableTy::Adt {
                item: self.item(item, ref_kind::ADT)?,
                args: self.type_list(args, depth)?,
            },
            PNode::FnDef(item, args) => PortableTy::FnDef {
                item: self.item(item, ref_kind::FN)?,
                args: self.type_list(args, depth)?,
            },
            PNode::FnPtr(list, header) => {
                PortableTy::FnPtr { sig: self.type_list(list, depth)?, header: header.bits() }
            }
            PNode::Closure { owner, ordinal, args } => PortableTy::Closure {
                item: self.item(owner, ref_kind::CLOSURE_OWNER)?,
                ordinal,
                args: self.type_list(args, depth)?,
            },
            PNode::Coroutine { owner, ordinal, args } => PortableTy::Coroutine {
                item: self.item(owner, ref_kind::COROUTINE_OWNER)?,
                ordinal,
                args: self.type_list(args, depth)?,
            },
            PNode::Future(expr, output, interior) => PortableTy::Future {
                ordinal: expr.0,
                env: self.convert_type(interior, depth)?,
                output: self.convert_type(output, depth)?,
            },
            PNode::Param(index) => PortableTy::Param(index),
            PNode::ConstParam(index) => PortableTy::ConstParam(index),
            PNode::ConstValue { ty, bits } => {
                let ty = self.convert_type(ty, depth)?;
                let id = self.air.0.tys.push_const(ty, bits);
                self.ground_types.push(ground);
                self.air_types.set(ground, id);
                return Ok(id);
            }
            PNode::Dynamic(list) => PortableTy::DynTrait(self.type_list(list, depth)?),
            PNode::ExTrait(item, args) => PortableTy::ExTrait {
                item: self.item(item, ref_kind::TRAIT)?,
                args: self.type_list(args, depth)?,
            },
            PNode::ExProj { trait_, name, args, term } => PortableTy::ExProjection {
                item: self.item(ItemKey(assoc_def(trait_, name)), ref_kind::TRAIT)?,
                args: self.type_list(args, depth)?,
                term: self.convert_type(term, depth)?,
            },
            PNode::ExAuto(item) => PortableTy::ExAuto(self.item(item, ref_kind::TRAIT)?),
            PNode::Alias { trait_, name, args } => PortableTy::Alias {
                item: self.item(trait_, ref_kind::TRAIT)?,
                member: self.item(ItemKey(assoc_def(trait_, name)), ref_kind::TRAIT)?,
                args: self.type_list(args, depth)?,
            },
            PNode::Opaque(item, args) => PortableTy::Opaque {
                item: self.item(item, ref_kind::OPAQUE)?,
                args: self.type_list(args, depth)?,
            },
            PNode::Foreign(item) => PortableTy::Foreign(self.item(item, ref_kind::FOREIGN)?),
            PNode::Infer | PNode::Error => {
                return Err(BuildError::UnsupportedType {
                    expr: self.body.root,
                    what: "an unresolved or erroneous type in AIR",
                });
            }
        };
        let air = self.air.0.tys.push(ty);
        self.ground_types.push(ground);
        self.air_types.set(ground, air);
        Ok(air)
    }

    pub(super) fn type_list(&mut self, list: List, depth: u32) -> Result<Range, BuildError>
using alloc: Alloc<'a> {
        let view = self.subst.ground.view();
        let list = view.list(list).map_err(|_| malformed("ground AIR type list"))?;
        let mut ground = Vec::new_in(self.backing);
        ground.extend_from_slice(list);
        let mut children = Vec::new_in(self.backing);
        for &ty in &ground {
            children.push(self.convert_type(ty, depth)?);
        }
        Ok(self.air.0.tys.push_list(&children))
    }

    pub(super) fn item(&mut self, key: ItemKey, kind: u16) -> Result<ItemId, BuildError>
using alloc: Alloc<'a> {
        let hash = crate::instance::hash_item_key(key);
        if let Some(i) = self.ref_slots.find_by(&self.refs, hash, |&item| item == key) {
            return Ok(ItemId(ix(i)?));
        }
        let idx = self.refs.len();
        let id = ItemId(ix(idx)?);
        self.refs.push(key);
        self.ref_slots.record_push(&self.refs, idx, hash, |&item| {
            crate::instance::hash_item_key(item)
        });
        self.air.0.refs.push(RefEntry::new(
            blaze_ids::Fingerprint(key.0),
            Range::EMPTY,
            0,
            kind,
            0,
        ));
        Ok(id)
    }

    pub(super) fn finish_refs(&mut self) -> Result<(), BuildError> using alloc: Alloc<'a>
    {
        if self.refs.windows(2).all(|pair| pair[0].0 < pair[1].0) {
            return Ok(());
        }
        let mut ordered = Vec::new_in(self.backing);
        ordered.extend(self.air.0.refs.iter().copied().enumerate());
        ordered.sort_unstable_by_key(|(_, entry)| entry.fingerprint().0);
        let mut remap = Vec::new_in(self.backing);
        remap.resize(ordered.len(), ItemId(0));
        for (now, &(old, row)) in ordered.iter().enumerate() {
            remap[old] = ItemId(ix(now)?);
            self.air.0.refs[now] = row;
            self.refs[now] = ItemKey(row.fingerprint().0);
        }
        self.ref_slots.clear();
        let item = |id: ItemId| remap[id.index()];
        let mut tys = guard(PortableTys::new(), alloc);
        let old = self.air.0.tys.view();
        let mut list = Vec::new_in(self.backing);
        list.extend(old.list_words().iter().copied().map(AirTy));
        tys.0.push_list(&list);
        for at in 0..old.len() {
            let ty = old.get(AirTy(ix(at)?)).ok_or(malformed("an encoded AIR type"))?;
            let ty = match ty {
                PortableTy::Adt { item: id, args } => PortableTy::Adt { item: item(id), args },
                PortableTy::FnDef { item: id, args } => PortableTy::FnDef { item: item(id), args },
                PortableTy::Closure { item: id, ordinal, args } => {
                    PortableTy::Closure { item: item(id), ordinal, args }
                }
                PortableTy::Coroutine { item: id, ordinal, args } => {
                    PortableTy::Coroutine { item: item(id), ordinal, args }
                }
                PortableTy::Opaque { item: id, args } => {
                    PortableTy::Opaque { item: item(id), args }
                }
                PortableTy::Alias { item: id, member, args } => {
                    PortableTy::Alias { item: item(id), member: item(member), args }
                }
                PortableTy::ExTrait { item: id, args } => {
                    PortableTy::ExTrait { item: item(id), args }
                }
                PortableTy::ExProjection { item: id, args, term } => {
                    PortableTy::ExProjection { item: item(id), args, term }
                }
                PortableTy::ExAuto(id) => PortableTy::ExAuto(item(id)),
                PortableTy::Foreign(id) => PortableTy::Foreign(item(id)),
                PortableTy::ConstValue { ty, bits } => {
                    tys.0.push_const(ty, old.const_bits(bits).ok_or(malformed("AIR const bits"))?);
                    continue;
                }
                ty @ (PortableTy::Unit
                | PortableTy::Bool
                | PortableTy::Char
                | PortableTy::Never
                | PortableTy::I8
                | PortableTy::I16
                | PortableTy::I32
                | PortableTy::I64
                | PortableTy::I128
                | PortableTy::Isize
                | PortableTy::U8
                | PortableTy::U16
                | PortableTy::U32
                | PortableTy::U64
                | PortableTy::U128
                | PortableTy::Usize
                | PortableTy::BitInt { .. }
                | PortableTy::F16
                | PortableTy::F32
                | PortableTy::F64
                | PortableTy::F128
                | PortableTy::Str
                | PortableTy::SharedRef(_)
                | PortableTy::MutRef(_)
                | PortableTy::RawConst(_)
                | PortableTy::RawMut(_)
                | PortableTy::OutRef(_)
                | PortableTy::Slice(_)
                | PortableTy::Array(..)
                | PortableTy::ArrayGeneric(..)
                | PortableTy::Tuple(_)
                | PortableTy::FnPtr { .. }
                | PortableTy::Future { .. }
                | PortableTy::DynTrait(_)
                | PortableTy::Param(_)
                | PortableTy::ConstParam(_)
                | PortableTy::Record { .. }
                | PortableTy::Union(_)
                | PortableTy::Pattern { .. }
                | PortableTy::Capability(_)
                | PortableTy::Secret(_)) => ty,
            };
            tys.0.push(ty);
        }
        use blaze_own::DropWith;
        let (tys, _) = LinearGuard::dismiss(tys);
        replace_linear(&mut self.air.0.tys, tys).drop_with(alloc);
        for callee in self.air.0.callees.iter_mut() {
            *callee = match *callee {
                Callee::FnItem { item: id, args } => Callee::FnItem { item: item(id), args },
                Callee::Method { item: id, args } => Callee::Method { item: item(id), args },
                Callee::Intrinsic { item: id, args } => Callee::Intrinsic { item: item(id), args },
                row @ (Callee::Value(_) | Callee::WitnessMethod { .. }) => row,
            };
        }
        for constant in self.air.0.consts.iter_mut() {
            constant.kind = match constant.kind {
                ConstKind::Item { item: id, args } => ConstKind::Item { item: item(id), args },
                ConstKind::FnItem { item: id, args } => ConstKind::FnItem { item: item(id), args },
                ConstKind::StaticAddr(id) => ConstKind::StaticAddr(item(id)),
                kind @ (ConstKind::Scalar { .. }
                | ConstKind::Bytes(_)
                | ConstKind::Promoted(_)
                | ConstKind::Anon(_)
                | ConstKind::Param(_)
                | ConstKind::CStr(_)) => kind,
            };
        }
        for reference in self.air.0.lir.refs.iter_mut() {
            if reference.kind == blaze_lir::func::RefKind::Static as u32 {
                reference.place = item(ItemId(reference.place)).0;
            }
        }
        Ok(())
    }
}

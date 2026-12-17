use core::alloc::Allocator;

use blaze_typeck::typed_body::{
    AirTy, Callee, ConstKind, ItemId, PortableTy, Range, RefEntry, ref_kind,
};
use blaze_own::{Alloc, cap::Vec};
use blaze_typeck::infer::assoc_def;
use blaze_typeck::{FloatTy, IntTy, ItemKey, List, Mutbl, PNode, PTy, UintTy};

use super::{BuildError, Lower, exec_mode, hash_item_key, ix, malformed};

// PortableTys is append-only. Encode the prefix immediately and keep only the suffix
// starting at the first item reference editable until canonical ItemIds are known.
pub(super) enum PendingType {
    Node(PortableTy),
    Const { ty: AirTy, ground: PTy },
}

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
        if depth >= 256 {
            return Err(BuildError::UnsupportedSig { what: "AIR type nesting exceeds 256 levels" });
        }
        let node =
            self.subst.ground.view().node(ground).map_err(|_| malformed("ground AIR type"))?;
        let depth = depth + 1;
        let mut ty = match node {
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
                let length = self.subst.ground.view().node(len);
                if let Ok(PNode::ConstValue { bits, .. }) = length {
                    PortableTy::Array(
                        elem,
                        u64::try_from(bits).map_err(|_| malformed("array length past u64"))?,
                    )
                } else if matches!(length, Ok(PNode::ConstParam(_))) {
                    PortableTy::ArrayGeneric(elem, self.convert_type(len, depth)?)
                } else {
                    return Err(malformed("an AIR array length without a value or parameter"));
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
                let id = if self.work.0.pending_types.is_empty() {
                    self.air.0.tys.push_const(ty, bits)
                } else {
                    self.work.0.pending_types.push(PendingType::Const { ty, ground });
                    AirTy(ix(self.ground_types.len())?)
                };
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
        let air = if self.work.0.pending_types.is_empty() && type_items(&mut ty).is_none() {
            self.air.0.tys.push(ty)
        } else {
            self.work.0.pending_types.push(PendingType::Node(ty));
            AirTy(ix(self.ground_types.len())?)
        };
        self.ground_types.push(ground);
        self.air_types.set(ground, air);
        Ok(air)
    }

    pub(super) fn type_list(&mut self, list: List, depth: u32) -> Result<Range, BuildError>
using alloc: Alloc<'a> {
        // Recursive conversions can append their own lists before this range starts.
        // Read one ground handle at a time so no borrow crosses the conversion.
        let mark = self.work.0.type_children.len();
        for index in 0..self.ground_list(list)?.len() {
            let ty = *self.ground_list(list)?.get(index).ok_or(malformed("a ground AIR type list element"))?;
            let child = self.convert_type(ty, depth)?;
            self.work.0.type_children.push(child);
        }
        let children = self.work.0.type_children.get(mark..).ok_or(malformed("a nested AIR type list"))?;
        let range = self.air.0.tys.push_list(children);
        self.work.0.type_children.truncate(mark);
        Ok(range)
    }

    fn ground_list(&self, list: List) -> Result<&[PTy], BuildError> {
        self.subst.ground.view().list(list).map_err(|_| malformed("ground AIR type list"))
    }

    pub(super) fn item(&mut self, key: ItemKey, kind: u16) -> Result<ItemId, BuildError>
using alloc: Alloc<'a> {
        let hash = hash_item_key(key);
        if let Some(i) = self.ref_slots.find_by(&self.refs, hash, |&item| item == key) {
            return Ok(ItemId(ix(i)?));
        }
        // Ref slots deduplicate by key, so an owner reference can precede a direct
        // call to the same function. Validate the mode on its first insertion.
        if matches!(kind, ref_kind::FN | ref_kind::METHOD | ref_kind::INTRINSIC
            | ref_kind::CLOSURE_OWNER | ref_kind::COROUTINE_OWNER)
        {
            exec_mode(self.adts.fn_sig_meta(key).fn_mode)?;
        }
        let idx = self.refs.len();
        let id = ItemId(ix(idx)?);
        self.refs.push(key);
        self.ref_slots.record_push(&self.refs, idx, hash, |&item| {
            hash_item_key(item)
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
        if !self.refs.windows(2).all(|pair| matches!(pair, [a, b] if a.0 < b.0)) {
            self.canonicalize_refs()?;
        }
        // Append in discovery order so both type handles and const payload indices
        // agree with the already encoded prefix and the final type lists.
        for pending in self.work.0.pending_types.iter() {
            match pending {
                PendingType::Node(ty) => {
                    self.air.0.tys.push(*ty);
                }
                PendingType::Const { ty, ground } => {
                    let Ok(PNode::ConstValue { bits, .. }) = self.subst.ground.view().node(*ground) else {
                        return Err(malformed("AIR const bits"));
                    };
                    self.air.0.tys.push_const(*ty, bits);
                }
            }
        }
        Ok(())
    }

    fn canonicalize_refs(&mut self) -> Result<(), BuildError> using alloc: Alloc<'a> {
        self.air.0.refs.sort_unstable_by_key(|row| row.fingerprint().0);
        let mut remap = super::scratch(Vec::new(), alloc);
        remap.resize(self.refs.len(), ItemId(0));
        for (now, row) in self.air.0.refs.iter().enumerate() {
            let key = ItemKey(row.fingerprint().0);
            let old = self
                .ref_slots
                .find_by(&self.refs, hash_item_key(key), |&item| item == key)
                .ok_or(malformed("a missing AIR reference"))?;
            *remap.get_mut(old).ok_or(malformed("an AIR reference remap index"))? = ItemId(ix(now)?);
        }
        for (now, row) in self.air.0.refs.iter().enumerate() {
            *self.refs.get_mut(now).ok_or(malformed("an AIR reference index"))? = ItemKey(row.fingerprint().0);
        }
        self.ref_slots.clear();
        let item = |id: ItemId| remap.get(id.index()).copied().ok_or(malformed("an unmapped AIR item"));
        for pending in self.work.0.pending_types.iter_mut() {
            if let PendingType::Node(ty) = pending {
                if let Some((id, member)) = type_items(ty) {
                    *id = item(*id)?;
                    if let Some(member) = member {
                        *member = item(*member)?;
                    }
                }
            }
        }
        for callee in self.air.0.callees.iter_mut() {
            *callee = match *callee {
                Callee::FnItem { item: id, args } => Callee::FnItem { item: item(id)?, args },
                Callee::Method { item: id, args } => Callee::Method { item: item(id)?, args },
                Callee::Intrinsic { item: id, args } => Callee::Intrinsic { item: item(id)?, args },
                row @ (Callee::Value(_) | Callee::WitnessMethod { .. }) => row,
            };
        }
        for constant in self.air.0.consts.iter_mut() {
            constant.kind = match constant.kind {
                ConstKind::Item { item: id, args } => ConstKind::Item { item: item(id)?, args },
                ConstKind::FnItem { item: id, args } => ConstKind::FnItem { item: item(id)?, args },
                ConstKind::StaticAddr(id) => ConstKind::StaticAddr(item(id)?),
                kind @ (ConstKind::Scalar { .. }
                | ConstKind::Bytes(_)
                | ConstKind::Promoted(_)
                | ConstKind::Anon(_)
                | ConstKind::Param(_)
                | ConstKind::CStr(_)) => kind,
            };
        }
        for reference in self.air.0.lir.refs.iter_mut() {
            if blaze_lir::func::RefKind::from_word(reference.kind) == Some(blaze_lir::func::RefKind::Static) {
                reference.place = item(ItemId(reference.place))?.0;
            }
        }
        Ok(())
    }
}

fn type_items(ty: &mut PortableTy) -> Option<(&mut ItemId, Option<&mut ItemId>)> {
    match ty {
        PortableTy::Alias { item, member, .. } => Some((item, Some(member))),
        PortableTy::Adt { item, .. }
        | PortableTy::FnDef { item, .. }
        | PortableTy::Closure { item, .. }
        | PortableTy::Coroutine { item, .. }
        | PortableTy::Opaque { item, .. }
        | PortableTy::ExTrait { item, .. }
        | PortableTy::ExProjection { item, .. }
        | PortableTy::ExAuto(item)
        | PortableTy::Foreign(item) => Some((item, None)),
        PortableTy::Unit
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
        | PortableTy::Secret(_)
        | PortableTy::ConstValue { .. } => None,
    }
}

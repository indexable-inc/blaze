//! Trait impl buckets, inherent impl buckets, trait definitions, and associated-item indices for
//! Stage-1 `blaze-bootstrap`.
//!
//! Materializes `TraitImplIndex` answers for borrowed lookup and files inherent impl members
//! under `(Shape, Name)`. Trait fingerprints use `blaze_impls::trait_mark`.

use blaze_build::vtable::{MethodDispatch, ObjectMethod, ObjectSuper, ObjectTrait};
use blaze_hash::{FixedState, Map, MapOpts};
use blaze_id::ItemKey as ScopeItemKey;
use blaze_ids::{ContentId, Hasher};
use blaze_impls::trait_mark;
use blaze_own::{Alloc, DropWith, LinearGuard, cap};
use blaze_ty::{ImplId, ImplSlice, SelfShapeKey, TraitId, TraitImplIndexBuilder};
use blaze_typeck::dyn_compat::{MemberFacts, MemberShape, MemberVerdict, Receiver, member_verdict};
use blaze_typeck::infer::item_key;
use blaze_typeck::{
    ArgsAfterSelf, AssocGenerics, AssocItem, AssocKind, AssocParent, AssocTyDef, FloatTy, ImplHeader,
    ImplPolarity, IntTy, ItemKey, LangItem, Mutbl, Name, PClause, PNode, PTy, PTys, PortableTys, Shape,
    TraitDef, TraitDefaults, TraitFlags, TraitMembers, UintTy,
};

use crate::guarded::Buffer;

/// Lowered trait definition owned by `ImplBuckets`.
pub struct LoweredTraitDef<'a> {
    pub generics: u32,
    pub flags: TraitFlags,
    pub lang: Option<LangItem>,
    pub supertraits: Buffer<'a, PClause>,
    pub assoc_types: Buffer<'a, AssocTyDef>,
    pub members: Buffer<'a, MemberFacts>,
    pub object_methods: Buffer<'a, ObjectMethod>,
    pub object_supers: Buffer<'a, ObjectSuper>,
    pub object_shape: Option<ContentId>,
    pub defaults: Buffer<'a, Option<PTy>>,
    pub predicates: Buffer<'a, PClause>,
    pub const_params: Buffer<'a, (u32, PTy)>,
}

/// Keep the same slot policy as the ladder's method_dispatch. Only FnOnce and
/// AsyncFnOnce support the by-value receiver shim.
pub fn object_method(item: ItemKey, member: &MemberFacts, lang: Option<LangItem>) -> ObjectMethod {
    let dispatch = match member.shape {
        MemberShape::Fn(f) if !f.where_self_sized && member_verdict(member) == MemberVerdict::Compatible => {
            if f.receiver != Receiver::Value {
                MethodDispatch::Direct
            } else if matches!(lang, Some(LangItem::FnOnce | LangItem::AsyncFnOnce))
                && f.own_non_lifetime_params == 0 && !f.self_outside_receiver && !f.is_async && !f.opaque_return
            {
                MethodDispatch::ByValueShim
            } else {
                MethodDispatch::None
            }
        }
        _ => MethodDispatch::None,
    };
    ObjectMethod { item, dispatch }
}

/// Lowered trait or inherent impl header owned by `ImplBuckets`.
pub struct LoweredImplHeader<'a> {
    pub generics: u32,
    pub self_ty: PTy,
    pub self_shape: Shape,
    pub trait_: Option<ItemKey>,
    pub trait_args: ArgsAfterSelf,
    pub assoc_types: Buffer<'a, (Name, PTy)>,
    pub polarity: ImplPolarity,
    pub predicates: Buffer<'a, PClause>,
    pub const_params: Buffer<'a, (u32, PTy)>,
}

/// Indexed trait definitions, impl headers, associated items, and O(1) lookup buckets.
pub struct ImplBuckets<'a> {
    alloc: Alloc<'a>,
    pub traits: Map<ItemKey, LoweredTraitDef<'a>, FixedState, Alloc<'a>>,
    /// Trait aliases name a conjunction of predicates, without their own impls.
    /// Known before alias RHSs are lowered, including dyn types inside aliases.
    pub auto_traits: Map<ItemKey, (), FixedState, Alloc<'a>>,
    pub trait_aliases: Map<ItemKey, (u32, Buffer<'a, PClause>), FixedState, Alloc<'a>>,
    pub impls: Map<ItemKey, LoweredImplHeader<'a>, FixedState, Alloc<'a>>,
    pub assoc_items: Map<(ItemKey, Name), AssocItem, FixedState, Alloc<'a>>,
    pub assoc_parents: Map<ItemKey, AssocParent, FixedState, Alloc<'a>>,
    pub assoc_generics: Map<(ItemKey, Name), AssocGenerics, FixedState, Alloc<'a>>,
    /// Half-open ranges into `trait_keys`. `Shape::Param` holds the blanket-only answer.
    trait_buckets: Map<(ItemKey, Shape), (usize, usize), FixedState, Alloc<'a>>,
    trait_keys: Buffer<'a, ItemKey>,
    /// A replay must retain the scope trait's `NoImplsOf` mark.
    pub trait_marks: Map<ItemKey, u64, FixedState, Alloc<'a>>,
    /// `(shape, member_name) -> sorted, deduped inherent associated items`.
    pub inherent_buckets: Map<(Shape, Name), Buffer<'a, AssocItem>, FixedState, Alloc<'a>>,
    /// `member_name -> blanket inherent associated items` (self shape `Shape::Param`).
    pub inherent_blankets: Map<Name, Buffer<'a, AssocItem>, FixedState, Alloc<'a>>,
}

fn numeric_group(shape: Shape) -> Option<Shape> {
    if matches!(shape, Shape::Int(_) | Shape::Uint(_)) {
        Some(Shape::AnyInt)
    } else if matches!(shape, Shape::Float(_)) {
        Some(Shape::AnyFloat)
    } else {
        None
    }
}

/// The index deliberately coarsens some heads. Keep the original Shape for verification.
fn index_key(shape: Shape) -> SelfShapeKey {
    use blaze_ty::{FloatTy as F, IntTy as I, SelfShapeKey as K, SubByteInt, UintTy as U};
    match shape {
        Shape::Bool => K::BOOL,
        Shape::Char => K::CHAR,
        Shape::Int(i) => K::int(match i {
            IntTy::Isize => I::Isize,
            IntTy::I8 => I::I8,
            IntTy::I16 => I::I16,
            IntTy::I32 => I::I32,
            IntTy::I64 => I::I64,
            IntTy::I128 => I::I128,
            IntTy::Bits(w) => return K::sub_byte_int(SubByteInt::signed(w.get()).expect("signed impl width")),
        }),
        Shape::Uint(u) => K::uint(match u {
            UintTy::Usize => U::Usize,
            UintTy::U8 => U::U8,
            UintTy::U16 => U::U16,
            UintTy::U32 => U::U32,
            UintTy::U64 => U::U64,
            UintTy::U128 => U::U128,
            UintTy::Bits(w) => return K::sub_byte_int(SubByteInt::unsigned(w.get()).expect("unsigned impl width")),
        }),
        Shape::Float(f) => K::float(match f {
            FloatTy::F16 => F::F16,
            FloatTy::F32 => F::F32,
            FloatTy::F64 => F::F64,
            FloatTy::F128 => F::F128,
        }),
        Shape::Str => K::STR,
        Shape::Never => K::NEVER,
        Shape::Tuple(n) => K::tuple(n),
        Shape::Record(schema, n) => K::record(schema, n),
        Shape::Union(n) => K::union(n),
        Shape::Ref(Mutbl::Not) => K::REF,
        Shape::Ref(Mutbl::Mut) => K::MUT_REF,
        Shape::OutRef => K::OUT_REF,
        Shape::Ptr(Mutbl::Not) => K::PTR,
        Shape::Ptr(Mutbl::Mut) => K::MUT_PTR,
        Shape::Array => K::ARRAY,
        Shape::Slice => K::SLICE,
        Shape::Pat => K::PAT,
        Shape::Adt(k) | Shape::Foreign(k) | Shape::FnDef(k) | Shape::Opaque(k) => K::nominal(item_key(k.0)),
        Shape::FnPtr(n) => K::fn_ptr(n),
        // Shape erases closure identity, so all closures share one nominal bucket.
        Shape::Closure => K::nominal(item_key(0)),
        Shape::Dynamic(_) => K::DYN_TRAIT,
        Shape::Param => K::BLANKET,
        Shape::AnyInt => K::ANY_INT,
        Shape::AnyFloat => K::ANY_FLOAT,
    }
}

/// Each unique header belongs to exactly one of the two sorted slices.
fn merge_impls(
    rows: &[(ItemKey, ItemKey, Shape)],
    shape: Shape,
    hits: ImplSlice<'_>,
    keys: &mut Buffer<'_, ItemKey>,
) {
    fn row_index(id: ImplId) -> usize {
        usize::try_from(id.0).expect("bootstrap impl row index")
    }

    let mut b = 0;
    for &id in hits.exact {
        let (key, _, head) = rows[row_index(id)];
        if head != shape && numeric_group(head) != Some(shape) {
            continue;
        }
        while b < hits.blanket.len() && hits.blanket[b] < id {
            keys.push(rows[row_index(hits.blanket[b])].0);
            b += 1;
        }
        keys.push(key);
    }
    for id in &hits.blanket[b..] {
        keys.push(rows[row_index(*id)].0);
    }
}

impl<'a> ImplBuckets<'a> {
    /// Freeze after type signatures settle. Seen without a digest means visiting
    /// or invalid. A back-edge therefore leaves the entire cycle without a shape,
    /// just like a missing supertrait. Only a later use reports the error.
    pub(crate) fn freeze_object_shapes(&mut self, tys: PTys<'_>) {
        let arena = blaze_own::HeapArena::new();
        let mut seen: Map<ItemKey, (), FixedState, Alloc<'_>> = Map::new(MapOpts {
            alloc: arena.alloc(), hasher: FixedState, capacity: Some(self.traits.len()),
        });
        let mut stack = Buffer::new_in(arena.alloc());
        let mut scratch = blaze_own::HeapArena::new();
        for &key in self.trait_marks.keys() {
            if seen.insert(key, ()).is_some() {
                continue;
            }
            stack.push((key, 0usize));
            while let Some((at, next)) = stack.pop() {
                let Some(row) = self.traits.get(&at) else {
                    continue;
                };
                if let Some(parent) = row.object_supers.get(next) {
                    stack.push((at, next + 1));
                    if seen.insert(parent.trait_, ()).is_none() {
                        stack.push((parent.trait_, 0));
                    }
                    continue;
                }
                scratch.reset();
                let shape = self.object_digest(at, tys, scratch.alloc());
                self.traits.get_mut(&at).expect("indexed trait").object_shape = shape;
            }
        }
    }

    /// A table's identity includes transitive slot order and generic arguments,
    /// never global type indices. Canonical copies live only for this digest.
    pub(crate) fn object_digest(&self, at: ItemKey, tys: PTys<'_>, scratch: Alloc<'_>) -> Option<ContentId> {
        let row = self.traits.get(&at)?;
        let mut h = Hasher::new("blaze-bootstrap object trait 1");
        h.update(&at.0.to_le_bytes());
        h.update(&(row.object_methods.len() as u64).to_le_bytes());
        for m in row.object_methods.iter() {
            let tag: u8 = match m.dispatch {
                MethodDispatch::None => 0,
                MethodDispatch::Direct => 1,
                MethodDispatch::ByValueShim => 2,
            };
            h.update(&m.item.0.to_le_bytes()).update(&[tag]);
        }
        for parent in row.object_supers.iter() {
            let below = self.traits.get(&parent.trait_)?.object_shape?;
            h.update(&below.0).update(&parent.args.len.to_le_bytes());
            if parent.args.len != 0 {
                let mut canonical = PortableTys::new_in(scratch);
                let mut roots = Buffer::with_capacity_in(parent.args.len as usize, scratch);
                for &arg in tys.list(parent.args).ok()? {
                    roots.push(canonical.copy_from(tys, arg, None).ok()?);
                }
                let digest = blaze_typeck::ground_args_digest(&roots, canonical.view());
                h.update(&digest.to_le_bytes());
            }
        }
        Some(h.finish())
    }

    pub fn object_trait<'w>(&'w self, key: ItemKey, tys: PTys<'w>) -> Option<ObjectTrait<'w>> {
        let root = self.traits.get(&key)?;
        Some(ObjectTrait {
            supers: &root.object_supers,
            tys,
            methods: &root.object_methods,
            shape: root.object_shape?,
        })
    }

    pub fn new_in(alloc: Alloc<'a>) -> Self {
        Self {
            alloc,
            traits: Map::new(MapOpts { hasher: FixedState, alloc, capacity: Some(128) }),
            auto_traits: Map::new(MapOpts { hasher: FixedState, alloc, capacity: None }),
            trait_aliases: Map::new(MapOpts { hasher: FixedState, alloc, capacity: None }),
            impls: Map::new(MapOpts { hasher: FixedState, alloc, capacity: Some(512) }),
            assoc_items: Map::new(MapOpts { hasher: FixedState, alloc, capacity: Some(1024) }),
            assoc_parents: Map::new(MapOpts { hasher: FixedState, alloc, capacity: Some(1024) }),
            assoc_generics: Map::new(MapOpts { hasher: FixedState, alloc, capacity: Some(256) }),
            trait_buckets: Map::new(MapOpts { hasher: FixedState, alloc, capacity: None }),
            trait_keys: Buffer::new_in(alloc),
            trait_marks: Map::new(MapOpts { hasher: FixedState, alloc, capacity: Some(128) }),
            inherent_buckets: Map::new(MapOpts { hasher: FixedState, alloc, capacity: Some(512) }),
            inherent_blankets: Map::new(MapOpts { hasher: FixedState, alloc, capacity: Some(64) }),
        }
    }

    /// Registers a lowered trait definition and computes its canonical `blaze-impls::trait_mark`.
    pub fn insert_trait(&mut self, key: ItemKey, scope_key: ScopeItemKey, def: LoweredTraitDef<'a>) {
        let mark = trait_mark(scope_key);
        if let Some(old) = self.trait_marks.insert(key, mark) {
            assert!(old == mark, "trait mark changed during signature replay");
        }
        self.traits.insert(key, def);
    }

    /// Registers a lowered trait or inherent impl header.
    pub fn insert_impl(&mut self, key: ItemKey, header: LoweredImplHeader<'a>) {
        // Settling a deferred constant replays the header after finalize().
        // Refresh its types, but file each declaration only once.
        let trait_ = header.trait_;
        let shape = header.self_shape;
        if let Some(old) = self.impls.insert(key, header) {
            assert!(old.trait_ == trait_ && old.self_shape == shape, "impl bucket changed during signature replay");
        }
    }

    /// Registers an associated item (`fn`, `const`, or `type`) of a trait or impl container.
    ///
    /// For inherent impls (`inherent_shape = Some(shape)`), also files the member under
    /// `(shape, name)` (or `inherent_blankets` if `shape == Shape::Param`).
    pub fn insert_assoc(
        &mut self,
        container: ItemKey,
        item: ItemKey,
        name: Name,
        kind: AssocKind,
        inherent_shape: Option<Shape>,
    ) {
        let assoc = AssocItem { container, item, kind };
        self.assoc_items.insert((container, name), assoc);
        let parent = AssocParent { container, name, kind };
        if let Some(old) = self.assoc_parents.insert(item, parent) {
            assert!(old == parent, "associated item changed during signature replay");
            return;
        }
        if let Some(shape) = inherent_shape {
            if shape == Shape::Param {
                push_bucket(&mut self.inherent_blankets, name, assoc, self.alloc);
            } else {
                push_bucket(&mut self.inherent_buckets, (shape, name), assoc, self.alloc);
                if let Some(group) = numeric_group(shape) {
                    push_bucket(&mut self.inherent_buckets, (group, name), assoc, self.alloc);
                }
            }
        }
    }

    /// Records the generic parameter counts of a trait's associated type (for GAT projection).
    pub fn insert_assoc_generics(&mut self, trait_: ItemKey, name: Name, generics: AssocGenerics) {
        self.assoc_generics.insert((trait_, name), generics);
    }

    /// Assign ordinals in checker key order, then retain only the answers World borrows.
    fn finalize_traits(&mut self) using alloc: Alloc<'_> {
        self.trait_buckets.clear();
        self.trait_keys.clear();
        let mut rows = LinearGuard::new(cap::Vec::<(ItemKey, ItemKey, Shape)>::new(), move |v| v.drop_with(alloc));
        for (&key, header) in self.impls.iter() {
            if let Some(tr) = header.trait_ {
                rows.push((key, tr, header.self_shape));
            }
        }
        if rows.is_empty() {
            return;
        }
        rows.sort_unstable_by_key(|row| row.0);
        self.trait_keys.reserve(rows.len());
        let mut traits: Map<ItemKey, TraitId, FixedState, Alloc<'a>> =
            Map::new(MapOpts { hasher: FixedState, alloc: self.alloc, capacity: None });
        let mut builder = TraitImplIndexBuilder::new_in(self.alloc);
        for (i, &(_, tr, shape)) in rows.iter().enumerate() {
            let next = TraitId(u32::try_from(traits.len()).expect("bootstrap trait ordinal"));
            let id = *traits.entry(tr).or_insert(next);
            let imp = ImplId(u32::try_from(i).expect("bootstrap impl ordinal"));
            assert!(!matches!(shape, Shape::AnyInt | Shape::AnyFloat), "numeric wildcard impl head");
            builder.insert(id, index_key(shape), imp);
            self.trait_buckets.entry((tr, shape)).or_insert((0, 0));
            if let Some(group) = numeric_group(shape) {
                self.trait_buckets.entry((tr, group)).or_insert((0, 0));
            }
        }

        let index = builder.build();
        for (&(tr, shape), range) in self.trait_buckets.iter_mut() {
            let start = self.trait_keys.len();
            merge_impls(&rows, shape, index.lookup(traits[&tr], index_key(shape)), &mut self.trait_keys);
            *range = (start, self.trait_keys.len());
        }
    }

    pub fn finalize(&mut self) {
        with alloc = self.alloc { self.finalize_traits(); }

        for (&(_shape, name), list) in self.inherent_buckets.iter_mut() {
            if let Some(blankets) = self.inherent_blankets.get(&name) {
                list.extend_from_slice(blankets.as_slice());
            }
            list.sort_unstable_by_key(|a| (a.container, a.item));
            list.dedup();
        }
        for list in self.inherent_blankets.values_mut() {
            list.sort_unstable_by_key(|a| (a.container, a.item));
            list.dedup();
        }
    }

    /// O(1) lookup for `World::impls_of(trait_, shape)`.
    pub fn impls_of(&self, trait_: ItemKey, shape: Shape) -> &[ItemKey] {
        let range = self.trait_buckets.get(&(trait_, shape))
            .or_else(|| self.trait_buckets.get(&(trait_, Shape::Param)));
        match range {
            Some(&(start, end)) => &self.trait_keys[start..end],
            None => &[],
        }
    }

    /// O(1) lookup for `World::inherent(shape, name)`.
    pub fn inherent(&self, shape: Shape, name: Name) -> &[AssocItem] {
        if let Some(list) = self.inherent_buckets.get(&(shape, name)) {
            return list.as_slice();
        }
        if let Some(blankets) = self.inherent_blankets.get(&name) {
            return blankets.as_slice();
        }
        &[]
    }

    /// Builds a borrowed `ImplHeader` view over `tys`.
    pub fn impl_header<'w>(&'w self, item: ItemKey, tys: PTys<'w>) -> Option<ImplHeader<'w>> {
        let h = self.impls.get(&item)?;
        Some(ImplHeader {
            generics: h.generics,
            self_ty: h.self_ty,
            trait_: h.trait_,
            trait_args: h.trait_args,
            assoc_types: h.assoc_types.as_slice(),
            types: tys,
            polarity: h.polarity,
            regions: None,
        })
    }

    /// Builds a borrowed `TraitDef` view over `tys`.
    pub fn trait_def<'w>(&'w self, item: ItemKey, tys: PTys<'w>) -> Option<TraitDef<'w>> {
        let t = self.traits.get(&item)?;
        Some(TraitDef {
            generics: t.generics,
            flags: t.flags,
            lang: t.lang,
            supertraits: t.supertraits.as_slice(),
            assoc_types: t.assoc_types.as_slice(),
            types: tys,
            members: TraitMembers::Known(t.members.as_slice()),
            defaults: TraitDefaults::Known(t.defaults.as_slice()),
        })
    }

    pub fn trait_is_auto(&self, trait_: ItemKey) -> bool {
        self.auto_traits.get(&trait_).is_some()
    }
}

/// Classifies a portable `PTy` into its `blaze_typeck::Shape` bucket key.
pub fn shape_of_pty(tys: PTys<'_>, ty: PTy) -> Shape {
    let Ok(node) = tys.node(ty) else {
        return Shape::Param;
    };
    match node {
        PNode::Bool => Shape::Bool,
        PNode::Char => Shape::Char,
        PNode::Int(i) => Shape::Int(i),
        PNode::Uint(u) => Shape::Uint(u),
        PNode::Float(f) => Shape::Float(f),
        PNode::Str => Shape::Str,
        PNode::Never => Shape::Never,
        PNode::Tuple(list) => Shape::Tuple(list.len),
        PNode::Record(schema, list) => Shape::Record(schema.0, list.len),
        PNode::Union(list) => Shape::Union(list.len),
        PNode::Ref(m, _) => Shape::Ref(m),
        PNode::OutRef(_) => Shape::OutRef,
        PNode::Ptr(m, _) => Shape::Ptr(m),
        PNode::Array(_, _) => Shape::Array,
        PNode::Slice(_) => Shape::Slice,
        PNode::Pat(_, _) => Shape::Pat,
        PNode::Adt(k, _) => Shape::Adt(k),
        PNode::FnDef(k, _) => Shape::FnDef(k),
        PNode::FnPtr(io, _) => Shape::FnPtr(io.len.saturating_sub(1)),
        PNode::Closure { .. } | PNode::Future(..) | PNode::Coroutine { .. } => Shape::Closure,
        PNode::Opaque(k, _) => Shape::Opaque(k),
        PNode::Foreign(k) => Shape::Foreign(k),
        PNode::Dynamic(preds) => Shape::Dynamic(blaze_typeck::object_principal(tys, preds)),
        PNode::Param(_)
        | PNode::Alias { .. }
        | PNode::Infer
        | PNode::Error
        | PNode::ConstValue { .. }
        | PNode::ConstParam(_)
        | PNode::ExTrait(_, _)
        | PNode::ExProj { .. }
        | PNode::ExAuto(_) => Shape::Param,
    }
}

fn push_bucket<'a, K, V>(
    map: &mut Map<K, Buffer<'a, V>, FixedState, Alloc<'a>>,
    key: K,
    value: V,
    alloc: Alloc<'a>,
) where
    K: Copy + Eq + core::hash::Hash,
{
    if let Some(list) = map.get_mut(&key) {
        list.push(value);
    } else {
        let mut list = Buffer::new_in(alloc);
        list.push(value);
        map.insert(key, list);
    }
}

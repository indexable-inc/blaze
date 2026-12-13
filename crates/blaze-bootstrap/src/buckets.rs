//! Trait impl buckets, inherent impl buckets, trait definitions, and associated-item indices for
//! Stage-1 `blaze-bootstrap`.
//!
//! Files every trait impl under `(trait, Shape)` plus blanket/any-int/any-float buckets and every
//! inherent impl member under `(Shape, Name)`, using `blaze-impls` (`SelfShape`, `trait_mark`)
//! for canonical shape classification and deterministic sorting.

use blaze_build::vtable::{MethodDispatch, ObjectMethod, ObjectSuper, ObjectTrait};
use blaze_hash::{FixedState, Map, MapOpts};
use blaze_ids::{ContentId, Hasher};
use blaze_id::ItemKey as ScopeItemKey;
use blaze_impls::{
    FloatWidth, IntWidth, Mutability, SelfShape, Shape as SurfaceShape, UintWidth, trait_mark,
};
use blaze_own::{AVec, Alloc};
use blaze_typeck::dyn_compat::{MemberFacts, MemberShape, MemberVerdict, Receiver, member_verdict};
use blaze_typeck::{
    ArgsAfterSelf, AssocGenerics, AssocItem, AssocKind, AssocParent, AssocTyDef, FloatTy,
    ImplHeader, ImplPolarity, IntTy, ItemKey, LangItem, Mutbl, Name, PClause, PNode, PTy, PTys,
    PortableTys, Shape, TraitDef, TraitDefaults, TraitFlags, TraitMembers, UintTy,
};

/// Lowered trait definition owned by `ImplBuckets`.
pub struct LoweredTraitDef<'a> {
    pub generics: u32,
    pub flags: TraitFlags,
    pub lang: Option<LangItem>,
    pub supertraits: AVec<'a, PClause>,
    pub assoc_types: AVec<'a, AssocTyDef>,
    pub members: AVec<'a, MemberFacts>,
    pub object_methods: AVec<'a, ObjectMethod>,
    pub object_supers: AVec<'a, ObjectSuper>,
    pub object_shape: core::cell::Cell<Option<ContentId>>,
    pub defaults: AVec<'a, Option<PTy>>,
    pub predicates: AVec<'a, PClause>,
    pub const_params: AVec<'a, (u32, PTy)>,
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
    pub assoc_types: AVec<'a, (Name, PTy)>,
    pub polarity: ImplPolarity,
    pub predicates: AVec<'a, PClause>,
    pub const_params: AVec<'a, (u32, PTy)>,
}

/// Indexed trait definitions, impl headers, associated items, and O(1) lookup buckets.
pub struct ImplBuckets<'a> {
    alloc: Alloc<'a>,
    pub traits: Map<ItemKey, LoweredTraitDef<'a>, FixedState, Alloc<'a>>,
    /// Trait aliases name a conjunction of predicates, without their own impls.
    /// Known before alias RHSs are lowered, including dyn types inside aliases.
    pub auto_traits: Map<ItemKey, (), FixedState, Alloc<'a>>,
    pub trait_aliases: Map<ItemKey, (u32, AVec<'a, PClause>), FixedState, Alloc<'a>>,
    pub impls: Map<ItemKey, LoweredImplHeader<'a>, FixedState, Alloc<'a>>,
    pub assoc_items: Map<(ItemKey, Name), AssocItem, FixedState, Alloc<'a>>,
    pub assoc_parents: Map<ItemKey, AssocParent, FixedState, Alloc<'a>>,
    pub assoc_generics: Map<(ItemKey, Name), AssocGenerics, FixedState, Alloc<'a>>,
    /// `(trait_, shape) -> sorted, deduped impl keys` (with blanket impls pre-merged on finalize).
    pub trait_buckets: Map<(ItemKey, Shape), AVec<'a, ItemKey>, FixedState, Alloc<'a>>,
    /// `trait_ -> sorted, deduped blanket impl keys` (returned when `(trait_, shape)` has no
    /// concrete bucket of its own).
    pub trait_blankets: Map<ItemKey, AVec<'a, ItemKey>, FixedState, Alloc<'a>>,
    /// Deterministic `blaze-impls::trait_mark` fingerprint per indexed trait.
    pub trait_marks: Map<ItemKey, u64, FixedState, Alloc<'a>>,
    /// `(shape, member_name) -> sorted, deduped inherent associated items`.
    pub inherent_buckets: Map<(Shape, Name), AVec<'a, AssocItem>, FixedState, Alloc<'a>>,
    /// `member_name -> blanket inherent associated items` (self shape `Shape::Param`).
    pub inherent_blankets: Map<Name, AVec<'a, AssocItem>, FixedState, Alloc<'a>>,
    empty_keys: AVec<'a, ItemKey>,
    empty_assoc: AVec<'a, AssocItem>,
}

impl<'a> ImplBuckets<'a> {
    /// Hash only reached traits, in postorder. A table's identity includes
    /// transitive slot order and generic arguments, never global type indices.
    pub fn object_trait<'w>(&'w self, key: ItemKey, tys: PTys<'w>) -> Option<ObjectTrait<'w>> {
        let root = self.traits.get(&key)?;
        if root.object_shape.get().is_none() {
            let mut stack = AVec::new_in(self.alloc);
            stack.push((key, 0usize));
            while let Some((at, next)) = stack.pop() {
                let row = self.traits.get(&at)?;
                if row.object_shape.get().is_some() {
                    continue;
                }
                if let Some(parent) = row.object_supers.get(next) {
                    if parent.trait_ == at || stack.iter().any(|&(t, _)| t == parent.trait_) {
                        return None;
                    }
                    stack.push((at, next + 1));
                    stack.push((parent.trait_, 0));
                    continue;
                }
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
                    let below = self.traits.get(&parent.trait_)?.object_shape.get()?;
                    h.update(&below.0).update(&parent.args.len.to_le_bytes());
                    if parent.args.len != 0 {
                        let mut canonical = PortableTys::new_in(self.alloc);
                        let mut roots = AVec::new_in(self.alloc);
                        for &arg in tys.list(parent.args).ok()? {
                            roots.push(canonical.copy_from(tys, arg, None).ok()?);
                        }
                        let digest = blaze_typeck::ground_args_digest(&roots, canonical.view());
                        h.update(&digest.to_le_bytes());
                    }
                }
                row.object_shape.set(Some(h.finish()));
            }
        }
        Some(ObjectTrait {
            supers: &root.object_supers,
            tys,
            methods: &root.object_methods,
            shape: root.object_shape.get()?,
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
            trait_buckets: Map::new(MapOpts { hasher: FixedState, alloc, capacity: Some(512) }),
            trait_blankets: Map::new(MapOpts { hasher: FixedState, alloc, capacity: Some(128) }),
            trait_marks: Map::new(MapOpts { hasher: FixedState, alloc, capacity: Some(128) }),
            inherent_buckets: Map::new(MapOpts { hasher: FixedState, alloc, capacity: Some(512) }),
            inherent_blankets: Map::new(MapOpts { hasher: FixedState, alloc, capacity: Some(64) }),
            empty_keys: AVec::new_in(alloc),
            empty_assoc: AVec::new_in(alloc),
        }
    }

    /// Registers a lowered trait definition and computes its canonical `blaze-impls::trait_mark`.
    pub fn insert_trait(&mut self, key: ItemKey, scope_key: ScopeItemKey, def: LoweredTraitDef<'a>) {
        self.trait_marks.insert(key, trait_mark(scope_key));
        self.traits.insert(key, def);
    }

    /// Registers a lowered trait or inherent impl header and files it into its trait bucket.
    pub fn insert_impl(&mut self, key: ItemKey, header: LoweredImplHeader<'a>) {
        // Settling a deferred constant replays the header after finalize().
        // Refresh its types, but file each declaration only once.
        let trait_ = header.trait_;
        let shape = header.self_shape;
        if let Some(old) = self.impls.insert(key, header) {
            assert!(old.trait_ == trait_ && old.self_shape == shape, "impl bucket changed during signature replay");
            return;
        }
        if let Some(trait_) = trait_ {
            if shape == Shape::Param {
                push_bucket(&mut self.trait_blankets, trait_, key, self.alloc);
            } else {
                push_bucket(&mut self.trait_buckets, (trait_, shape), key, self.alloc);
            }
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
            }
        }
    }

    /// Records the generic parameter counts of a trait's associated type (for GAT projection).
    pub fn insert_assoc_generics(&mut self, trait_: ItemKey, name: Name, generics: AssocGenerics) {
        self.assoc_generics.insert((trait_, name), generics);
    }

    /// Finalizes all buckets after indexing:
    /// 1. Builds `(trait_, Shape::AnyInt)` and `(trait_, Shape::AnyFloat)` union buckets.
    /// 2. Merges each trait's blanket impls (`Shape::Param`) into every concrete bucket of that
    ///    trait so `impls_of(trait_, shape)` returns a single contiguous slice.
    /// 3. Builds `(Shape::AnyInt, name)` and `(Shape::AnyFloat, name)` inherent union buckets
    ///    and merges blanket inherent members into concrete buckets.
    /// 4. Sorts and deduplicates every bucket deterministically by `ItemKey`.
    pub fn finalize(&mut self) {
        // 1. Collect AnyInt / AnyFloat trait buckets.
        let mut int_additions: AVec<'a, ((ItemKey, Shape), ItemKey)> = AVec::new_in(self.alloc);
        for (&(trait_, shape), list) in self.trait_buckets.iter() {
            let group = match shape {
                Shape::Int(_) | Shape::Uint(_) => Some(Shape::AnyInt),
                Shape::Float(_) => Some(Shape::AnyFloat),
                _ => None,
            };
            if let Some(any_shape) = group {
                for &imp in list.iter() {
                    int_additions.push(((trait_, any_shape), imp));
                }
            }
        }
        for (bucket_key, imp) in int_additions.iter().copied() {
            push_bucket(&mut self.trait_buckets, bucket_key, imp, self.alloc);
        }

        // 2. Merge blanket impls into every concrete `(trait_, shape)` bucket and sort/dedup.
        for (&(trait_, _shape), list) in self.trait_buckets.iter_mut() {
            if let Some(blankets) = self.trait_blankets.get(&trait_) {
                for &b in blankets.iter() {
                    list.push(b);
                }
            }
            list.sort_unstable();
            list.dedup();
        }
        for list in self.trait_blankets.values_mut() {
            list.sort_unstable();
            list.dedup();
        }

        // 3. Collect AnyInt / AnyFloat inherent buckets.
        let mut inh_additions: AVec<'a, ((Shape, Name), AssocItem)> = AVec::new_in(self.alloc);
        for (&(shape, name), list) in self.inherent_buckets.iter() {
            let group = match shape {
                Shape::Int(_) | Shape::Uint(_) => Some(Shape::AnyInt),
                Shape::Float(_) => Some(Shape::AnyFloat),
                _ => None,
            };
            if let Some(any_shape) = group {
                for &assoc in list.iter() {
                    inh_additions.push(((any_shape, name), assoc));
                }
            }
        }
        for (bucket_key, assoc) in inh_additions.iter().copied() {
            push_bucket(&mut self.inherent_buckets, bucket_key, assoc, self.alloc);
        }

        // 4. Merge blanket inherent items and sort/dedup deterministically.
        for (&(_shape, name), list) in self.inherent_buckets.iter_mut() {
            if let Some(blankets) = self.inherent_blankets.get(&name) {
                for &b in blankets.iter() {
                    list.push(b);
                }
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
        if let Some(list) = self.trait_buckets.get(&(trait_, shape)) {
            return list.as_slice();
        }
        if let Some(blankets) = self.trait_blankets.get(&trait_) {
            return blankets.as_slice();
        }
        self.empty_keys.as_slice()
    }

    /// O(1) lookup for `World::inherent(shape, name)`.
    pub fn inherent(&self, shape: Shape, name: Name) -> &[AssocItem] {
        if let Some(list) = self.inherent_buckets.get(&(shape, name)) {
            return list.as_slice();
        }
        if let Some(blankets) = self.inherent_blankets.get(&name) {
            return blankets.as_slice();
        }
        self.empty_assoc.as_slice()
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
        PNode::Closure { .. } => Shape::Closure,
        PNode::Opaque(k, _) => Shape::Opaque(k),
        PNode::Foreign(k) => Shape::Foreign(k),
        PNode::Dynamic(preds) => {
            let principal = tys.list(preds).ok().and_then(|ps| {
                ps.iter().find_map(|&p| match tys.node(p).ok()? {
                    PNode::ExTrait(tr, _) => Some(tr),
                    _ => None,
                })
            });
            Shape::Dynamic(principal)
        }
        PNode::Param(_)
        | PNode::Alias { .. }
        | PNode::Infer
        | PNode::Error
        | PNode::Future(_, _, _)
        | PNode::Coroutine { .. }
        | PNode::ConstValue { .. }
        | PNode::ConstParam(_)
        | PNode::ExTrait(_, _)
        | PNode::ExProj { .. }
        | PNode::ExAuto(_) => Shape::Param,
    }
}

/// Maps a `blaze_typeck::Shape` to its portable `blaze_impls::SelfShape` bytes (for record-format
/// bucket compatibility with `blaze-impls`).
pub fn surface_self_shape(
    shape: Shape,
    scope_key_of: impl Fn(ItemKey) -> Option<ScopeItemKey>,
) -> SelfShape {
    let surface = match shape {
        Shape::Bool => SurfaceShape::Bool,
        Shape::Char => SurfaceShape::Char,
        Shape::Int(i) => match i {
            IntTy::Isize => SurfaceShape::Int(IntWidth::Isize),
            IntTy::I8 => SurfaceShape::Int(IntWidth::I8),
            IntTy::I16 => SurfaceShape::Int(IntWidth::I16),
            IntTy::I32 => SurfaceShape::Int(IntWidth::I32),
            IntTy::I64 => SurfaceShape::Int(IntWidth::I64),
            IntTy::I128 => SurfaceShape::Int(IntWidth::I128),
            IntTy::Bits(_) => SurfaceShape::Blanket,
        },
        Shape::Uint(u) => match u {
            UintTy::Usize => SurfaceShape::Uint(UintWidth::Usize),
            UintTy::U8 => SurfaceShape::Uint(UintWidth::U8),
            UintTy::U16 => SurfaceShape::Uint(UintWidth::U16),
            UintTy::U32 => SurfaceShape::Uint(UintWidth::U32),
            UintTy::U64 => SurfaceShape::Uint(UintWidth::U64),
            UintTy::U128 => SurfaceShape::Uint(UintWidth::U128),
            UintTy::Bits(_) => SurfaceShape::Blanket,
        },
        Shape::Float(f) => match f {
            FloatTy::F16 => SurfaceShape::Float(FloatWidth::F16),
            FloatTy::F32 => SurfaceShape::Float(FloatWidth::F32),
            FloatTy::F64 => SurfaceShape::Float(FloatWidth::F64),
            FloatTy::F128 => SurfaceShape::Float(FloatWidth::F128),
        },
        Shape::Str => SurfaceShape::Str,
        Shape::Never => SurfaceShape::Never,
        Shape::Tuple(n) => SurfaceShape::Tuple(n),
        Shape::Ref(m) => SurfaceShape::Ref(match m {
            Mutbl::Not => Mutability::Not,
            Mutbl::Mut => Mutability::Mut,
        }),
        Shape::Ptr(m) => SurfaceShape::Ptr(match m {
            Mutbl::Not => Mutability::Not,
            Mutbl::Mut => Mutability::Mut,
        }),
        Shape::Array => SurfaceShape::Array,
        Shape::Slice => SurfaceShape::Slice,
        Shape::Pat => SurfaceShape::Pat,
        Shape::FnPtr(n) => SurfaceShape::FnPtr(n),
        Shape::Closure | Shape::FnDef(_) => SurfaceShape::Closure,
        Shape::Adt(k) | Shape::Foreign(k) | Shape::Opaque(k) => match scope_key_of(k) {
            Some(sk) => SurfaceShape::Def(sk),
            None => SurfaceShape::Blanket,
        },
        Shape::Dynamic(Some(k)) => match scope_key_of(k) {
            Some(sk) => SurfaceShape::Def(sk),
            None => SurfaceShape::DynMarker,
        },
        Shape::Dynamic(None) => SurfaceShape::DynMarker,
        Shape::Param
        | Shape::OutRef
        | Shape::Record(_, _)
        | Shape::Union(_)
        | Shape::AnyInt
        | Shape::AnyFloat => SurfaceShape::Blanket,
    };
    SelfShape::new(surface).unwrap_or(SelfShape::BLANKET)
}

fn push_bucket<'a, K, V>(
    map: &mut Map<K, AVec<'a, V>, FixedState, Alloc<'a>>,
    key: K,
    value: V,
    alloc: Alloc<'a>,
) where
    K: Copy + Eq + core::hash::Hash,
{
    if let Some(list) = map.get_mut(&key) {
        list.push(value);
    } else {
        let mut list = AVec::new_in(alloc);
        list.push(value);
        map.insert(key, list);
    }
}

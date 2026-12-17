//! Trait impl buckets, inherent impl buckets, trait definitions, and associated-item indices for
//! Stage-1 `blaze-bootstrap`.
//!
//! Materializes exact and blanket impls for borrowed lookup and files inherent impl members
//! under `(Shape, Name)`. Trait fingerprints use `blaze_impls::trait_mark`.

use blaze_build::vtable::{MethodDispatch, ObjectMethod, ObjectSuper, ObjectTrait};
use blaze_hash::{FixedState, Map, MapOpts};
use blaze_id::ItemKey as ScopeItemKey;
use blaze_ids::{ContentId, Hasher};
use blaze_impls::trait_mark;
use blaze_own::Alloc;
use blaze_typeck::dyn_compat::{MemberFacts, MemberShape, MemberVerdict, Receiver, member_verdict};
use blaze_typeck::{
    ArgsAfterSelf, AssocGenerics, AssocItem, AssocKind, AssocParent, AssocTyDef, ImplHeader,
    Fetch, ImplPolarity, ItemKey, LangItem, Missing, Name, PClause, PNode, PTy, PTys, PortableTys, Shape,
    TraitDef, TraitDefaults, TraitFlags, TraitMembers,
};

use crate::error::{BootstrapError, fmt_msg};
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
            match f.receiver {
                Receiver::Ref | Receiver::RefMut | Receiver::Box | Receiver::Rc | Receiver::Arc
                | Receiver::PinOfPointer => MethodDispatch::Direct,
                Receiver::Value if matches!(lang, Some(LangItem::FnOnce | LangItem::AsyncFnOnce))
                    && f.own_non_lifetime_params == 0 && !f.self_outside_receiver
                    && !f.is_async && !f.opaque_return => MethodDispatch::ByValueShim,
                Receiver::Value | Receiver::Absent | Receiver::Other => MethodDispatch::None,
            }
        }
        MemberShape::Fn(_) | MemberShape::Const | MemberShape::Type { .. } | MemberShape::Unread(_) => {
            MethodDispatch::None
        }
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

/// Exact and blanket headers are disjoint and both in checker key order.
fn merge_impls(exact: &[ItemKey], blanket: &[ItemKey], keys: &mut Buffer<'_, ItemKey>) {
    let mut remaining = blanket;
    for &key in exact {
        while let Some((&first, rest)) = remaining.split_first() {
            if first >= key {
                break;
            }
            keys.push(first);
            remaining = rest;
        }
        keys.push(key);
    }
    keys.extend_from_slice(remaining);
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
        let mut roots = Buffer::with_capacity_in(self.trait_marks.len(), arena.alloc());
        for &key in self.trait_marks.keys() {
            roots.push(key);
        }
        roots.as_mut_slice().sort_unstable();
        for &key in roots.iter() {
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
                if let Some(row) = self.traits.get_mut(&at) {
                    row.object_shape = shape;
                }
            }
        }
    }

    /// A table's identity includes transitive slot order and generic arguments,
    /// never global type indices. Canonical copies live only for this digest.
    pub(crate) fn object_digest(&self, at: ItemKey, tys: PTys<'_>, scratch: Alloc<'_>) -> Option<ContentId> {
        let row = self.traits.get(&at)?;
        let mut h = Hasher::new("blaze-bootstrap object trait 2");
        h.update(&at.0.to_le_bytes());
        h.update(&crate::len64(row.object_methods.len()).to_le_bytes());
        for m in row.object_methods.iter() {
            let tag: u8 = match m.dispatch {
                MethodDispatch::None => 0,
                MethodDispatch::Direct => 1,
                MethodDispatch::ByValueShim => 2,
            };
            h.update(&m.item.0.to_le_bytes()).update(&[tag]);
        }
        h.update(&crate::len64(row.object_supers.len()).to_le_bytes());
        for parent in row.object_supers.iter() {
            let below = self.traits.get(&parent.trait_)?.object_shape?;
            h.update(&below.0).update(&parent.args.len.to_le_bytes());
            if parent.args.len != 0 {
                let mut canonical = PortableTys::new_in(scratch);
                for &arg in tys.list(parent.args).ok()? {
                    let root = canonical.copy_from(tys, arg, None).ok()?;
                    h.update(&root.0.to_le_bytes());
                }
                // Feed the reachable table directly through the fixed-width BLAKE3
                // adapter. A 64-bit checker fingerprint would cap the entire key.
                let table = canonical.view();
                h.std(&table.len());
                for node in table.nodes() {
                    h.std(node);
                }
                h.std(&table.lists_len());
                for entry in table.lists() {
                    h.std(entry);
                }
                h.std(&table.record_schemas_len());
                for (schema, names) in table.record_schemas() {
                    h.std(&schema).std(names);
                }
                h.std(&table.record_defaults_len());
                for (ty, tag) in table.record_defaults_iter() {
                    h.std(ty).std(tag);
                }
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
    pub fn insert_trait(&mut self, key: ItemKey, scope_key: ScopeItemKey, def: LoweredTraitDef<'a>)
        -> Result<(), BootstrapError<'a>>
    {
        let mark = trait_mark(scope_key);
        if self.trait_marks.get(&key).map_or(false, |old| *old != mark) {
            return Err(BootstrapError::Front(fmt_msg(
                format_args!("trait mark changed during signature replay for {key:?}"), self.alloc,
            )));
        }
        self.trait_marks.insert(key, mark);
        self.traits.insert(key, def);
        Ok(())
    }

    /// Registers a lowered trait or inherent impl header.
    pub fn insert_impl(&mut self, key: ItemKey, header: LoweredImplHeader<'a>) -> Result<(), BootstrapError<'a>> {
        // Settling a deferred constant replays the header after finalize().
        // Refresh its types, but file each declaration only once.
        let trait_ = header.trait_;
        let shape = header.self_shape;
        if matches!(shape, Shape::AnyInt | Shape::AnyFloat) && trait_.is_some() {
            return Err(BootstrapError::Front(fmt_msg(
                format_args!("numeric wildcard impl head for {key:?}"), self.alloc,
            )));
        }
        if self.impls.get(&key).map_or(false, |old| old.trait_ != trait_ || old.self_shape != shape) {
            return Err(BootstrapError::Front(fmt_msg(
                format_args!("impl bucket changed during signature replay for {key:?}"), self.alloc,
            )));
        }
        self.impls.insert(key, header);
        Ok(())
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
    ) -> Result<(), BootstrapError<'a>> {
        let assoc = AssocItem { container, item, kind };
        let parent = AssocParent { container, name, kind };
        if let Some(old) = self.assoc_parents.get(&item) {
            if *old != parent {
                return Err(BootstrapError::Front(fmt_msg(
                    format_args!("associated item {item:?} changed during signature replay"), self.alloc,
                )));
            }
            self.assoc_items.insert((container, name), assoc);
            return Ok(());
        }
        self.assoc_items.insert((container, name), assoc);
        self.assoc_parents.insert(item, parent);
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
        Ok(())
    }

    /// Records the generic parameter counts of a trait's associated type (for GAT projection).
    pub fn insert_assoc_generics(&mut self, trait_: ItemKey, name: Name, generics: AssocGenerics) {
        self.assoc_generics.insert((trait_, name), generics);
    }

    /// Partition in checker key order. Keep the full shape so each dynamic
    /// principal visits only its own rows and the trait's blanket impls.
    fn finalize_traits(&mut self) {
        self.trait_buckets.clear();
        self.trait_keys.clear();
        let arena = blaze_own::HeapArena::new();
        let scratch = arena.alloc();
        let mut rows = Buffer::new_in(scratch);
        for (&key, header) in self.impls.iter() {
            if let Some(tr) = header.trait_ {
                rows.push((key, tr, header.self_shape));
            }
        }
        rows.sort_unstable_by_key(|row: &(ItemKey, ItemKey, Shape)| row.0);
        self.trait_keys.reserve(rows.len());
        let mut groups: Map<(ItemKey, Shape), Buffer<'_, ItemKey>, FixedState, Alloc<'_>> =
            Map::new(MapOpts { hasher: FixedState, alloc: scratch, capacity: None });
        for &(key, tr, shape) in rows.iter() {
            push_bucket(&mut groups, (tr, shape), key, scratch);
            if let Some(group) = numeric_group(shape) {
                push_bucket(&mut groups, (tr, group), key, scratch);
            }
        }

        for (&(tr, shape), exact) in groups.iter() {
            let start = self.trait_keys.len();
            match groups.get(&(tr, Shape::Param)) {
                Some(blanket) if shape != Shape::Param => {
                    merge_impls(exact, blanket, &mut self.trait_keys);
                }
                Some(_) | None => self.trait_keys.extend_from_slice(exact.as_slice()),
            }
            self.trait_buckets.insert((tr, shape), (start, self.trait_keys.len()));
        }
    }

    pub fn finalize(&mut self) {
        self.finalize_traits();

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
    pub fn impls_of(&self, trait_: ItemKey, shape: Shape) -> Fetch<&[ItemKey]> {
        let range = self.trait_buckets.get(&(trait_, shape))
            .or_else(|| self.trait_buckets.get(&(trait_, Shape::Param)));
        match range {
            Some(&(start, end)) => self.trait_keys.get(start..end).ok_or(Missing),
            None => Ok(&[]),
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

#[cfg(test)]
#[test]
fn dynamic_buckets_keep_principals_separate_and_merge_blankets_in_order() {
    let arena = blaze_own::HeapArena::new();
    let alloc = arena.alloc();
    let mut buckets = ImplBuckets::new_in(alloc);
    let tr = ItemKey(10);
    let a = Shape::Dynamic(Some(ItemKey(11)));
    let b = Shape::Dynamic(Some(ItemKey(12)));
    for (key, shape) in [(5, a), (2, b), (3, Shape::Param), (1, a), (4, b)] {
        let header = LoweredImplHeader {
            generics: 0,
            self_ty: PTy(0),
            self_shape: shape,
            trait_: Some(tr),
            trait_args: ArgsAfterSelf::NONE,
            assoc_types: Buffer::new_in(alloc),
            polarity: ImplPolarity::Positive,
            predicates: Buffer::new_in(alloc),
            const_params: Buffer::new_in(alloc),
        };
        crate::must_ok(buckets.insert_impl(ItemKey(key), header), "insert test impl");
    }
    buckets.finalize();
    assert_eq!(
        crate::must_ok(buckets.impls_of(tr, a), "lookup first principal"),
        &[ItemKey(1), ItemKey(3), ItemKey(5)],
    );
    assert_eq!(
        crate::must_ok(buckets.impls_of(tr, b), "lookup second principal"),
        &[ItemKey(2), ItemKey(3), ItemKey(4)],
    );
    assert_eq!(
        crate::must_ok(buckets.impls_of(tr, Shape::Dynamic(None)), "lookup without principal"),
        &[ItemKey(3)],
    );
}

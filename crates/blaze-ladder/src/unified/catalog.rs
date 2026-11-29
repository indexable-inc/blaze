//! [`UnifiedCatalog<'m>`]: lock-free, `Send + Sync`, read-only facade over mmap'd `BZIR01`
//! unified body records ([`VerifiedUnified<'m>`]), zero-copy head records ([`HeadView<'m>`]),
//! pre-indexed impl tables ([`ImplShelf`] / [`TableSet::paged`]), and verified `BZCV01` constant
//! values ([`VerifiedBzcv<'m>`]).
//!
//! [`ResolvedRef<'m>`] is a proof type (Rules 73 & 74) constructible ONLY through
//! [`UnifiedCatalog::resolve_ref`] or [`UnifiedCatalog::resolve_body_refs`]: every [`RefEntry`]
//! in a body's closed-world reference table is proven present in the catalog (or embedded in the
//! body's `local_items`), making `NoAdt` and `BodyError::NoHead` unrepresentable during codegen.
#![forbid(unsafe_code)]

use core::alloc::Allocator;
use core::fmt;

use blaze_body::{LocalItemEntry, RefEntry, UnifiedError, VerifiedUnified};
use blaze_body_eval::{BzcvError, VerifiedBzcv};
use blaze_own::{AVec, Alloc, SharedAlloc, Vec};
use blaze_typeck::{ItemKey, LangItem};

use crate::front2::buckets::{ImplShelf, ShelfSource, TableSet};
use crate::front2::head_record::{FnRowFacts, HeadRecordError, HeadView};

/// Why an entry could not be inserted into [`UnifiedCatalog`] or resolved into [`ResolvedRef`].
#[derive(Debug)]
pub enum CatalogError {
    /// No `BZIR01` unified body record exists in the catalog for `key`.
    MissingBody { key: ItemKey },
    /// No head record exists in the catalog for `key`.
    MissingHead { key: ItemKey },
    /// Closed-world violation at codegen entry: `owner`'s `RefEntry` names `missing`, which has
    /// neither an embedded `LocalItemEntry` nor a `HeadView` in the catalog.
    MissingRef { owner: ItemKey, missing: ItemKey },
    /// Two entries with the same `ItemKey` were inserted into one catalog table.
    DuplicateEntry { what: &'static str, key: ItemKey },
    /// A head record buffer failed verification at open.
    Head(HeadRecordError),
    /// A `BZIR01` body record buffer failed verification at open.
    Body(UnifiedError),
    /// A `BZCV01` constant value buffer failed verification at open.
    ConstValue(BzcvError),
}

impl fmt::Display for CatalogError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            CatalogError::MissingBody { key } => write!(f, "unified catalog: no BZIR01 body for item {:#034x}", key.0),
            CatalogError::MissingHead { key } => write!(f, "unified catalog: no head view for item {:#034x}", key.0),
            CatalogError::MissingRef { owner, missing } => {
                write!(
                    f,
                    "unified catalog: body {:#034x} references item {:#034x}, which is absent from catalog heads and local_items",
                    owner.0, missing.0
                )
            }
            CatalogError::DuplicateEntry { what, key } => {
                write!(f, "unified catalog: duplicate {what} entry for item {:#034x}", key.0)
            }
            CatalogError::Head(e) => write!(f, "unified catalog: head record error: {e}"),
            CatalogError::Body(e) => write!(f, "unified catalog: BZIR01 record error: {e:?}"),
            CatalogError::ConstValue(e) => write!(f, "unified catalog: BZCV01 record error: {e:?}"),
        }
    }
}

impl core::error::Error for CatalogError {}

/// Where a verified [`ResolvedRef<'m>`] points inside [`UnifiedCatalog<'m>`].
#[derive(Clone, Copy)]
pub enum ResolvedTarget<'m> {
    /// A zero-copy head record (`BZHV` / `BZHD`) present in the catalog.
    Head(HeadView<'m>),
    /// A body-local item embedded directly in the owning `BZIR01` record.
    LocalItem {
        owner: VerifiedUnified<'m>,
        entry: LocalItemEntry,
    },
}

/// Proof token guaranteeing that a `BZIR01` [`RefEntry`] resolves to a live [`HeadView<'m>`] in
/// [`UnifiedCatalog<'m>`] or an embedded [`LocalItemEntry`] in its owning [`VerifiedUnified<'m>`].
///
/// Fields are private: construction is only possible through [`UnifiedCatalog::resolve_ref`] or
/// [`UnifiedCatalog::resolve_body_refs`], eliminating `NoAdt` and `BodyError::NoHead` for all
/// referenced items before monomorphization starts (Rules 73 & 74).
#[derive(Clone, Copy)]
pub struct ResolvedRef<'m> {
    entry: RefEntry,
    target: ResolvedTarget<'m>,
}

impl<'m> ResolvedRef<'m> {
    /// Checker item key of this resolved reference.
    #[inline]
    pub fn item_key(&self) -> ItemKey {
        self.entry.item_key()
    }

    /// Original closed-world [`RefEntry`] row from `BZIR01`.
    #[inline]
    pub const fn entry(&self) -> RefEntry {
        self.entry
    }

    /// The verified target ([`ResolvedTarget::Head`] or [`ResolvedTarget::LocalItem`]).
    #[inline]
    pub const fn target(&self) -> ResolvedTarget<'m> {
        self.target
    }

    /// Returns the resolved [`HeadView<'m>`] when backed by a catalog head.
    #[inline]
    pub const fn head(&self) -> Option<HeadView<'m>> {
        match self.target {
            ResolvedTarget::Head(h) => Some(h),
            ResolvedTarget::LocalItem { .. } => None,
        }
    }

    /// Returns the 32-byte [`FnRowFacts`] when the resolved head carries them.
    #[inline]
    pub const fn fn_facts(&self) -> Option<FnRowFacts> {
        match self.target {
            ResolvedTarget::Head(h) => h.fn_facts(),
            ResolvedTarget::LocalItem { .. } => None,
        }
    }
}

/// Zero-lock, read-only catalog over mmap'd Pillar #1 records (`Send + Sync` when backed by
/// [`SharedAlloc`]).
///
/// Every lookup is O(log N) binary search over canonically sorted tables in explicit allocator `A`
/// with zero shared mutable state, zero locks, and zero `std::alloc::Global` allocations.
pub struct UnifiedCatalog<'m, A: Allocator = Alloc<'m>> {
    bodies: Vec<(ItemKey, VerifiedUnified<'m>), A>,
    heads: Vec<(ItemKey, HeadView<'m>), A>,
    consts: Vec<(ItemKey, VerifiedBzcv<'m>), A>,
    impl_shelf: Option<&'m ImplShelf>,
    shelf_source: Option<&'m dyn ShelfSource>,
    lang_fns: Vec<(&'static str, ItemKey), A>,
    lang_adts: Vec<(LangItem, ItemKey), A>,
}

const _: fn() = || {
    fn assert_send_sync<T: Send + Sync>() {}
    assert_send_sync::<UnifiedCatalog<'static, SharedAlloc<'static>>>();
    assert_send_sync::<ResolvedRef<'static>>();
    assert_send_sync::<HeadView<'static>>();
};

impl<'m, A: Allocator> UnifiedCatalog<'m, A> {
    /// Looks up a verified `BZIR01` body record by owner `ItemKey` in O(log N).
    #[inline]
    pub fn body(&self, key: ItemKey) -> Option<VerifiedUnified<'m>> {
        let at = self.bodies.binary_search_by_key(&key.0, |&(k, _)| k.0).ok()?;
        self.bodies.get(at).map(|&(_, b)| b)
    }

    /// Looks up a zero-copy [`HeadView<'m>`] by `ItemKey` in O(log N).
    #[inline]
    pub fn head(&self, key: ItemKey) -> Option<HeadView<'m>> {
        let at = self.heads.binary_search_by_key(&key.0, |&(k, _)| k.0).ok()?;
        self.heads.get(at).map(|&(_, h)| h)
    }

    /// Looks up a verified `BZCV01` constant value record by `ItemKey` in O(log N).
    #[inline]
    pub fn const_value(&self, key: ItemKey) -> Option<VerifiedBzcv<'m>> {
        let at = self.consts.binary_search_by_key(&key.0, |&(k, _)| k.0).ok()?;
        self.consts.get(at).map(|&(_, c)| c)
    }

    /// Looks up a lang fn item by `#[lang = "..."]` name in O(log N).
    #[inline]
    pub fn lang_fn(&self, name: &str) -> Option<ItemKey> {
        let at = self.lang_fns.binary_search_by_key(&name, |&(n, _)| n).ok()?;
        self.lang_fns.get(at).map(|&(_, k)| k)
    }

    /// Looks up a lang ADT item in O(log N).
    #[inline]
    pub fn lang_adt(&self, item: LangItem) -> Option<ItemKey> {
        let key = lang_item_ordinal(item);
        let at = self.lang_adts.binary_search_by_key(&key, |&(l, _)| lang_item_ordinal(l)).ok()?;
        self.lang_adts.get(at).map(|&(_, k)| k)
    }

    /// Number of `BZIR01` bodies mounted in this catalog.
    #[inline]
    pub fn body_count(&self) -> usize {
        self.bodies.len()
    }

    /// Number of `HeadView` heads mounted in this catalog.
    #[inline]
    pub fn head_count(&self) -> usize {
        self.heads.len()
    }

    /// Number of `BZCV01` const value records mounted in this catalog.
    #[inline]
    pub fn const_count(&self) -> usize {
        self.consts.len()
    }

    /// Returns a worker-local [`TableSet`] over the catalog's [`ImplShelf`] (and optional paging
    /// [`ShelfSource`] via [`TableSet::paged`]), with zero crate-wide impl re-filing.
    pub fn table_set<'a>(&self, alloc: Alloc<'a>) -> Option<TableSet<'a>>
    where
        'm: 'a,
    {
        let shelf = self.impl_shelf?;
        match self.shelf_source {
            Some(source) => Some(TableSet::paged(shelf, source, alloc)),
            None => Some(TableSet::lent(shelf, alloc)),
        }
    }

    /// Resolves a single `RefEntry` of `owner` into a [`ResolvedRef<'m>`] proof token.
    ///
    /// Rejects any missing item immediately with [`CatalogError::MissingRef`].
    pub fn resolve_ref(&self, owner: VerifiedUnified<'m>, entry: RefEntry) -> Result<ResolvedRef<'m>, CatalogError> {
        let key = entry.item_key();
        if let Some(&local) = owner.local_items().iter().find(|li| li.item_key() == key) {
            return Ok(ResolvedRef {
                entry,
                target: ResolvedTarget::LocalItem { owner, entry: local },
            });
        }
        if let Some(head) = self.head(key) {
            return Ok(ResolvedRef {
                entry,
                target: ResolvedTarget::Head(head),
            });
        }
        Err(CatalogError::MissingRef { owner: owner.owner(), missing: key })
    }

    /// Resolves EVERY [`RefEntry`] in `owner.refs()` up front (sorted identically to `owner.refs()`),
    /// returning a proof slice in `alloc` or failing immediately with [`CatalogError::MissingRef`]
    /// on the first missing reference.
    pub fn resolve_body_refs<'a>(
        &self,
        owner: VerifiedUnified<'m>,
        alloc: Alloc<'a>,
    ) -> Result<AVec<'a, ResolvedRef<'m>>, CatalogError> {
        let refs = owner.refs();
        let mut out = AVec::with_capacity_in(refs.len(), alloc);
        for &entry in refs {
            out.push(self.resolve_ref(owner, entry)?);
        }
        Ok(out)
    }
}

/// Builder that assembles and canonically sorts a lock-free [`UnifiedCatalog<'m, A>`] in `alloc`.
pub struct UnifiedCatalogBuilder<'m, A: Allocator = Alloc<'m>> {
    bodies: Vec<(ItemKey, VerifiedUnified<'m>), A>,
    heads: Vec<(ItemKey, HeadView<'m>), A>,
    consts: Vec<(ItemKey, VerifiedBzcv<'m>), A>,
    impl_shelf: Option<&'m ImplShelf>,
    shelf_source: Option<&'m dyn ShelfSource>,
    lang_fns: Vec<(&'static str, ItemKey), A>,
    lang_adts: Vec<(LangItem, ItemKey), A>,
}

impl<'m, A: Allocator + Copy> UnifiedCatalogBuilder<'m, A> {
    /// Creates an empty builder backed by explicit allocator `alloc`.
    pub fn new_in(alloc: A) -> UnifiedCatalogBuilder<'m, A> {
        UnifiedCatalogBuilder {
            bodies: Vec::new_in(alloc),
            heads: Vec::new_in(alloc),
            consts: Vec::new_in(alloc),
            impl_shelf: None,
            shelf_source: None,
            lang_fns: Vec::new_in(alloc),
            lang_adts: Vec::new_in(alloc),
        }
    }
}

impl<'m, A: Allocator> UnifiedCatalogBuilder<'m, A> {

    /// Verifies `bytes` as a `BZIR01` record via `blaze_body::unified::open` and registers it.
    pub fn add_body_bytes(&mut self, bytes: &'m [u8]) -> Result<VerifiedUnified<'m>, CatalogError> {
        let ir = blaze_body::unified::open(bytes).map_err(CatalogError::Body)?;
        self.bodies.push((ir.owner(), ir));
        Ok(ir)
    }

    /// Registers an already-verified [`VerifiedUnified<'m>`] body record.
    pub fn add_verified_body(&mut self, body: VerifiedUnified<'m>) -> &mut Self {
        self.bodies.push((body.owner(), body));
        self
    }

    /// Verifies `bytes` as a `BZHV` or `BZHD` head record and registers it under its key.
    pub fn add_head_bytes(&mut self, bytes: &'m [u8]) -> Result<HeadView<'m>, CatalogError> {
        let head = HeadView::open(bytes).map_err(CatalogError::Head)?;
        self.heads.push((head.key(), head));
        Ok(head)
    }

    /// Registers an already-verified [`HeadView<'m>`] under `key`.
    pub fn add_head_view(&mut self, key: ItemKey, head: HeadView<'m>) -> &mut Self {
        self.heads.push((key, head));
        self
    }

    /// Verifies `bytes` as a `BZCV01` constant value record and registers it under `key`.
    pub fn add_bzcv_bytes(&mut self, key: ItemKey, bytes: &'m [u8]) -> Result<VerifiedBzcv<'m>, CatalogError> {
        let cv = blaze_body_eval::bzcv::decode(bytes).map_err(CatalogError::ConstValue)?;
        self.consts.push((key, cv));
        Ok(cv)
    }

    /// Registers an already-verified [`VerifiedBzcv<'m>`] under `key`.
    pub fn add_verified_bzcv(&mut self, key: ItemKey, cv: VerifiedBzcv<'m>) -> &mut Self {
        self.consts.push((key, cv));
        self
    }

    /// Attaches a pre-indexed [`ImplShelf`] from `Stage::Heads`.
    pub fn with_impl_shelf(&mut self, shelf: &'m ImplShelf) -> &mut Self {
        self.impl_shelf = Some(shelf);
        self
    }

    /// Attaches a paging [`ShelfSource`] used with [`ImplShelf`] via [`TableSet::paged`].
    pub fn with_shelf_source(&mut self, source: &'m dyn ShelfSource) -> &mut Self {
        self.shelf_source = Some(source);
        self
    }

    /// Registers a lang fn item (`#[lang = "..."]`).
    pub fn add_lang_fn(&mut self, name: &'static str, key: ItemKey) -> &mut Self {
        self.lang_fns.push((name, key));
        self
    }

    /// Registers a lang ADT item.
    pub fn add_lang_adt(&mut self, item: LangItem, key: ItemKey) -> &mut Self {
        self.lang_adts.push((item, key));
        self
    }

    /// Canonically sorts all tables and refuses duplicate keys (Rule 21 & Rule 25).
    pub fn build(mut self) -> Result<UnifiedCatalog<'m, A>, CatalogError> {
        self.bodies.sort_unstable_by_key(|&(k, _)| k.0);
        if let Some(pair) = self.bodies.windows(2).find(|w| w[0].0 == w[1].0) {
            return Err(CatalogError::DuplicateEntry { what: "BZIR01 body", key: pair[0].0 });
        }
        self.heads.sort_unstable_by_key(|&(k, _)| k.0);
        if let Some(pair) = self.heads.windows(2).find(|w| w[0].0 == w[1].0) {
            return Err(CatalogError::DuplicateEntry { what: "head", key: pair[0].0 });
        }
        self.consts.sort_unstable_by_key(|&(k, _)| k.0);
        if let Some(pair) = self.consts.windows(2).find(|w| w[0].0 == w[1].0) {
            return Err(CatalogError::DuplicateEntry { what: "BZCV01 const", key: pair[0].0 });
        }
        self.lang_fns.sort_unstable_by_key(|&(n, _)| n);
        self.lang_fns.dedup_by_key(|(n, _)| *n);
        self.lang_adts.sort_unstable_by_key(|&(l, _)| lang_item_ordinal(l));
        self.lang_adts.dedup_by_key(|(l, _)| lang_item_ordinal(*l));
        Ok(UnifiedCatalog {
            bodies: self.bodies,
            heads: self.heads,
            consts: self.consts,
            impl_shelf: self.impl_shelf,
            shelf_source: self.shelf_source,
            lang_fns: self.lang_fns,
            lang_adts: self.lang_adts,
        })
    }
}

fn lang_item_ordinal(item: LangItem) -> u8 {
    match item {
        LangItem::ManuallyDrop => 0,
        _ => 255,
    }
}

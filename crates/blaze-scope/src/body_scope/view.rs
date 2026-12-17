//! A `BodyScope` record read in place (D189 step 5's reader): the bytes [`BodyScope::write`]
//! wrote, checked once when opened (layout, version, order, every block's scope record through
//! blaze-surface's `ScopeView::read`), then answered without a copy. A reader of a body's block
//! names (blaze-ladder front2/scope_table.rs `BlockNames::Bodies`) and the store's loader read
//! this, never the builder's `BodyScope`.
//!
//! The record must be placed at a multiple of `blaze_format::ALIGN` (as the store places every
//! record): each block's scope record is written at such an offset from the record's start.

#![blaze::sans_io]

use core::fmt;

use blaze_format::FormatError;
use blaze_id::ItemKey;
use blaze_ids::ContentId;
use blaze_own::blaze_int::idx;
use blaze_own::Alloc;
use blaze_surface::{Binding, Namespace, ScopeView};

use super::{BODY_SCOPE_VERSION, BodyScope, MAGIC};
use crate::blocks::ModuleOrigin;
use crate::guarded::GuardedVec;

/// Why bytes are not a `BodyScope` record, naming where (rule 19).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum BodyScopeReadError {
    /// The bytes do not start with the record's magic.
    Magic,
    /// A record of another version: it is rebuilt, never read (rule 26).
    Version { found: u32 },
    /// The record ends inside a field that starts at byte `at`.
    Short { at: usize },
    /// The first invalid UTF-8 sequence in a name starts at byte `at`.
    Text { at: usize },
    /// The blocks are not in strictly increasing order of module key (block `at`).
    Order { at: usize },
    /// Unknown module origin or a written block ordinal on a named module.
    Origin { module: ItemKey },
    /// A scope row belongs to a different module.
    ScopeModule { module: ItemKey, found: ItemKey },
    /// Block `module`'s scope record does not read.
    Scope { module: ItemKey, error: FormatError },
    /// Bytes are left after the record's last field, from `at`.
    Trailing { at: usize },
}

impl fmt::Display for BodyScopeReadError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            BodyScopeReadError::Magic => write!(f, "a body scope record (D189): the bytes are no body scope record"),
            BodyScopeReadError::Version { found } => write!(f, "a body scope record (D189): version {found}, this blaze reads {BODY_SCOPE_VERSION}"),
            BodyScopeReadError::Short { at } => write!(f, "a body scope record (D189): it ends inside the field at byte {at}"),
            BodyScopeReadError::Text { at } => write!(f, "a body scope record (D189): invalid UTF-8 in a name at byte {at}"),
            BodyScopeReadError::Order { at } => write!(f, "a body scope record (D189): block {at} is out of order"),
            BodyScopeReadError::Origin { module } => write!(f, "a body scope record (D189): invalid block origin for {module:?}"),
            BodyScopeReadError::ScopeModule { module, found } => write!(f, "a body scope record (D189): block {module:?} holds the scope of {found:?}"),
            BodyScopeReadError::Scope { module, error } => write!(f, "a body scope record (D189): block {module:?}'s scope does not read: {error:?}"),
            BodyScopeReadError::Trailing { at } => write!(f, "a body scope record (D189): bytes are left from byte {at}"),
        }
    }
}

/// One impl the body's blocks write, as the record holds it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ImplAt<'a> {
    pub key: ItemKey,
    pub module: ItemKey,
    pub header: &'a str,
}

/// A `BodyScope` record, checked once.
#[derive(Debug)]
pub struct BodyScopeView<'a> {
    pub key: ContentId,
    pub reads: ContentId,
    /// The impl rows' digest (version 3): what the crate's merged impl table is keyed by
    /// (super::merged).
    pub impl_rows: ContentId,
    /// Each block's module and scope, by module key.
    blocks: GuardedVec<'a, (ItemKey, ScopeView<'a>, ModuleOrigin)>,
    /// Each written block's ordinal ([`super::BlockRow::ordinal`]) and its index in `blocks`,
    /// sorted by ordinal: a block entered by the body's own numbering of its blocks
    /// ([`BodyScopeView::binding_at`]), never by a module key another strategy made.
    ordinals: GuardedVec<'a, (u32, u32)>,
    pub impls: GuardedVec<'a, ImplAt<'a>>,
    pub outermost: GuardedVec<'a, ItemKey>,
    pub cut: Option<u32>,
}

struct Cursor<'a> {
    bytes: &'a [u8],
    at: usize,
}

impl<'a> Cursor<'a> {
    fn take(&mut self, n: usize) -> Result<&'a [u8], BodyScopeReadError> {
        let end = self.at.checked_add(n).ok_or(BodyScopeReadError::Short { at: self.at })?;
        let out = self.bytes.get(self.at..end).ok_or(BodyScopeReadError::Short { at: self.at })?;
        self.at = end;
        Ok(out)
    }

    fn array<const N: usize>(&mut self) -> Result<[u8; N], BodyScopeReadError> {
        let mut out = [0u8; N];
        out.copy_from_slice(self.take(N)?);
        Ok(out)
    }

    fn key(&mut self) -> Result<ItemKey, BodyScopeReadError> {
        Ok(ItemKey(ContentId(self.array::<32>()?)))
    }

    fn u32(&mut self) -> Result<u32, BodyScopeReadError> {
        Ok(u32::from_le_bytes(self.array::<4>()?))
    }

    /// A count or a length: never more than the bytes left, so no reader allocates by it.
    fn count(&mut self) -> Result<usize, BodyScopeReadError> {
        let at = self.at;
        let n = u64::from_le_bytes(self.array::<8>()?);
        usize::try_from(n).ok().filter(|n| *n <= self.bytes.len() - self.at).ok_or(BodyScopeReadError::Short { at })
    }

    fn str(&mut self) -> Result<&'a str, BodyScopeReadError> {
        let len = self.count()?;
        let at = self.at;
        core::str::from_utf8(self.take(len)?).map_err(|error| BodyScopeReadError::Text { at: at + error.valid_up_to() })
    }
}

/// The view is covariant in its lifetime (slices, `&str`, `GuardedVec`, `ScopeView`):
/// front2 hands `&'n BodyScopeView<'n>` out of a lifetime-free trait (locals.rs `BodyScopes`)
/// and keeps `Locals<'n>` covariant. A field that breaks it fails to compile here.
#[expect(dead_code, reason = "a compile-time proof of covariance, never called")]
fn covariant<'s, 'l: 's>(view: BodyScopeView<'l>) -> BodyScopeView<'s> {
    view
}

impl<'a> BodyScopeView<'a> {
    /// The record in `bytes` (placed at a multiple of `blaze_format::ALIGN`), checked once.
    pub fn read(bytes: &'a [u8], alloc: Alloc<'a>) -> Result<BodyScopeView<'a>, BodyScopeReadError> {
        let mut c = Cursor { bytes, at: 0 };
        if c.array::<4>()? != MAGIC {
            return Err(BodyScopeReadError::Magic);
        }
        let found = c.u32()?;
        if found != BODY_SCOPE_VERSION {
            return Err(BodyScopeReadError::Version { found });
        }
        let key = ContentId(c.array::<32>()?);
        let reads = ContentId(c.array::<32>()?);
        let impl_rows = ContentId(c.array::<32>()?);
        let n = c.count()?;
        let mut blocks: GuardedVec<'a, (ItemKey, ScopeView<'a>, ModuleOrigin)> = GuardedVec::new_in(alloc);
        let mut ordinals = GuardedVec::new_in(alloc);
        for at in 0..n {
            let module = c.key()?;
            if blocks.last().map_or(false, |b| b.0 >= module) {
                return Err(BodyScopeReadError::Order { at });
            }
            let origin = match c.array::<1>()?[0] {
                0 => ModuleOrigin::Named,
                1 => ModuleOrigin::AnonBlock,
                _ => return Err(BodyScopeReadError::Origin { module }),
            };
            let ordinal = c.u32()?;
            if ordinal != u32::MAX {
                if !origin.is_block() {
                    return Err(BodyScopeReadError::Origin { module });
                }
                let index = u32::try_from(blocks.len()).map_err(|_| BodyScopeReadError::Order { at })?;
                ordinals.push((ordinal, index));
            }
            let _parent = c.key()?;
            for _ in 0..c.count()? {
                c.take(1)?;
                c.str()?;
                c.key()?;
                c.take(1)?;
            }
            let len = c.count()?;
            let aligned = crate::names_record::padded_end(c.at)
                .ok_or(BodyScopeReadError::Short { at: c.at })?;
            c.take(aligned - c.at)?;
            let scope = ScopeView::read(c.take(len)?).map_err(|error| BodyScopeReadError::Scope { module, error })?;
            if scope.module() != module {
                return Err(BodyScopeReadError::ScopeModule { module, found: scope.module() });
            }
            blocks.push((module, scope, origin));
        }
        let mut impls = GuardedVec::new_in(alloc);
        for _ in 0..c.count()? {
            let key = c.key()?;
            let module = c.key()?;
            let header = c.str()?;
            impls.push(ImplAt { key, module, header });
        }
        for _ in 0..c.count()? {
            c.key()?;
            c.key()?;
            c.str()?;
        }
        let mut outermost = GuardedVec::new_in(alloc);
        for at in 0..c.count()? {
            let block = c.key()?;
            if outermost.last().map_or(false, |&last| last >= block) {
                return Err(BodyScopeReadError::Order { at });
            }
            let i = blocks.binary_search_by_key(&block, |b| b.0).map_err(|_| BodyScopeReadError::Origin { module: block })?;
            if !blocks.get(i).map_or(false, |b| b.2.is_block()) {
                return Err(BodyScopeReadError::Origin { module: block });
            }
            outermost.push(block);
        }
        let cut = c.u32()?;
        let cut = (cut != u32::MAX).then_some(cut);
        if c.at != bytes.len() {
            return Err(BodyScopeReadError::Trailing { at: c.at });
        }
        ordinals.sort_unstable();
        for pair in ordinals.windows(2) {
            if let [(left, _), (right, at)] = pair {
                if left == right {
                    return Err(BodyScopeReadError::Order { at: idx(*at) });
                }
            }
        }
        Ok(BodyScopeView { key, reads, impl_rows, blocks, ordinals, impls, outermost, cut })
    }

    /// The direct binding of `name` in `ns` in the body's written block `ordinal` (its `{`'s
    /// place among the body's written blocks), before its globs: `None` when the body has no
    /// such written block (a gap, never "unbound").
    pub fn binding_at(&self, ordinal: u32, ns: Namespace, name: &str) -> Option<Option<Binding>> {
        let i = self.ordinals.binary_search_by_key(&ordinal, |o| o.0).ok()?;
        Some(self.blocks.get(idx(self.ordinals.get(i)?.1))?.1.get(ns, name))
    }

    /// The direct binding of `name` in `ns` in block `module`, before its globs: `None` when
    /// `module` is no block of this body (a gap, never "unbound").
    pub fn binding(&self, module: ItemKey, ns: Namespace, name: &str) -> Option<Option<Binding>> {
        let i = self.blocks.binary_search_by_key(&module, |b| b.0).ok()?;
        Some(self.blocks.get(i)?.1.get(ns, name))
    }

    /// Whether a module is a generated block or a declaration copied from the body.
    pub fn module_origin(&self, module: ItemKey) -> Option<ModuleOrigin> {
        match self.blocks.binary_search_by_key(&module, |b| b.0) {
            Ok(i) => self.blocks.get(i).map(|b| b.2),
            Err(_) => None,
        }
    }

    /// The blocks' modules, in key order.
    pub fn modules(&self) -> impl ExactSizeIterator<Item = ItemKey> + '_ {
        self.blocks.iter().map(|b| b.0)
    }
}

impl BodyScope<'_> {
    /// Whether `view` (this record's bytes read back) answers every name each block declares as
    /// this builder does, and holds its key, read list, impls and outermost blocks: the
    /// round trip a restore must pass (rule 26). The first difference, named, else `None`.
    pub fn differs_from(&self, view: &BodyScopeView<'_>) -> Option<RoundTripDiff> {
        if self.key != view.key || self.reads != view.reads || self.impl_rows != view.impl_rows {
            return Some(RoundTripDiff::Key);
        }
        if self.blocks.len() != view.blocks.len() {
            return Some(RoundTripDiff::Blocks);
        }
        for b in self.blocks.iter() {
            if view.module_origin(b.module) != Some(b.origin) {
                return Some(RoundTripDiff::Blocks);
            }
            for &(ns, name, _) in b.declared.iter() {
                let built = b.scope.0.get(ns, name).copied();
                if view.binding(b.module, ns, name) != Some(built) {
                    return Some(RoundTripDiff::Binding { module: b.module });
                }
            }
        }
        let impls_equal = self.impls.len() == view.impls.len() && self.impls.iter().zip(view.impls.iter()).all(|(a, b)| a.key == b.key && a.module == b.module && a.header == b.header);
        if !impls_equal {
            return Some(RoundTripDiff::Impls);
        }
        if self.cut != view.cut || self.outermost.as_slice() != view.outermost.as_slice() {
            return Some(RoundTripDiff::Outermost);
        }
        None
    }
}

/// Where a record read back first differs from its builder.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RoundTripDiff {
    Key,
    Blocks,
    Binding { module: ItemKey },
    Impls,
    Outermost,
}

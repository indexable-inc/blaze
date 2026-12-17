//! A body's names as written: the checker asks `resolve_path` by name hashes
//! (`Name::of(text)`), and the names library resolves written text, so each name the body's
//! lowering interned is read back from its range in the lowering's own text (the item's text
//! or a macro's expansion, [`ZirBodyView::text_at`]). A hash the table does not hold is the
//! [`Unspelled`] refusal, never a guess.

use std::boxed::Box;

use blaze_hash::cap::Map;
use blaze_id::ItemKey as LibKey;
use blaze_zir::body::{TextAt, ZirBodyView};
use blaze_zir::body::form::NameIdx;
use blaze_own::Alloc;
use blaze_typeck::Name;

use crate::guarded::Covariant;

use super::source::NamesSource;
use super::types::Why;

/// The path heads blaze-zir writes as synthetic segments (blaze-zir's `push_segments`).
const FIXED: [(Name, &str); 6] = [
    (Name::of("self"), "self"),
    (Name::of("super"), "super"),
    (Name::of("crate"), "crate"),
    (Name::of("Self"), "Self"),
    (Name::of("$crate"), "$crate"),
    (Name::of("{{root}}"), "{{root}}"),
];

/// Inline capacity for small/medium bodies so `Spelling::of` and `Spelling::fixed` make zero heap
/// allocations on the common case.
const INLINE_CAP: usize = 24;

/// A name hash the body's lowering holds no text for.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Unspelled(pub Name);

pub(super) struct DefaultSite<'b> {
    pub scope_owner: blaze_typeck::ItemKey,
    pub blocks: super::block_traits::BlockTraits,
    pub spell: Spelling<'b>,
    pub marks: &'b [Option<blaze_zir::body::mark_site::TextMark>],
    pub namespaces: &'b [blaze_typeck::zir::PathNs],
}

enum Entries<'b> {
    Inline {
        entries: [(Name, &'b str); INLINE_CAP],
        len: usize,
    },
    Map(Covariant<'static, Map<Name, &'b str>>),
    Defaults {
        active: &'b core::sync::atomic::AtomicUsize,
        sites: &'b [DefaultSite<'b>],
    },
}

/// Each name of one body by its hash.
pub struct Spelling<'b> {
    entries: Entries<'b>,
}

impl<'b> Spelling<'b> {
    pub(super) fn defaults(
        active: &'b core::sync::atomic::AtomicUsize,
        sites: &'b [DefaultSite<'b>],
    ) -> Self {
        Self { entries: Entries::Defaults { active, sites } }
    }

    pub(super) fn default_paths(&self) -> Option<&'b DefaultSite<'b>> {
        match &self.entries {
            Entries::Defaults { active, sites } => sites.get(active.load(core::sync::atomic::Ordering::Relaxed)),
            Entries::Map(_) | Entries::Inline { .. } => None,
        }
    }

    /// The names `view`'s lowering interned with a range (a synthetic name has an empty one
    /// and is one of [`FIXED`] or no path segment).
    pub fn of(view: &ZirBodyView<'b>) -> Result<Spelling<'b>, Why> {
        Self::of_in(view, Alloc::global())
    }

    /// Attach the library key before a malformed lowering reaches a refusal cache.
    pub(super) fn of_body(body: &'b super::body::Body<'_>) -> Result<Spelling<'b>, Why> {
        Self::of_in_typed(&body.lowered.view(), Alloc::global(), body.item)
    }

    /// Like [`Spelling::of`], allocating any overflow table in `alloc`.
    pub fn of_in(view: &ZirBodyView<'b>, alloc: Alloc<'static>) -> Result<Spelling<'b>, Why> {
        Self::read(view, alloc, Why::from)
    }

    pub(super) fn of_in_typed(view: &ZirBodyView<'b>, alloc: Alloc<'static>, item: LibKey) -> Result<Spelling<'b>, Why> {
        Self::read(view, alloc, |cause| Why::body_source(item, cause))
    }

    fn read(view: &ZirBodyView<'b>, alloc: Alloc<'static>, source: impl Fn(TextAt) -> Why) -> Result<Spelling<'b>, Why> {
        let written = |i: usize| -> Result<Option<&'b str>, Why> {
            let idx = blaze_own::blaze_int::len32(i)?;
            let range = view.name_range(NameIdx(idx)).map_err(|row| source(TextAt::Row(row)))?;
            let text = view.text_at(range).map_err(&source)?;
            Ok((!text.is_empty()).then(|| text.strip_prefix("r#").unwrap_or(text)))
        };
        if view.names.len() <= INLINE_CAP {
            let mut entries = [(Name(0), ""); INLINE_CAP];
            let mut len = 0usize;
            for (i, &hash) in view.names.iter().enumerate() {
                let Some(text) = written(i)? else { continue };
                if let Some(slot) = entries.get_mut(len) {
                    *slot = (Name(hash), text);
                    len += 1;
                }
            }
            return Ok(Spelling { entries: Entries::Inline { entries, len } });
        }
        let mut by_name = with alloc = alloc {
            Covariant::new(Map::with_capacity(view.names.len()), alloc)
        };
        for (i, &hash) in view.names.iter().enumerate() {
            let Some(text) = written(i)? else { continue };
            with alloc = alloc {
                by_name.insert(Name(hash), text);
            }
        }
        Ok(Spelling { entries: Entries::Map(by_name) })
    }

    /// The spelling of no body: only the synthetic heads ([`FIXED`]). For a world that asks
    /// questions over ground types and resolves no written path (front2/const_project.rs: a
    /// projection normalized for a constant's layout); any name it is asked is [`Unspelled`].
    pub fn fixed() -> Spelling<'static> {
        Spelling { entries: Entries::Inline { entries: [(Name(0), ""); INLINE_CAP], len: 0 } }
    }

    pub fn get(&self, n: Name) -> Result<&'b str, Unspelled> {
        let found = match &self.entries {
            Entries::Inline { entries, len } => entries.get(..*len).unwrap_or(&[]).iter().rev().find(|(k, _)| *k == n).map(|&(_, s)| s),
            Entries::Map(by_name) => by_name.get().0.get(&n).copied(),
            Entries::Defaults { active, sites } => {
                let at = active.load(core::sync::atomic::Ordering::Relaxed);
                return sites.get(at).ok_or(Unspelled(n))?.spell.get(n);
            }
        };
        if let Some(s) = found {
            return Ok(s);
        }
        FIXED.iter().find(|(k, _)| *k == n).map(|&(_, s)| s).ok_or(Unspelled(n))
    }
}

/// Why a name could not be spelled from an item's own text ([`spell_in_item`]).
#[derive(Debug)]
pub enum ItemUnspelled {
    /// The names library holds no text for the item.
    NoText(LibKey),
    /// Its head did not lower (heads.rs `lower`).
    Head(super::heads::HeadError),
    /// Its lowering's names did not read back.
    Names(Why),
    /// Its lowering interns no such name.
    Absent(LibKey, Unspelled),
}

/// The spelling of `n` in the head of `item` as its own text writes it: a name a finding
/// carries that the body never wrote (E0063's unwritten field, named by the ADT's head). The
/// item's head is lowered again from its text and read as a body's is ([`Spelling::of_in`]),
/// its table in `alloc` (scratch: gone when this returns).
pub fn spell_in_item<'n, S: NamesSource<'n>>(names: S, item: LibKey, n: Name, alloc: Alloc<'static>) -> Result<Box<str>, ItemUnspelled> {
    let text = names.text_of(item).ok_or(ItemUnspelled::NoText(item))?.text;
    super::heads::with_lowered(names, item, text, |view| {
        let spell = Spelling::of_in_typed(view, alloc, item).map_err(ItemUnspelled::Names)?;
        spell.get(n).map(Box::from).map_err(|u| ItemUnspelled::Absent(item, u))
    })
    .map_err(ItemUnspelled::Head)?
}

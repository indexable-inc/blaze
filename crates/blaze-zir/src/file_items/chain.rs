//! An item's chain: where it is in its text by names, the one identity of an item that no edit
//! elsewhere in the file moves (rule 71; end-state.md D157).
//!
//! The bytes hashed, for the item and then each entry it is written in, up to the text's root:
//! the kind's byte (`ItemKind::byte`), the name as written (its length as a little-endian
//! `u32`, then its bytes; empty for an entry with no name), the disambiguator (little-endian
//! `u32`) and, for an entry with no name (an impl, a `use`, a macro call), its head
//! ([`head_of`], 32 bytes), so two unnamed siblings never share a chain. The domain is the one
//! the items record was first written under, so a record written before the move still reads.

use blaze_ids::{ContentId, Hasher};
use blaze_surface::{FileItem, FileItemsView, Item, ItemIndex, ItemKind};

use super::Outline;

/// The domain of an item's chain digest. Its text names blaze-scope because the items record's
/// grain rows were first written under it: the bytes did not change when the function moved.
pub const CHAIN_DOMAIN: &str = "blaze-scope item chain 1";

/// `item`'s chain in `outline` of `text` (see the module docs for the bytes). A walk up the
/// parents, no recursion; nothing of the machine, a path or a position is hashed.
pub fn item_chain(outline: &Outline<'_>, item: &Item, text: &str) -> ContentId {
    chain_from(outline, Some(item), text)
}

/// The chain of the entry at `at`: [`item_chain`] by index.
pub fn chain_at(outline: &Outline<'_>, at: ItemIndex, text: &str) -> ContentId {
    chain_from(outline, outline.items.get(at.at()), text)
}

fn chain_from<'o>(outline: &'o Outline<'_>, at: Option<&'o Item>, text: &str) -> ContentId {
    let chain = core::iter::successors(at, |entry| {
        let parent = outline.items.get(entry.parent?.at())?;
        (parent.end.0 >= entry.end.0 && parent.parent < entry.parent).then_some(parent)
    });
    chain_digest(
        CHAIN_DOMAIN,
        chain.map(|entry| {
            let name = entry.name.and_then(|range| entry.checked_in_file(range))
                .and_then(|range| range.get(text)).unwrap_or_default();
            (
                entry.kind().byte(),
                name,
                entry.disambiguator,
                entry.name.is_none().then(|| head_of(entry)),
            )
        }),
    )
}

impl crate::ZirView<'_> {
    /// The name resolver's chain for an index in the exact FileItems projection.
    pub fn item_chain(self, index: ItemIndex) -> Option<ContentId> {
        let file = self.file_items()?;
        Some(file_chain(file, file.item(index)?))
    }
}

pub(crate) fn file_chain<'a>(file: FileItemsView<'a>, entry: FileItem<'a>) -> ContentId {
    let parents = core::iter::successors(Some(entry), |entry| {
        let parent = file.item(entry.parent?)?;
        (parent.parent < entry.parent).then_some(parent)
    });
    chain_digest(
        CHAIN_DOMAIN,
        parents.map(|entry| {
            (
                entry.kind().byte(),
                entry.name,
                entry.disambiguator,
                entry.item.name.is_none().then(|| head_of(&entry.item)),
            )
        }),
    )
}

/// Encode a chain as kind, length-delimited name, disambiguator, and the head of unnamed items.
pub fn chain_digest<'a>(
    domain: &'static str,
    entries: impl IntoIterator<Item = (u8, &'a str, u32, Option<ContentId>)>,
) -> ContentId {
    let mut hash = Hasher::new(domain);
    for (kind, name, disambiguator, head) in entries {
        let Ok(len) = u32::try_from(name.len()) else { return ContentId([0; 32]); };
        hash.update(&[kind])
            .update(&len.to_le_bytes())
            .update(name.as_bytes())
            .update(&disambiguator.to_le_bytes());
        if let Some(head) = head {
            hash.update(&head.0);
        }
    }
    hash.finish()
}

/// The piece of `item`'s bytes its facts (kind, name, module, key, constructor, impl header)
/// are read from: its signature's digest, or its whole digest where the body is part of those
/// facts (a struct's, enum's or union's fields say whether it is its own constructor; a macro
/// definition's or an item-position macro call's tokens make names).
pub fn head_of(item: &Item) -> ContentId {
    match item.kind() {
        ItemKind::Struct
        | ItemKind::Enum
        | ItemKind::Union
        | ItemKind::Variant
        | ItemKind::MacroRules
        | ItemKind::Macro2
        | ItemKind::MacroCall
        | ItemKind::Error
        | ItemKind::Unhandled => item.hash,
        ItemKind::Function
        | ItemKind::Trait
        | ItemKind::Impl
        | ItemKind::Const
        | ItemKind::Static
        | ItemKind::TypeAlias
        | ItemKind::Module
        | ItemKind::Use
        | ItemKind::ExternCrate
        | ItemKind::Field
        | ItemKind::TraitAlias
        | ItemKind::ExternBlock => item.signature_hash,
    }
}

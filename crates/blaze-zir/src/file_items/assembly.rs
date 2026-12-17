//! Putting retained top-level part outlines together.

use blaze_hash::{BuildKeyHasher, cap::Map};
use blaze_ids::ContentId;
use blaze_own::{Alloc, cap::Vec};
use crate::scratch::{Guarded, guard, vector};
use blaze_surface::{Attr, AttrSpan, ErrorOrigin, Item, ItemFlags, ItemIndex, SyntaxError};

use super::Outline;
use crate::BpTree;

fn wide(at: u32) -> usize {
    usize::try_from(at).unwrap_or(usize::MAX)
}

/// One part of an [`Assembled`] file: where it starts, and what comes before it.
#[derive(Clone, Copy)]
struct Placed<'o, 'a> {
    /// The file offset the part starts at.
    base: u32,
    /// The file's entries and attributes before the part's.
    items: u32,
    attrs: u32,
    outline: &'o Outline<'a>,
}

/// A file's outline as its parts' outlines ([`split_top_level`](crate::split_top_level),
/// [`outline_item`](super::outline_item)), each kept in its own offsets and borrowed, not
/// copied: equal, entry by entry, to the outline of the whole file ([`Assembled::to_outline`]).
/// What putting the parts together changes is computed when an entry is read: its file range,
/// parent and end, and an error's range, move by its part's base; its attributes' span by the
/// attributes before. The one change that is not a move, a top-level disambiguator counted
/// over every part's sibling keys, is held in a side table of the entries where it differs
/// from the part's own count, which is empty unless one key is written in two parts.
///
/// Making one costs one step a part and one table probe a top-level entry, the parts' sibling
/// keys; no entry, attribute or message is copied. An entry is read by a binary search over
/// the parts.
pub struct Assembled<'o, 'a> {
    parts: Guarded<'a, Vec<Placed<'o, 'a>>>,
    /// By file entry index, in order: each top-level entry whose disambiguator in the file is
    /// not its part's.
    disambiguators: Guarded<'a, Vec<(ItemIndex, u32)>>,
    /// The file's entries and attributes.
    items: u32,
    attrs: u32,
    flags: ItemFlags,
}

impl<'o, 'a> Assembled<'o, 'a> {
    /// The file whose parts' outlines are `parts`, each with the file offset its part starts
    /// at, in order.
    ///
    /// Incompatible parts or unrepresentable offsets yield no entries, every flag,
    /// and a diagnostic. No partial assembly is published.
    pub fn new(
        parts: impl Iterator<Item = (u32, &'o Outline<'a>)>,
    ) -> Assembled<'o, 'a> using alloc: Alloc<'a> {
        if let Some(assembled) = Self::try_new(parts) {
            return assembled;
        }
        // A valid empty parts list has no flags.
        Self {
            parts: vector::<Placed<'o, 'a>>(alloc),
            disambiguators: vector::<(ItemIndex, u32)>(alloc),
            items: 0, attrs: 0,
            flags: ItemFlags::UNSAFE | ItemFlags::FOREIGN | ItemFlags::ASM | ItemFlags::MACRO_CALL,
        }
    }

    fn try_new(
        parts: impl Iterator<Item = (u32, &'o Outline<'a>)>,
    ) -> Option<Self> using alloc: Alloc<'a> {
        let mut placed = vector::<Placed<'o, 'a>>(alloc);
        let mut disambiguators = vector::<(ItemIndex, u32)>(alloc);
        let mut siblings = guard(Map::<ContentId, u32, BuildKeyHasher>::with_hasher(
            BuildKeyHasher::default(),
        ), alloc);
        let (mut items, mut attrs, mut flags) = (0u32, 0u32, ItemFlags::NONE);
        let mut messages = 0u32;
        let mut occupied_end = 0u32;
        for (base, outline) in parts {
            // Never assemble overlapping parts or charge the same source
            // bytes repeatedly to the output column reservations.
            if base < occupied_end {
                return None;
            }
            occupied_end = base;
            if let Some(first) = placed.first() {
                if outline.file_attrs.start != outline.file_attrs.end
                    || !outline.own_flags.is_empty()
                    || first.outline.verification != outline.verification
                    || first.outline.extensions != outline.extensions
                {
                    return None;
                }
            }
            let Ok(item_count) = u32::try_from(outline.items.len()) else { return None };
            let Ok(attr_count) = u32::try_from(outline.attrs.len()) else { return None };
            let Ok(message_bytes) = u32::try_from(outline.messages.len()) else { return None };
            let next_items = items.checked_add(item_count)?;
            let next_attrs = attrs.checked_add(attr_count)?;
            messages = messages.checked_add(message_bytes)?;
            for error in outline.errors.iter() {
                occupied_end = occupied_end.max(error.range.checked_shifted(base)?.end);
            }
            for &(at, key) in outline.keys.iter() {
                let seen = siblings.entry(key).or_insert(0);
                let item = outline.items.get(at.at())?;
                occupied_end = occupied_end.max(item.range.checked_shifted(base)?.end);
                let own = item.disambiguator;
                if *seen != own {
                    disambiguators.push((ItemIndex(at.0.checked_add(items)?), *seen));
                }
                *seen = seen.checked_add(1)?;
            }
            placed.push(Placed { base, items, attrs, outline });
            items = next_items;
            attrs = next_attrs;
            flags |= outline.flags;
        }
        Some(Assembled { parts: placed, disambiguators, items, attrs, flags })
    }

    /// How many entries the file has.
    pub fn len(&self) -> usize {
        wide(self.items)
    }

    /// Whether the file has no entry.
    pub fn is_empty(&self) -> bool {
        self.items == 0
    }

    /// Every flag the file's tokens set: its parts' together, without an entry read.
    pub fn flags(&self) -> ItemFlags {
        self.flags
    }

    /// The part holding entry `at`.
    fn part_of(&self, at: ItemIndex) -> Option<(&Placed<'o, 'a>, &'o Item)> {
        let after = self.parts.partition_point(|part| part.items <= at.0);
        let part = self.parts.get(after.checked_sub(1)?)?;
        let outline: &'o Outline<'a> = part.outline;
        let item = outline.items.get(wide(at.0.checked_sub(part.items)?))?;
        Some((part, item))
    }

    /// The entry at `at`, as the whole file's outline has it.
    pub fn item(&self, at: ItemIndex) -> Item {
        let Some((part, original)) = self.part_of(at) else { return super::walk::PLACEHOLDER };
        let mut item = self.placed(part, original);
        if let Ok(index) = self.disambiguators.binary_search_by_key(&at.0, |&(item, _)| item.0) {
            if let Some(&(_, value)) = self.disambiguators.get(index) {
                item.disambiguator = value;
            }
        }
        item
    }

    /// `item`, an entry of `part`, moved to the file.
    fn placed(&self, part: &Placed<'o, 'a>, item: &Item) -> Item {
        let mut item = *item;
        let at = part.items;
        let Some(range) = item.range.checked_shifted(part.base) else {
            return super::walk::PLACEHOLDER;
        };
        item.range = range;
        // The checked column totals in try_new bound every local index plus its base.
        item.parent = item.parent.map(|parent| ItemIndex(parent.0.saturating_add(at)));
        item.end = ItemIndex(item.end.0.saturating_add(at));
        item.attrs = AttrSpan {
            start: item.attrs.start.saturating_add(part.attrs),
            end: item.attrs.end.saturating_add(part.attrs),
        };
        item
    }

    /// Every entry, in the file's order, as the whole file's outline has them.
    pub fn items(&self) -> impl Iterator<Item = Item> + '_ {
        let mut fixes = self.disambiguators.iter().peekable();
        self.parts
            .iter()
            .flat_map(|part| part.outline.items.iter().map(move |item| (part, item)))
            .enumerate()
            .map(move |(at, (part, item))| {
                let mut item = self.placed(part, item);
                if let Some(&&(fixed, disambiguator)) = fixes.peek() {
                    if fixed.at() == at {
                        item.disambiguator = disambiguator;
                        fixes.next();
                    }
                }
                item
            })
    }

    /// The attributes and doc comments of entry `at`: its part's, borrowed (an entry's are
    /// relative to its start, so none moves).
    pub fn attrs(&self, at: ItemIndex) -> &'o [Attr] {
        let Some((part, item)) = self.part_of(at) else { return &[] };
        let outline: &'o Outline<'a> = part.outline;
        outline.attrs(item)
    }

    /// The syntax errors as the whole file's outline has them: the parser's in the order found,
    /// then the lexer's, each with its message.
    pub fn errors(&self) -> impl Iterator<Item = (SyntaxError, &'o str)> + '_ {
        let rejected: Option<(SyntaxError, &'o str)> = (self.parts.is_empty() && !self.flags.is_empty()).then_some((
            SyntaxError {
                range: blaze_surface::Range::default(),
                origin: ErrorOrigin::Parser,
                message: blaze_surface::Range::default(),
            },
            "incompatible outline parts or offsets exceeding u32",
        ));
        let errors = [ErrorOrigin::Parser, ErrorOrigin::Lexer].into_iter().flat_map(move |origin| {
            self.parts.iter().flat_map(move |part| {
                let outline: &'o Outline<'a> = part.outline;
                outline.errors.iter().filter(move |error| error.origin == origin).map(
                    move |error| {
                        let moved = SyntaxError {
                            range: error.range.checked_shifted(part.base).unwrap_or_default(),
                            ..*error
                        };
                        (moved, outline.message(error))
                    },
                )
            })
        });
        rejected.into_iter().chain(errors)
    }

    /// The outline of the whole file, copied out: equal to the whole file's walk.
    pub fn to_outline<'b>(&self) -> Outline<'b> using alloc: Alloc<'b> {
        let items = self.len().min(super::INITIAL_ROWS);
        let attrs = wide(self.attrs).min(super::INITIAL_ROWS);
        let mut out = Outline {
            items: guard(Vec::with_capacity(items), alloc),
            topology: None,
            attrs: guard(Vec::with_capacity(attrs), alloc),
            file_attrs: self
                .parts
                .first()
                .map_or(AttrSpan::default(), |part| part.outline.file_attrs),
            errors: vector::<SyntaxError>(alloc),
            messages: vector::<u8>(alloc),
            keys: vector::<(ItemIndex, ContentId)>(alloc),
            names: guard(Vec::with_capacity(items), alloc),
            file_names: self.parts.first().map_or_else(
                || crate::names_digest::file_names_digest("", &[]),
                |part| part.outline.file_names,
            ),
            own_flags: self.parts.first().map_or(self.flags, |part| part.outline.own_flags),
            flags: self.flags,
            verification: self.parts.first()
                .map_or(parser::VerificationEnabled::Disabled, |part| part.outline.verification),
            extensions: self
                .parts
                .first()
                .map_or(parser::Extensions::NONE, |part| part.outline.extensions),
        };
        out.items.extend_from_iter(self.items());
        out.topology = Some(BpTree::from_items(&out.items));
        for part in self.parts.iter() {
            out.attrs.extend_from_slice(&part.outline.attrs);
            // A names digest holds no position and no parent's place: a part's are the file's.
            out.names.extend_from_slice(&part.outline.names);
            out.keys.extend_from_iter(
                part.outline.keys.iter().map(|&(at, key)| (ItemIndex(at.0.saturating_add(part.items)), key)),
            );
        }
        for (error, message) in self.errors() {
            super::walk::push_error(
                &mut out.errors, &mut out.messages, error.range, error.origin, message,
            );
        }
        out
    }
}

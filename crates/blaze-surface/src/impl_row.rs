//! [`ImplRow`]: what the impl index holds of one impl.

use core::fmt;

use blaze_id::{ContentId, ItemKey, Portable};
use blaze_own::Alloc;

use crate::column::{count, wide};
use crate::error::BuildError;
use crate::impl_index::BucketKey;
use crate::scratch::ScratchVec;
use crate::shape::SelfShape;

/// What an impl's header says besides its trait and self type.
#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Debug, Default)]
pub struct ImplFlags(u32);

// SAFETY: a `u32` of flags.
unsafe impl Portable for ImplFlags {}

/// Bits [`ImplFlags::from_bits`] does not know.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct UnknownFlags {
    pub bits: u32,
}

impl fmt::Display for UnknownFlags {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "impl flags {:#x} hold bits no impl row has (known: {:#x})", self.bits, ImplFlags::ALL)
    }
}

impl core::error::Error for UnknownFlags {}

impl ImplFlags {
    pub const NONE: ImplFlags = ImplFlags(0);
    /// `impl !Trait for T`.
    pub const NEGATIVE: ImplFlags = ImplFlags(1);
    /// `unsafe impl`.
    pub const UNSAFE: ImplFlags = ImplFlags(1 << 1);
    /// `default impl`, or an impl with a `default` item: specializable.
    pub const DEFAULT: ImplFlags = ImplFlags(1 << 2);
    /// `impl const Trait for T`.
    pub const CONST: ImplFlags = ImplFlags(1 << 3);
    /// `#[rustc_reservation_impl]`: coherence sees it, the trait solver skips it
    /// (rust-lang/rust#64631).
    pub const RESERVATION: ImplFlags = ImplFlags(1 << 4);
    /// A built-in derive's impl (`#[derive(Clone)]` on a type), which has no impl item of
    /// text: its key is the derive's.
    pub const BUILTIN_DERIVE: ImplFlags = ImplFlags(1 << 5);

    // What the WRITER READ of the header, past what the header says (lane BK, 2026-11-17: the
    // facts the front end's impl questions answer with, so the index is their one home and no
    // reader files an impl again). Each is a fact of the header's text and the names it was
    // resolved by, so equal inputs write equal rows.

    /// A trait impl whose trait is written with no generic arguments (`impl PartialEq for A`):
    /// every parameter of the trait is at its default, so where those defaults are `Self` the
    /// orphan rules let only the self type be the impl's crate's local type.
    pub const BARE: ImplFlags = ImplFlags(1 << 6);
    /// The self type's shape was not read (an alias not followed, a qualified path, a macro
    /// call): filed as [`SelfShape::BLANKET`] is, a candidate at every shape, though no
    /// parameter of the impl.
    pub const SELF_UNREAD: ImplFlags = ImplFlags(1 << 7);
    /// The self type is written as a path that names no type (not found, a prefix only, a
    /// module, a trait): filed as [`SelfShape::BLANKET`] is, but by the coherence rules a
    /// candidate only where the goal's self type can be its crate's local type (the impl is
    /// refused when its header is lowered, and that refusal is a gap of those goals alone).
    pub const SELF_NO_TYPE: ImplFlags = ImplFlags(1 << 8);
    /// A trait impl whose trait path the writer did not resolve: its row has no trait, and
    /// it is filed by its self shape under [`crate::BucketKey::UnreadTrait`], a candidate of
    /// every trait question at that shape. Its why is [`ImplFlags::why`].
    pub const TRAIT_UNREAD: ImplFlags = ImplFlags(1 << 9);
    /// A header not read far enough to tell a trait impl from an inherent one: filed under
    /// [`crate::BucketKey::Blind`], a candidate of every question. Its why is
    /// [`ImplFlags::why`].
    pub const BLIND: ImplFlags = ImplFlags(1 << 10);

    /// Where an unread row's why is: one byte, the writer's class (blaze-scope's `NotFiled`).
    const WHY_SHIFT: u32 = 16;
    const WHY_MASK: u32 = 0xff << ImplFlags::WHY_SHIFT;

    const ALL: u32 = ((1 << 11) - 1) | ImplFlags::WHY_MASK;

    /// The flags a header itself says (`!`, `unsafe`, `default`, `const`, a reservation, a
    /// derive): none of what the writer read.
    pub const HEADER: ImplFlags = ImplFlags((1 << 6) - 1);

    /// `self` with the why of an unread row ([`ImplFlags::TRAIT_UNREAD`],
    /// [`ImplFlags::BLIND`]).
    #[must_use]
    pub const fn with_why(self, why: u8) -> ImplFlags {
        ImplFlags((self.0 & !ImplFlags::WHY_MASK) | (u32::from_le_bytes([why, 0, 0, 0]) << ImplFlags::WHY_SHIFT))
    }

    /// The why of an unread row; 0 on any other.
    pub const fn why(self) -> u8 {
        ((self.0 & ImplFlags::WHY_MASK) >> ImplFlags::WHY_SHIFT).to_le_bytes()[0]
    }

    /// Only the flags of `mask`.
    #[must_use]
    pub const fn intersect(self, mask: ImplFlags) -> ImplFlags {
        ImplFlags(self.0 & mask.0)
    }

    pub const fn bits(self) -> u32 {
        self.0
    }

    pub const fn from_bits(bits: u32) -> Result<ImplFlags, UnknownFlags> {
        match bits & !ImplFlags::ALL {
            0 => Ok(ImplFlags(bits)),
            _ => Err(UnknownFlags { bits }),
        }
    }

    #[must_use]
    pub const fn union(self, other: ImplFlags) -> ImplFlags {
        ImplFlags(self.0 | other.0)
    }

    pub const fn contains(self, other: ImplFlags) -> bool {
        self.0 & other.0 == other.0
    }

    pub const fn is_empty(self) -> bool {
        self.0 == 0
    }
}

/// One impl as the index files it: which impl, of which trait (none for an inherent impl),
/// for which self shape, with its flags and the content hash of its `ImplHeader` record.
///
/// An impl inside a body (in a block, a `const _`, a function) is a row like any other: an
/// impl is its crate's wherever it is written. Whether it is is its key's
/// ([`ImplRow::in_body`]), which is not stored twice.
#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Debug)]
pub struct ImplRow {
    pub impl_: ItemKey,
    pub trait_: Option<ItemKey>,
    pub shape: SelfShape,
    pub flags: ImplFlags,
    /// The content hash of the impl's `ImplHeader` record: its generics, trait ref and self
    /// type in full, which a candidate's reader reads next.
    pub header: ContentId,
}

// In declaration order: 32 + 33 + 32 + 3 + 4 + 32 = 136. Option<ItemKey>
// has a byte tag and a byte-aligned payload. Three bytes align the u32 flags.
const _: () = assert!(core::mem::size_of::<ImplRow>() <= 136);

// SAFETY: keys, a shape, flags and a content hash, each `Portable`.
unsafe impl Portable for ImplRow {}

impl ImplRow {
    /// Build a transient index over the caller's cold rows. All IDs are local to this table.
    pub fn compact_table<'a>(rows: &'a [Self], alloc: Alloc<'a>) -> Result<CompactImplTable<'a>, BuildError> {
        CompactImplTable::from_rows(rows, alloc)
    }

    /// Reserved for inherent impls, distinct from unresolved headers.
    pub const INHERENT_TRAIT_ID: u32 = u32::MAX;

    /// Whether the impl is written inside a body ([`ItemKey::is_inner`]).
    pub fn in_body(&self) -> bool {
        self.impl_.is_inner()
    }

    /// Whether it is an impl for any type (`impl<T> Trait for T`), or one whose self type was
    /// not read to a shape ([`ImplFlags::SELF_UNREAD`], [`ImplFlags::SELF_NO_TYPE`]).
    pub fn is_blanket(&self) -> bool {
        self.shape.is_blanket()
    }

    /// Whether its self type is one of its own parameters: [`SelfShape::BLANKET`] read as
    /// such, not for a self type that was not read to a shape.
    pub fn is_param_self(&self) -> bool {
        // Blind headers need no separate SELF_UNREAD bit. Their blanket
        // bucket says nothing about whether the self type was a parameter.
        self.shape.is_blanket()
            && !self.flags.contains(ImplFlags::BLIND)
            && !self.flags.contains(ImplFlags::SELF_UNREAD)
            && !self.flags.contains(ImplFlags::SELF_NO_TYPE)
    }
}

const UNREAD_TRAIT_ID: u32 = u32::MAX - 1;
const BLIND_TRAIT_ID: u32 = u32::MAX - 2;

/// A table-local candidate. Only the six header flags are hot. Filing details
/// (including the unread reason), item keys and content IDs stay in the input.
#[repr(C)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CompactImplRow {
    /// Rank of the impl's item key. Equal keys receive the same ID.
    pub impl_id: u32,
    pub trait_id: u32,
    /// Zero for blanket impls, otherwise the one-based rank of a rigid shape.
    pub self_head_key: u32,
    pub header_off_and_flags: u32,
}

const _: () = assert!(core::mem::size_of::<CompactImplRow>() == 16);
const _: () = assert!(crate::MAX_ROWS <= wide(CompactImplRow::MAX_HEADER_OFF) + 1);

impl CompactImplRow {
    pub const FLAG_BITS: u32 = 6;
    pub const MAX_HEADER_OFF: u32 = u32::MAX >> Self::FLAG_BITS;

    /// Refuse an unrepresentable offset or flags outside the header mask.
    pub const fn new(impl_id: u32, trait_id: u32, self_head_key: u32, header_off: u32, flags: ImplFlags) -> Option<Self> {
        if header_off > Self::MAX_HEADER_OFF || !ImplFlags::HEADER.contains(flags) {
            return None;
        }
        Some(Self { impl_id, trait_id, self_head_key, header_off_and_flags: (header_off << Self::FLAG_BITS) | flags.bits() })
    }

    pub const fn header_off(self) -> u32 {
        self.header_off_and_flags >> Self::FLAG_BITS
    }

    pub const fn header_flags(self) -> ImplFlags {
        ImplFlags(self.header_off_and_flags & ImplFlags::HEADER.bits())
    }
}

const _: () = assert!(ImplFlags::HEADER.bits() == (1 << CompactImplRow::FLAG_BITS) - 1);

/// The ordering here must agree with the three reserved trait IDs.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum TraitGroup {
    Known(ItemKey),
    Blind,
    Unread,
    Inherent,
}

fn bucket_order(key: BucketKey) -> (TraitGroup, bool, SelfShape) {
    let shape = key.shape();
    let group = match key {
        BucketKey::Trait { trait_, .. } => return (TraitGroup::Known(trait_), true, shape),
        BucketKey::Blanket { trait_ } => TraitGroup::Known(trait_),
        BucketKey::Inherent { .. } => TraitGroup::Inherent,
        BucketKey::UnreadTrait { .. } => TraitGroup::Unread,
        BucketKey::Blind => TraitGroup::Blind,
    };
    (group, !shape.is_blanket(), shape)
}

/// A single allocation sorted by trait, head and original ordinal. The borrowed
/// input doubles as the cold header table and as the dictionary for full keys.
pub struct CompactImplTable<'a> {
    rows: ScratchVec<'a, CompactImplRow>,
    headers: &'a [ImplRow],
}

const _: () = assert!(core::mem::size_of::<CompactImplTable<'static>>() == 7 * core::mem::size_of::<usize>());

impl<'a> CompactImplTable<'a> {
    /// Refuse input exceeding the 26-bit header address space before allocating.
    pub fn from_rows(headers: &'a [ImplRow], alloc: Alloc<'a>) -> Result<Self, BuildError> {
        let table = "compact impl headers";
        if headers.len() > wide(CompactImplRow::MAX_HEADER_OFF) + 1 {
            return Err(BuildError::TooLarge { table });
        }
        let mut rows = ScratchVec::with_capacity_in(headers.len(), alloc);
        with alloc = alloc {
            for (i, header) in headers.iter().enumerate() {
                let flags = header.flags.intersect(ImplFlags::HEADER);
                let offset = count(i, table)?;
                let row = CompactImplRow::new(0, 0, 0, offset, flags).ok_or(BuildError::TooLarge { table })?;
                rows.push(row);
            }
        }

        // Assign collision-free IDs in place. Never sort or copy the large cold rows.
        let item = |r: &CompactImplRow| headers[wide(r.header_off())].impl_;
        rows.sort_unstable_by_key(item);
        let mut impl_id = 0u32;
        for i in 0..rows.len() {
            if i != 0 && item(&rows[i - 1]) != item(&rows[i]) {
                impl_id += 1;
            }
            rows[i].impl_id = impl_id;
        }
        let order = |r: &CompactImplRow| bucket_order(BucketKey::of(&headers[wide(r.header_off())]));
        rows.sort_unstable_by_key(|r| order(r).2);
        let mut head = 0;
        for i in 0..rows.len() {
            let shape = order(&rows[i]).2;
            if shape.is_blanket() {
                continue;
            }
            if i == 0 || order(&rows[i - 1]).2 != shape {
                head += 1;
            }
            rows[i].self_head_key = head;
        }
        rows.sort_unstable_by_key(|r| (order(r).0, r.self_head_key, r.header_off()));
        let mut id = 0u32;
        for i in 0..rows.len() {
            let group = order(&rows[i]).0;
            if i != 0 && order(&rows[i - 1]).0 != group {
                id += 1;
            }
            rows[i].trait_id = match group {
                TraitGroup::Known(_) => id,
                TraitGroup::Blind => BLIND_TRAIT_ID,
                TraitGroup::Unread => UNREAD_TRAIT_ID,
                TraitGroup::Inherent => ImplRow::INHERENT_TRAIT_ID,
            };
        }
        Ok(Self { rows, headers })
    }

    pub fn rows(&self) -> &[CompactImplRow] {
        self.rows.as_slice()
    }

    /// Original row at the given header offset, including all filing flags.
    pub fn header(&self, offset: u32) -> Option<&'a ImplRow> {
        self.headers.get(wide(offset))
    }

    /// Exact range only. Query head zero separately for blanket candidates.
    pub fn by_trait_and_head(&self, trait_id: u32, self_head_key: u32) -> &[CompactImplRow] {
        let key = (trait_id, self_head_key);
        let start = self.rows.partition_point(|r| (r.trait_id, r.self_head_key) < key);
        let rest = &self.rows[start..];
        let count = rest.partition_point(|r| (r.trait_id, r.self_head_key) == key);
        &rest[..count]
    }

    /// Translate a portable bucket once. Repeated probes can use the returned IDs.
    pub fn by_bucket(&self, key: BucketKey) -> &[CompactImplRow] {
        let hit = self.rows.binary_search_by_key(&bucket_order(key), |r| {
            bucket_order(BucketKey::of(&self.headers[wide(r.header_off())]))
        });
        let Ok(at) = hit else { return &[] };
        let row = self.rows[at];
        self.by_trait_and_head(row.trait_id, row.self_head_key)
    }
}

#[cfg(test)]
mod tests {
    use super::{BucketKey, CompactImplRow, ContentId, ImplFlags, ImplRow, ItemKey, SelfShape, wide};

    #[test]
    fn compact_layout_and_checked_packing() {
        assert_eq!(core::mem::size_of::<CompactImplRow>(), 16);
        let max = CompactImplRow::MAX_HEADER_OFF;
        let Some(row) = CompactImplRow::new(1, ImplRow::INHERENT_TRAIT_ID, 0, max, ImplFlags::HEADER) else {
            panic!("maximum header offset must fit");
        };
        assert_eq!(row.header_off(), max);
        assert_eq!(row.header_flags(), ImplFlags::HEADER);
        assert!(CompactImplRow::new(0, 0, 0, max + 1, ImplFlags::NONE).is_none());
        assert!(CompactImplRow::new(0, 0, 0, 0, ImplFlags::BARE).is_none());
    }

    #[test]
    fn compact_ranges_preserve_cold_rows_and_source_order() {
        let alloc = blaze_own::testing::heap().alloc();
        let key = |n| ItemKey(ContentId([n; 32]));
        let Ok(rigid) = SelfShape::new(crate::Shape::Bool) else { panic!("invalid bool shape") };
        let Ok(other) = SelfShape::new(crate::Shape::Char) else { panic!("invalid char shape") };
        let row = |n, trait_, shape, flags| ImplRow { impl_: key(n), trait_, shape, flags, header: ContentId([255 - n; 32]) };
        let rows = [
            row(9, Some(key(2)), rigid, ImplFlags::NEGATIVE.union(ImplFlags::BARE)),
            row(3, None, rigid, ImplFlags::NONE),
            row(6, Some(key(1)), other, ImplFlags::UNSAFE),
            row(1, Some(key(2)), SelfShape::BLANKET, ImplFlags::DEFAULT),
            row(4, None, rigid, ImplFlags::TRAIT_UNREAD.with_why(255)),
            row(2, Some(key(2)), rigid, ImplFlags::CONST),
            row(5, None, SelfShape::BLANKET, ImplFlags::BLIND.with_why(17)),
            row(2, Some(key(2)), rigid, ImplFlags::CONST),
        ];
        let Ok(table) = ImplRow::compact_table(&rows, alloc) else { panic!("failed to compact fixture rows") };
        assert_eq!(table.rows().len(), rows.len());
        for cold in &rows {
            let bucket = BucketKey::of(cold);
            let range = table.by_bucket(bucket);
            let first = range[0];
            assert_eq!(table.by_trait_and_head(first.trait_id, first.self_head_key), range);
            let mut expected = rows.iter().enumerate().filter(|(_, r)| BucketKey::of(r) == bucket);
            for hot in range {
                let Some((i, original)) = expected.next() else { panic!("unexpected extra row in bucket") };
                assert_eq!(wide(hot.header_off()), i);
                assert_eq!(table.header(hot.header_off()), Some(original));
                assert_eq!(hot.header_flags(), original.flags.intersect(ImplFlags::HEADER));
                assert_eq!(hot.self_head_key == 0, original.is_blanket());
                assert_eq!(hot.trait_id == ImplRow::INHERENT_TRAIT_ID, matches!(bucket, BucketKey::Inherent { .. }));
            }
            assert!(expected.next().is_none());
        }
        let repeated = table.by_bucket(BucketKey::of(&rows[0]));
        assert_eq!(repeated[1].impl_id, repeated[2].impl_id);
        assert!(table.by_bucket(BucketKey::Trait { trait_: key(2), shape: SelfShape::BLANKET }).is_empty());
        assert!(table.by_bucket(BucketKey::Inherent { shape: other }).is_empty());
        assert!(table.by_trait_and_head(u32::MAX, u32::MAX).is_empty());
        assert!(table.header(u32::MAX).is_none());
        let Ok(empty) = ImplRow::compact_table(&[], alloc) else { panic!("failed to compact empty table") };
        assert!(empty.rows().is_empty());
    }
}

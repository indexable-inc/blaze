//! Every RESERVED record tag, once: the tags at the top of the u16 range that no kind of
//! [`super::TAGS`] takes, which the store (blaze-cas) and the command (blaze-cli) file their
//! own records under. One home (rule 30): a tag is named here or nowhere, as a variant of
//! [`ReservedTag`]; nothing writes `Tag(u16::MAX - n)`.
//!
//! What holds by construction (rule 73):
//!
//! - two variants cannot share a value: an enum's discriminants never repeat (the compiler
//!   refuses it, E0081); [`ReservedTag::ALL`] lists the variants in descending
//!   order, checked at compile time;
//! - every reserved tag is at or above [`RESERVED_FROM`], and every kind's tag below it (a
//!   `const` assertion over [`super::TAGS`]): the two ranges never meet;
//! - what the store's reach walk does with a record is the registry's answer ([`reach_of`]),
//!   never a bare comparison: only [`ReservedTag::Index`] is followed where an index belongs,
//!   and a record found there of any other tag is the store's `NotAnIndex` refusal.
//!
//! Changing a value changes what a segment's entries mean (an entry carries its tag, bits
//! 40..56 of its place, beside its key, not in it): it bumps blaze-cas `SEGMENT_FORMAT`, so an
//! old home's store is another form's folder, reported and rebuilt, never read (rule 26).
//! Format 3 is the one that gave [`ReservedTag::Expansion`] its own value (it had shared
//! [`ReservedTag::Index`]'s, `u16::MAX - 6`).

#![blaze::sans_io]

use super::{TAGS, Tag};

/// The lowest tag a reserved tag may take: the top 256 of the u16 range are the reserved
/// block, the rest the kinds' ([`super::TAGS`], 1 to its length).
pub const RESERVED_FROM: u16 = u16::MAX - 255;

/// What the store's reach walk (blaze-cas core.rs `root_places`, `follow`, `reused`) does with
/// a record's payload. The walk asks [`reach_of`]; it compares no tag of its own.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum TagReach {
    /// The payload is the caller's: the store reads none of it, the record is kept by its key
    /// alone. Every kind's tag, and every reserved tag the store does not interpret.
    Opaque,
    /// A root's record, named by the manifest: sorted 32-byte keys reach keeps live.
    RootKeys,
    /// An index: sorted 32-byte keys reach keeps live when an indexed root names it. The ONE
    /// record the walk follows where an index belongs; any other is refused there.
    IndexKeys,
    /// An indexed root's record: sorted keys of indexes, each followed one level.
    Indexes,
    /// A pointer: one 32-byte target key, the newest commit's value of its name wins (the one
    /// replaceable record); reach never follows the target.
    Target,
}

// The discriminants and the wire encoder share these values.
const ROOT: u16 = u16::MAX;
const IMAGE: u16 = u16::MAX - 1;
const DRIVE: u16 = u16::MAX - 2;
const CODE: u16 = u16::MAX - 3;
const POINTER: u16 = u16::MAX - 4;
const START_LIST: u16 = u16::MAX - 5;
const INDEX: u16 = u16::MAX - 6;
const INDEXED_ROOT: u16 = u16::MAX - 7;
const FLOOR: u16 = u16::MAX - 8;
const EXPANSION: u16 = u16::MAX - 9;

/// A reserved record tag. Its discriminant is its wire value.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[repr(u16)]
pub enum ReservedTag {
    /// The store's root records: a root's sorted keys, under `Namespace::LOCAL` (blaze-cas
    /// `Plain::root_for`).
    Root = ROOT,
    /// A program's startup image: the code records a run placed before `main` (blaze-cas
    /// image.rs `StartupImage`).
    Image = IMAGE,
    /// Every drive record (blaze-cli store/plain_place.rs): the record's own head says which
    /// drive kind it is.
    Drive = DRIVE,
    /// A code entry of the code store (blaze-cli code_store.rs), and a code key's pointer's
    /// target.
    Code = CODE,
    /// A pointer: a name's record whose payload is another record's key, replaced by a newer
    /// commit (blaze-cas `Lent::point`).
    Pointer = POINTER,
    /// A start list's bytes (blaze-cli start_list.rs), under their content key, a pointer of
    /// the list's name naming them.
    StartList = START_LIST,
    /// An index: sorted 32-byte keys, keyed by its bytes or filed beside its owner
    /// (blaze-cas `Plain::index`, `Plain::index_beside`).
    Index = INDEX,
    /// An indexed root's record: sorted keys, each an index (blaze-cas `Plain::root_through`).
    IndexedRoot = INDEXED_ROOT,
    /// A published set's floor record (blaze-cli store/published.rs).
    Floor = FLOOR,
    /// A macro expansion's record: a call's text and origin column, keyed by its bytes
    /// (blaze-scope expansion_records.rs), put beside its crate's `CrateScope` record.
    Expansion = EXPANSION,
}

impl ReservedTag {
    /// Every reserved tag, in the order declared (descending values).
    pub const ALL: [ReservedTag; 10] = [
        Self::Root,
        Self::Image,
        Self::Drive,
        Self::Code,
        Self::Pointer,
        Self::StartList,
        Self::Index,
        Self::IndexedRoot,
        Self::Floor,
        Self::Expansion,
    ];

    /// What the reach walk does with a record of this tag.
    pub const fn reach(self) -> TagReach {
        match self {
            Self::Root => TagReach::RootKeys,
            Self::Image => TagReach::Opaque,
            Self::Drive => TagReach::Opaque,
            Self::Code => TagReach::Opaque,
            Self::Pointer => TagReach::Target,
            Self::StartList => TagReach::Opaque,
            Self::Index => TagReach::IndexKeys,
            Self::IndexedRoot => TagReach::Indexes,
            Self::Floor => TagReach::Opaque,
            Self::Expansion => TagReach::Opaque,
        }
    }

    /// Its name, for an error or a report.
    pub const fn name(self) -> &'static str {
        match self {
            Self::Root => "Root",
            Self::Image => "Image",
            Self::Drive => "Drive",
            Self::Code => "Code",
            Self::Pointer => "Pointer",
            Self::StartList => "StartList",
            Self::Index => "Index",
            Self::IndexedRoot => "IndexedRoot",
            Self::Floor => "Floor",
            Self::Expansion => "Expansion",
        }
    }

    /// The tag a record of this reservation is filed under.
    pub const fn tag(self) -> Tag {
        Tag(match self {
            Self::Root => ROOT,
            Self::Image => IMAGE,
            Self::Drive => DRIVE,
            Self::Code => CODE,
            Self::Pointer => POINTER,
            Self::StartList => START_LIST,
            Self::Index => INDEX,
            Self::IndexedRoot => INDEXED_ROOT,
            Self::Floor => FLOOR,
            Self::Expansion => EXPANSION,
        })
    }

    /// Whether `tag` is this reservation's.
    pub const fn is(self, tag: Tag) -> bool {
        tag.0 == self.tag().0
    }

    /// The reservation `tag` is, if any: `None` for a kind's tag and an unreserved value.
    pub const fn of(tag: Tag) -> Option<ReservedTag> {
        if tag.0 < RESERVED_FROM {
            return None;
        }
        let mut all: &[Self] = &Self::ALL;
        while let [candidate, rest @ ..] = all {
            if candidate.is(tag) {
                return Some(*candidate);
            }
            all = rest;
        }
        None
    }

    /// Whether the store reads this record's payload as keys to keep (a root's record, an
    /// index, an indexed root's indexes). A pointer's target is not followed.
    pub const fn follows_keys(self) -> bool {
        matches!(self.reach(), TagReach::RootKeys | TagReach::IndexKeys | TagReach::Indexes)
    }
}

/// What the reach walk does with a record of `tag`: [`TagReach::Opaque`] for every tag that is no
/// reservation (each kind's).
pub const fn reach_of(tag: Tag) -> TagReach {
    match ReservedTag::of(tag) {
        Some(it) => it.reach(),
        None => TagReach::Opaque,
    }
}

/// All kinds fall below the reserved block. Reservations descend strictly within it,
/// and only Index can be followed where an index belongs.
const _: () = {
    let mut kinds: &[(Tag, &str)] = &TAGS;
    while let [(tag, _), rest @ ..] = kinds {
        assert!(tag.0 < RESERVED_FROM, "a kind's tag reaches the reserved block");
        kinds = rest;
    }

    let mut all: &[ReservedTag] = &ReservedTag::ALL;
    let mut indexes = 0;
    while let [current, rest @ ..] = all {
        assert!(current.tag().0 >= RESERVED_FROM, "a reserved tag below RESERVED_FROM");
        if let [next, ..] = rest {
            assert!(current.tag().0 > next.tag().0, "reserved tags must be strictly descending");
        }
        if matches!(current.reach(), TagReach::IndexKeys) {
            indexes += 1;
            assert!(current.is(ReservedTag::Index.tag()), "a reservation other than Index is followed as an index");
        }
        all = rest;
    }
    assert!(indexes == 1, "exactly one reservation is followed as an index");
};

#[cfg(test)]
#[path = "reserved_tests.rs"]
mod tests;

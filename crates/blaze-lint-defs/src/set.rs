//! Sets of lints as bitsets over [`LintId`]: a group's members, the lints some level is set
//! for in a crate, the command line's lints at one level.

use blaze_ids::bits::BitArray;

use super::{LintId, index::LINT_COUNT};

// Reserve the 24th word for new registrations. Only registered bits decode to LintId.
const WORDS: usize = 24;
const _: () = assert!(LINT_COUNT <= WORDS * 64);

impl LintId {
    /// Decode an external bit index without admitting the last word's padding.
    pub fn from_bit(bit: usize) -> Option<Self> {
        if bit < LINT_COUNT { Some(Self(super::low_u16(bit))) } else { None }
    }
}

/// A set with room for 1,536 lints. A membership test, insertion or removal takes
/// one load and one bit operation. The wrapper gives [`BitArray`] a `Debug`
/// implementation that names its lints.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct LintSet(BitArray<WORDS>);

const _: () = assert!(size_of::<LintSet>() == 8 * WORDS);

impl LintSet {
    pub const EMPTY: LintSet = LintSet(BitArray::<WORDS>::EMPTY);

    /// The set of `ids`, made at compile time for a pass's lints.
    pub const fn of(ids: &[LintId]) -> LintSet {
        let mut set = BitArray::<WORDS>::EMPTY;
        let mut rest = ids;
        while let [id, tail @ ..] = rest {
            set = set.with_bit(id.index());
            rest = tail;
        }
        LintSet(set)
    }

    /// Whether some lint is in both: one AND per word.
    #[inline]
    pub fn intersects(&self, other: &LintSet) -> bool {
        !self.0.is_disjoint(&other.0)
    }

    /// Adds `other`'s lints; whether that added any.
    #[inline]
    pub fn union_with(&mut self, other: &LintSet) -> bool {
        self.0.union_with(&other.0)
    }

    #[inline]
    pub fn contains(&self, id: LintId) -> bool {
        self.0.contains(id.index())
    }

    /// Adds `id`; whether it was not a member.
    #[inline]
    pub fn insert(&mut self, id: LintId) -> bool {
        self.0.insert(id.index())
    }

    /// Takes `id` out; whether it was a member.
    #[inline]
    pub fn remove(&mut self, id: LintId) -> bool {
        self.0.remove(id.index())
    }

    pub fn is_empty(&self) -> bool {
        self.0.is_empty()
    }

    /// The lints of the set, in the order of their ids.
    pub fn iter(&self) -> impl DoubleEndedIterator<Item = LintId> + '_ {
        self.0.iter().filter_map(LintId::from_bit)
    }
}

impl Default for LintSet {
    fn default() -> Self {
        LintSet::EMPTY
    }
}

impl core::fmt::Debug for LintSet {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_set().entries(self.iter().map(|it| it.lint().name)).finish()
    }
}

impl FromIterator<LintId> for LintSet {
    fn from_iter<I: IntoIterator<Item = LintId>>(ids: I) -> Self {
        let mut set = LintSet::EMPTY;
        for id in ids {
            let _was_new = set.insert(id);
        }
        set
    }
}

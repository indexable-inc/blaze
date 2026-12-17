//! The `Fetch` task (docs/plan/design/fetch.md; drive.md, "Tasks and Need"): one lock entry's
//! sources in the store. One task a unit of blaze-fetch's plan: a crates.io crate, or a git
//! commit once however many of the lock's packages it holds.
//!
//! - **Name and source.** Both are the unit's record key, from the entry's text alone (a
//!   crate's name, version and SHA-256, or a git commit's id) and the record's form. They are
//!   known before any work, so a repeat stands on its record and asks nothing (rules 65, 77). A
//!   lock edit that adds one dependency adds one name.
//! - **Run.** The task wants its unit of the command's one fetch machine
//!   ([`blaze_fetch::Machine::wanting`], which the caller makes once over the lock's plan, so
//!   every `Fetch` task of the command shares one byte budget and one in-flight limit). It then
//!   joins on the unit's outcome. The caller drives that machine with
//!   [`blaze_fetch::drive::step`] over its [`blaze_fetch::FetchIo`], and the checks go on beside
//!   it. Nothing here does IO.
//! - **What a reader sees.** [`Made::Held::out`] is the unit's key itself. A record that was
//!   present and one fetched now read the same, so `UnitGraph`'s read of it changes only when
//!   the entry does.
//! - **A failure** is one finding naming the unit and why (rule 19), and the build goes on.
//!   [`Made::Failed::lasting`] says whether the fault follows from the pinned archive.
//!   The caller keeps no record of other failures, so the next command asks again.
//! - **Without the network** (blaze-cli built without `fetch`), a unit whose record the store
//!   lacks is answered by [`cannot_fetch`]'s finding.

use blaze_fetch::fetch::{Outcome, Why};
use blaze_fetch::plan::Unit;
use blaze_fetch::Failed;
use blaze_id::ContentId;
use blaze_own::{Alloc, String, Vec};
use blaze_text::Writes as _;

use crate::key::{Kind, Name};

/// The `Fetch` name of `unit`: its subject is the unit's record key.
pub fn name(unit: &Unit<'_, '_>) -> Name {
    Name::new(Kind::Fetch, source(unit))
}

/// The task's source, known before the work: the unit's record key (rule 65). A record valid by
/// it is the unit's sources as the entry pins them.
pub fn source(unit: &Unit<'_, '_>) -> ContentId {
    unit.key()
}

/// The plan's units by key, made once a command ([`index`]), so each `Fetch` task finds its
/// unit in `log n`.
pub type Index<'a> = Vec<(ContentId, u32), Alloc<'a>>;

/// `units`' keys, sorted, each with its unit.
///
/// A refused plan exposes no keys, so the driver refuses every lookup.
/// Use [`try_index`] to distinguish a refusal from an empty plan.
pub fn index<'a>(units: &[Unit<'_, '_>], alloc: Alloc<'a>) -> Index<'a> {
    match try_index(units, alloc) {
        Ok(index) => index,
        Err(IndexError::TooManyUnits(_) | IndexError::Alloc(_)) => Vec::new_in(alloc),
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum IndexError {
    TooManyUnits(usize),
    Alloc(blaze_own::AllocFailure),
}

/// Check every position fits a fetch machine unit ID before allocating.
pub fn try_index<'a>(units: &[Unit<'_, '_>], alloc: Alloc<'a>) -> Result<Index<'a>, IndexError> {
    if u32::try_from(units.len().saturating_sub(1)).is_err() {
        return Err(IndexError::TooManyUnits(units.len()));
    }
    let mut index = Vec::try_with_capacity_in(units.len(), alloc).map_err(IndexError::Alloc)?;
    for (at, unit) in (0..=u32::MAX).zip(units.iter()) {
        index.try_push((unit.key(), at)).map_err(|refused| IndexError::Alloc(refused.why))?;
    }
    index.sort_unstable();
    Ok(index)
}

/// The first plan unit whose key is the `Fetch` name's subject. `None` for another
/// kind, or a name no unit of this lock has.
pub fn unit_of(index: &[(ContentId, u32)], name: Name) -> Option<u32> {
    if name.kind != Kind::Fetch {
        return None;
    }
    let at = index.partition_point(|(key, _)| *key < name.subject);
    let &(key, unit) = index.get(at)?;
    if key == name.subject { Some(unit) } else { None }
}

/// What a `Fetch` task made of its unit's outcome.
#[derive(Debug)]
pub enum Made<'a> {
    /// The store holds the unit's record. `out` is the digest a reader records: the key.
    /// `down` is the bytes downloaded for it now (0 when it was present).
    Held { out: ContentId, down: u64 },
    /// No record: one finding, `message`, naming the unit and why.
    Failed { message: String<Alloc<'a>>, lasting: bool },
}

/// The task's answer for `unit` once the machine gave it `outcome`; `None` while it is
/// [`Outcome::Pending`].
pub fn made<'a>(unit: &Unit<'_, '_>, outcome: &Outcome, alloc: Alloc<'a>) -> Option<Made<'a>> {
    match outcome {
        Outcome::Pending => None,
        Outcome::Present => Some(Made::Held { out: source(unit), down: 0 }),
        Outcome::Fetched { down, .. } => Some(Made::Held { out: source(unit), down: *down }),
        Outcome::Failed(why) => {
            let mut message = String::new_in(alloc);
            message.str("its sources were not fetched: ").show(&Failed { unit, why });
            Some(Made::Failed { message, lasting: lasting(unit, why) })
        }
    }
}

/// Only crate unpacking runs on bytes verified against the lock's digest under the tool's
/// fixed limits. A git commit pins neither the advertisement nor the pack sent for it.
/// A mismatched or oversized response can change on the next request to the same URL.
fn lasting(unit: &Unit<'_, '_>, why: &Why) -> bool {
    match why {
        Why::Unpack(error) => matches!(unit, Unit::Crate { .. }) && !error.is_alloc(),
        Why::Mismatch { .. } | Why::Git(_) | Why::TooBig { .. } | Why::Status { .. } | Why::Net { .. } | Why::Store(_) => false,
    }
}

/// The finding of a build that cannot fetch (blaze-cli without its `fetch` feature) for `unit`,
/// whose record the store lacks. Not lasting: a build with the feature fetches it.
pub fn cannot_fetch<'a>(unit: &Unit<'_, '_>, alloc: Alloc<'a>) -> Result<Made<'a>, blaze_own::AllocFailure> {
    let suffix = ": its sources are not in the store, and this build cannot fetch (built without `fetch`)";
    let mut count = blaze_text::Count::new();
    count.show(unit).str(suffix);
    let mut message = String::try_with_capacity_in(count.bytes, alloc)?;
    message.show(unit);
    message.try_push_str(suffix)?;
    Ok(Made::Failed { message, lasting: false })
}

#[cfg(test)]
mod tests {
    use blaze_fetch::fetch::{NetFailure, Outcome, Why};
    use blaze_fetch::plan::Unit;
    use blaze_fetch::UnpackError;
    use blaze_git_fetch::{Oid, PktWhy};
    use blaze_manifest::lock::LockId;
    use blaze_own::{AllocFailure, String};
    use blaze_text::Writes as _;

    use super::{Made, index, made, name, unit_of};
    use crate::key::{Kind, Name};

    /// Each unit's `Fetch` name finds that unit and no other; a name of another kind or of no
    /// unit finds none. A unit present and the same unit fetched read the same; a failure is a
    /// finding naming the unit, lasting only when the bytes are at fault.
    #[test]
    fn a_fetch_name_is_its_units_and_its_reader_sees_the_key_however_it_came() {
        let alloc = blaze_own::testing::heap().alloc();
        let version = |text: &str| {
            let mut out = String::new_in(alloc);
            out.str(text);
            out
        };
        let units = [
            Unit::Crate { package: LockId(0), name: "serde", version: version("1.0.0"), sha256: [1; 32] },
            Unit::Crate { package: LockId(1), name: "serde", version: version("1.0.1"), sha256: [1; 32] },
            Unit::Git { repo: "https://example.test/a.git", commit: Oid([2; 20]), packages: 3 },
        ];
        let index = index(&units, alloc);
        assert!(matches!(super::cannot_fetch(&units[0], alloc), Ok(Made::Failed { lasting: false, .. })));
        assert_eq!(unit_of(&[], name(&units[0])), None);
        for (at, unit) in units.iter().enumerate() {
            assert_eq!(unit_of(&index, name(unit)), Some(u32::try_from(at).expect("unit index")), "unit {at}");
        }
        assert_eq!(unit_of(&index, Name::new(Kind::Units, units[0].key())), None);
        assert_eq!(unit_of(&index, Name::new(Kind::Fetch, Name::units().subject)), None);
        let key = units[0].key();
        assert_eq!(unit_of(&[(key, 1), (key, 3)], name(&units[0])), Some(1));

        let out = |made: Option<Made<'_>>| match made {
            Some(Made::Held { out, .. }) => out,
            Some(Made::Failed { message, .. }) => panic!("expected held, got {}", message.as_str()),
            None => panic!("expected held, still pending"),
        };
        let fetched = Outcome::Fetched { down: 10, files: 2, bytes: 30, cache: None };
        assert_eq!(out(made(&units[0], &Outcome::Present, alloc)), out(made(&units[0], &fetched, alloc)));
        assert_ne!(out(made(&units[0], &Outcome::Present, alloc)), out(made(&units[1], &Outcome::Present, alloc)));
        assert!(made(&units[0], &Outcome::Pending, alloc).is_none());

        let failed = |why: Why| match made(&units[1], &Outcome::Failed(why), alloc) {
            Some(Made::Failed { message, lasting }) => {
                assert!(message.as_str().contains("crate serde 1.0.1"), "{}", message.as_str());
                lasting
            }
            Some(Made::Held { out, .. }) => panic!("expected failure, held {out:?}"),
            None => panic!("expected failure, still pending"),
        };
        assert!(!failed(Why::Mismatch { want: [1; 32], got: [3; 32] }));
        assert!(!failed(Why::TooBig { most: 16, got: 17 }));
        assert!(!failed(Why::Unpack(UnpackError::Alloc(AllocFailure::Refused {
            what: "archive",
            layout: core::alloc::Layout::new::<u8>(),
        }))));
        assert!(failed(Why::Unpack(UnpackError::AfterGzip { extra: 1 })));
        assert!(!failed(Why::Net { failure: NetFailure::Reset }));
        assert!(!failed(Why::Status { status: 503 }));

        for why in [Why::Git(PktWhy::Truncated), Why::Unpack(UnpackError::NoCommit)] {
            assert!(matches!(made(&units[2], &Outcome::Failed(why), alloc), Some(Made::Failed { lasting: false, .. })));
        }
    }
}

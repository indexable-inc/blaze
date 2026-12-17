//! Whether a locked version is affected by an advisory, and the version that fixes it.
//!
//! An advisory lists `patched` and `unaffected` ranges; a version is affected when it is in
//! none of them. A range is a semver requirement (`>= 1.2.3`, `^0.4.1`, `>= 1.0, < 1.5`), and
//! a version is in it when it satisfies every comparator by SemVer precedence, ignoring
//! build metadata. A pre-release such as `1.3.0-rc.1` has a `>= 1.2.3` fix, but a strict
//! upper bound `< 1.3.0` excludes all pre-releases of that endpoint. The comparators'
//! meaning is cargo's: `^` keeps the left-most non-zero part, `~` the minor (or the major when
//! only it is given), `=` and a wildcard every part given, a bare version is `^`.

#![blaze::sans_io]
#![deny(blaze::sans_io_core)]

use alloc::alloc::Global;

use blaze_semver::{Comparator, Op, Prerelease, Version, VersionReq};

fn at(major: u64, minor: u64, patch: u64) -> Version<Global> {
    Version::new(major, minor, patch)
}

/// One end of the versions a comparator admits: a version, and whether it is itself in.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct End {
    pub at: Version<Global>,
    pub inclusive: bool,
}

fn inclusive(at: Version<Global>) -> Option<End> {
    Some(End { at, inclusive: true })
}

fn exclusive(at: Version<Global>) -> Option<End> {
    Some(End { at, inclusive: false })
}

/// The interval of versions `c` admits: its low and its high end, none where unbounded.
pub fn bounds(c: &Comparator<Global>) -> (Option<End>, Option<End>) {
    // The least version of a release line is major.minor.patch-0. If semver
    // cannot represent that floor, admit no version as patched or unaffected.
    let Ok(zero) = Prerelease::new_in("0", Global) else {
        return (exclusive(at(u64::MAX, u64::MAX, u64::MAX)), None);
    };
    let floor = |major, minor, patch| Version { pre: zero.clone(), ..at(major, minor, patch) };
    let (major, minor, patch) = (c.major, c.minor, c.patch);
    let given = Version { pre: c.pre.clone(), ..at(major, minor.unwrap_or(0), patch.unwrap_or(0)) };
    let whole = minor.is_some() && patch.is_some();
    // Carry past a saturated component. No successor means the upper end is unbounded.
    let next_major = || major.checked_add(1).map(|m| floor(m, 0, 0));
    let next_minor = || minor.and_then(|m| m.checked_add(1)).map(|m| floor(major, m, 0)).or_else(next_major);
    let past_given = || match (minor, patch) {
        (Some(m), Some(p)) => p.checked_add(1).map(|p| floor(major, m, p)).or_else(next_minor),
        (None, _) | (Some(_), None) => next_minor(),
    };
    let low_of_given = || if c.pre.is_empty() { floor(given.major, given.minor, given.patch) } else { given.clone() };
    match c.op {
        Op::Exact if whole => (inclusive(given.clone()), inclusive(given)),
        Op::Exact | Op::Wildcard => (inclusive(low_of_given()), past_given().and_then(exclusive)),
        Op::Greater if whole => (exclusive(given), None),
        Op::Greater => match past_given() {
            Some(next) => (inclusive(next), None),
            None => (exclusive(at(u64::MAX, u64::MAX, u64::MAX)), None),
        },
        Op::GreaterEq => (inclusive(given), None),
        Op::Less if c.pre.is_empty() => (None, exclusive(floor(major, minor.unwrap_or(0), patch.unwrap_or(0)))),
        Op::Less => (None, exclusive(given)),
        Op::LessEq if whole => (None, inclusive(given)),
        Op::LessEq => (None, past_given().and_then(exclusive)),
        Op::Tilde => (inclusive(given), next_minor().and_then(exclusive)),
        Op::Caret => {
            let high = if major != 0 {
                next_major()
            } else if minor == Some(0) {
                past_given()
            } else {
                next_minor()
            };
            (inclusive(given), high.and_then(exclusive))
        }
    }
}

/// Whether `version` satisfies `c`, by order.
pub fn admits(c: &Comparator<Global>, version: &Version<Global>) -> bool {
    let (low, high) = bounds(c);
    let above = low.map_or(true, |it| {
        let order = version.cmp_precedence(&it.at);
        order.is_gt() || (it.inclusive && order.is_eq())
    });
    let below = high.map_or(true, |it| {
        let order = version.cmp_precedence(&it.at);
        order.is_lt() || (it.inclusive && order.is_eq())
    });
    above && below
}

/// Whether `version` is in the range `req`: every comparator admits it.
pub fn within(req: &VersionReq<Global>, version: &Version<Global>) -> bool {
    req.comparators.iter().all(|c| admits(c, version))
}

/// Whether `version` is affected: in no `patched` and no `unaffected` range.
pub fn affected(patched: &[VersionReq<Global>], unaffected: &[VersionReq<Global>], version: &Version<Global>) -> bool {
    !patched.iter().chain(unaffected).any(|req| within(req, version))
}

/// Whether cargo counts `b` compatible with `a`: the same left-most non-zero part.
pub fn compatible(a: &Version<Global>, b: &Version<Global>) -> bool {
    match (a.major, a.minor) {
        (0, 0) => b.major == 0 && b.minor == 0 && b.patch == a.patch,
        (0, minor) => b.major == 0 && b.minor == minor,
        (major, _) => b.major == major,
    }
}

/// The fix for `version`: the least version above it that a `patched` range starts at, and
/// whether that is semver-compatible with `version` (so only the lock moves). The least is
/// the one to name: versions above `version` in its compatible line all come before every
/// version past that line, so a compatible fix, when there is one, is the least.
pub fn fix(patched: &[VersionReq<Global>], version: &Version<Global>) -> Option<(Version<Global>, bool)> {
    let mut least: Option<Version<Global>> = None;
    for req in patched {
        // Where the range starts: its highest low end, the pre-release floor `-0` dropped
        // (no one publishes `-0`; the release is what a person asks for).
        let Some(low) = req.comparators.iter()
            .filter_map(|c| bounds(c).0.map(|it| it.at))
            .max_by(Version::cmp_precedence)
        else {
            continue;
        };
        let low = if low.pre.as_str() == "0" { Version { pre: Prerelease::EMPTY, ..low } } else { low };
        if within(req, &low) && low.cmp_precedence(version).is_gt()
            && least.as_ref().map_or(true, |it| low.cmp_precedence(it).is_lt())
        {
            least = Some(low);
        }
    }
    let first = least?;
    let same = compatible(version, &first);
    Some((first, same))
}

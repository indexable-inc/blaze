//! Per-unit body claims and source identities. The caller owns the indexes and read sets.

use blaze_ids::ContentId;

/// The words of an entry a unit holds the file of, but whose records hold no body at the entry
/// (engine_bodies.rs `groups`): not that unit's body ([`BodyIs::Absent`]), never a refusal.
pub const ENTRY_ABSENT: &str = "no body of its crate's records is at this entry (a `cfg` left it out, or a macro replaced it)";

/// The refusal of a planned body whose file a unit holds, but whose records' walk of the file
/// listed no entry at its name: a fault of the plan or the records, named (rule 3).
pub const NO_ENTRY: &str = "its crate's records list no entry with a body at this name, though they hold its file (engine_body_plan.rs `decide`)";

/// The domain of a shared body's row source ([`source_at_views`]).
const VIEWS_DOMAIN: &str = "blaze-cli engine body rows at views 1";

/// The domain of a body's row source folded with its cumulative cfg-attribute chain
/// ([`source_with_cfg`]).
const CFG_SOURCE_DOMAIN: &str = "blaze-cli engine body row cfg 1";

/// Folds the cumulative cfg-attribute chain hash (file `#![cfg]`s + enclosing ancestors' `#[cfg]`s
/// + entry's own `#[cfg]`s) into a body's `source` so editing any enclosing `#[cfg]` moves the
/// body's task key directly without needing `Decision::Absent` to read `Section::Items` (rule 21).
pub fn source_with_cfg(source: ContentId, cfg: ContentId) -> ContentId {
    let mut h = blaze_ids::Hasher::new(CFG_SOURCE_DOMAIN);
    h.update(&source.0);
    h.update(&cfg.0);
    h.finish()
}

/// The source of each row of a body two units or more reach (D191): its text's source and every
/// such unit's view, in rank. A row's block names the units its body's rows are at
/// (engine_lines.rs `VIEW`, how a finding only some rows hold is printed), so they are inputs of
/// its key (rule 21): a unit that comes to reach the file, or leaves it, enters every row of its
/// bodies again, and a standing row's block never names a stale set. A body one unit reaches
/// keeps its text's source: its row and its output are unchanged.
pub fn source_at_views(source: ContentId, views: impl Iterator<Item = ContentId>) -> ContentId {
    let mut h = blaze_ids::Hasher::new(VIEWS_DOMAIN);
    h.update(&source.0);
    for view in views {
        h.update(&view.0);
    }
    h.finish()
}

/// What one unit's records say of one file its module tree reaches.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum FileIs {
    /// Its items record lists the file, and the file's entries were read through its records.
    Held,
    /// Its items record lists no file at the path: a `cfg` on the `mod` cut it in this unit.
    NotHeld,
    /// The unit's records could not say (they did not open, its scope was cut, its file's text
    /// did not read): refused by name.
    Refused(&'static str),
}

/// What one unit's records say of one body (an outline entry) of a file it holds.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum BodyIs {
    /// The records hold it: the unit can check it.
    Held,
    /// The records hold no body at the entry ([`ENTRY_ABSENT`]): not this unit's body.
    Absent,
    /// The records hold it but cannot give it a check, and why.
    Refused(&'static str),
}

impl BodyIs {
    /// A body's word from a refusal's words: [`ENTRY_ABSENT`] is no refusal.
    pub fn of_refusal(why: &'static str) -> BodyIs {
        if why == ENTRY_ABSENT { BodyIs::Absent } else { BodyIs::Refused(why) }
    }
}

/// What one unit's row of one body is ([`FileIs::decide`]).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Decision {
    /// No member unit claimed its file (no unit's module tree reaches it).
    Unreached,
    /// The unit's records hold it: the unit checks it (`took`: its claim's index).
    Taken { took: u32, unit: u32 },
    /// The unit's records refused it, or refused its file.
    Refused { why: &'static str, took: Option<u32> },
    /// The unit holds its file, not the entry (a `cfg` in the file, or a macro replaced it).
    Absent { took: Option<u32> },
    /// The unit does not hold its file.
    NotHeld,
}

/// Why a body is no unit's.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum OutsideIs {
    /// No unit holds its file.
    FileNotHeld,
    /// Units hold its file, none holds its entry.
    EntryAbsent,
}

impl FileIs {
    /// Query the body only when the unit holds the file.
    pub fn decide(self, unit: u32, body: impl FnOnce() -> Option<(BodyIs, u32)>) -> Decision {
        match self {
            Self::NotHeld => Decision::NotHeld,
            Self::Refused(why) => Decision::Refused { why, took: None },
            Self::Held => match body() {
                Some((BodyIs::Held, took)) => Decision::Taken { took, unit },
                Some((BodyIs::Absent, took)) => Decision::Absent { took: Some(took) },
                Some((BodyIs::Refused(why), took)) => Decision::Refused { why, took: Some(took) },
                None => Decision::Refused { why: NO_ENTRY, took: None },
            },
        }
    }
}

/// Require a claim from every reaching unit before reporting an absent body.
pub fn outside(
    claims: impl ExactSizeIterator<Item = (u32, FileIs)>,
    reachers: usize,
    body: impl Fn(u32) -> Option<BodyIs>,
) -> Option<OutsideIs> {
    if claims.len() == 0 || claims.len() < reachers {
        return None;
    }
    let mut held_file = false;
    for (unit, file) in claims {
        match file {
            FileIs::Refused(_) => return None,
            FileIs::NotHeld => {}
            FileIs::Held => {
                held_file = true;
                if body(unit) != Some(BodyIs::Absent) {
                    return None;
                }
            }
        }
    }
    Some(if held_file { OutsideIs::EntryAbsent } else { OutsideIs::FileNotHeld })
}

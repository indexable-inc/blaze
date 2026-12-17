//! Project outlined files into member row keys and count row reads and rebuilds.

pub(crate) use blaze_cli_records::engine_member_rows::{
    FileHead, MOST_UNCOVERED_NAMED, MemberRow, RowKey, RowRefused, encode, make, open, row_key,
};
#[cfg(test)]
pub(crate) use blaze_cli_records::engine_member_rows::Written;

/// Use the file's head when present and its text digest when the outline failed or lacks a head.
pub(crate) fn file_head_of(one: &crate::engine_tasks::Outlined<'_>) -> FileHead {
    if let Ok(record) = &one.made {
        if let Some(surface) = crate::engine_tasks::surface_of(record) {
            return FileHead::Head(surface);
        }
    }
    FileHead::Text(one.outline_source)
}

/// What the Bodies phase did with members' rows, a request's phases summed (the profile's
/// listing line): each member's row read by key, made from its whole listing, or made because
/// the bytes under its key did not open (counted, never put over: the store refuses other
/// bytes under a key, rule 21).
#[derive(Clone, Copy, Default, Debug, PartialEq, Eq)]
pub(crate) struct RowCounts {
    pub(crate) read: u32,
    pub(crate) made: u32,
    pub(crate) damaged: u32,
    /// THE ORACLE (tests only, engine_bodies.rs `groups`): rows read by key whose bytes are not
    /// the row made from today's whole listing of an opened member: a key that misses an input.
    #[cfg(test)]
    pub(crate) unequal: u32,
}

impl RowCounts {
    pub(crate) fn add(&mut self, other: RowCounts) {
        #[cfg(test)]
        {
            self.unequal = self.unequal.saturating_add(other.unequal);
        }
        self.read = self.read.saturating_add(other.read);
        self.made = self.made.saturating_add(other.made);
        self.damaged = self.damaged.saturating_add(other.damaged);
    }
}

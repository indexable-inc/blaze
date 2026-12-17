//! Inline task labels, coordinator snapshots and the status watchdog.
//! The host supplies observed requests and monotonic timestamps.

use core::fmt::{self, Write};
use core::time::Duration;

use bstd::procs::By;

/// The bytes of a task's label kept (cut at a character).
const LABEL: usize = 96;

/// A task's inline label, truncated at a UTF-8 character boundary.
#[derive(Clone, Copy)]
pub struct Label {
    bytes: [u8; LABEL],
    len: u8,
}

impl Label {
    pub const EMPTY: Label = Label { bytes: [0; LABEL], len: 0 };

    /// `text`, cut at the last character that fits.
    pub fn of(text: &str) -> Label {
        let mut label = Label::EMPTY;
        match label.write_str(text) {
            Ok(()) | Err(fmt::Error) => label,
        }
    }

    /// Debug output of `value`, truncated like [`Label::of`].
    pub fn debug(value: &impl fmt::Debug) -> Label {
        let mut label = Label::EMPTY;
        // A short write stops formatting before later fragments can fill a partial character's gap.
        match write!(label, "{value:?}") {
            Ok(()) | Err(fmt::Error) => label,
        }
    }

    pub fn as_str(&self) -> &str {
        // Whole characters alone are written (`write_str`): the bytes are UTF-8.
        let bytes = self.bytes.get(..usize::from(self.len)).unwrap_or_default();
        core::str::from_utf8(bytes).unwrap_or_default()
    }
}

impl fmt::Write for Label {
    fn write_str(&mut self, text: &str) -> fmt::Result {
        let at = usize::from(self.len);
        let room = LABEL.checked_sub(at).ok_or(fmt::Error)?;
        let prefix = bstd::safety::truncate_utf8(text, room);
        let end = at + prefix.len();
        let len = u8::try_from(end).map_err(|_| fmt::Error)?;
        self.bytes.get_mut(at..end).ok_or(fmt::Error)?.copy_from_slice(prefix.as_bytes());
        self.len = len;
        if prefix.len() < text.len() { Err(fmt::Error) } else { Ok(()) }
    }
}

/// Work on the coordinator thread, including gaps between worker phases and post-drive commit.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u8)]
pub enum CoordinatorOp {
    Idle = 0,
    Planning,
    AdmitPipeline,
    Dispatch,
    CollectWait,
    Merge,
    PutPhase,
    FlushStore,
    ServeFound,
    NextPhase,
    PhaseArena,
    Finish,
    MakeLines,
    PrintAnswer,
    SaveAnswer,
    CommitStore,
}

impl CoordinatorOp {
    /// Four low bits hold the operation (`0..=15`); the remaining bits hold exact nanoseconds for
    /// commands lasting up to ~36 years. Saturate rather than wrap beyond that range.
    pub fn pack(self, now_ns: u64) -> u64 {
        let tag = match self {
            Self::Idle => 0,
            Self::Planning => 1,
            Self::AdmitPipeline => 2,
            Self::Dispatch => 3,
            Self::CollectWait => 4,
            Self::Merge => 5,
            Self::PutPhase => 6,
            Self::FlushStore => 7,
            Self::ServeFound => 8,
            Self::NextPhase => 9,
            Self::PhaseArena => 10,
            Self::Finish => 11,
            Self::MakeLines => 12,
            Self::PrintAnswer => 13,
            Self::SaveAnswer => 14,
            Self::CommitStore => 15,
        };
        (now_ns.min(u64::MAX >> 4) << 4) | tag
    }

    pub fn unpack(packed: u64) -> (Self, u64) {
        let op = match packed & 15 {
            0 => Self::Idle,
            1 => Self::Planning,
            2 => Self::AdmitPipeline,
            3 => Self::Dispatch,
            4 => Self::CollectWait,
            5 => Self::Merge,
            6 => Self::PutPhase,
            7 => Self::FlushStore,
            8 => Self::ServeFound,
            9 => Self::NextPhase,
            10 => Self::PhaseArena,
            11 => Self::Finish,
            12 => Self::MakeLines,
            13 => Self::PrintAnswer,
            14 => Self::SaveAnswer,
            15.. => Self::CommitStore,
        };
        (op, packed >> 4)
    }

    /// Concise lowercase label for the live dashboard hint when no worker slots are active.
    pub const fn hint_label(self) -> &'static str {
        match self {
            Self::Idle => "",
            Self::Planning => "planning",
            Self::AdmitPipeline => "admitting pipeline",
            Self::Dispatch => "dispatching",
            Self::CollectWait => "waiting on scripts",
            Self::Merge => "merging phase",
            Self::PutPhase => "writing phase records",
            Self::FlushStore => "flushing store",
            Self::ServeFound => "serving discovered files",
            Self::NextPhase => "next phase",
            Self::PhaseArena => "reclaiming phase arena",
            Self::Finish => "finishing engine",
            Self::MakeLines => "rendering diagnostics",
            Self::PrintAnswer => "printing answer",
            Self::SaveAnswer => "saving answer",
            Self::CommitStore => "committing store",
        }
    }
}

/// From a stop asked to the process ended, at most (the brief's 2 s).
pub const STOP_BOUND: Duration = Duration::from_secs(2);

/// `d` in ns.
pub fn ns(d: Duration) -> u64 {
    u64::try_from(d.as_nanos()).unwrap_or(u64::MAX)
}

/// What the watcher does at a look.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Act {
    Nothing,
    Status(By),
    Line,
    /// The workers did not stop within [`STOP_BOUND`]: the stop is the watcher's.
    Stopped(By),
}

/// The watcher's core (rule 14): a function of the time and what is asked.
#[derive(Debug)]
pub struct Watch {
    every: Option<u64>,
    next_line: u64,
    stop_from: Option<(By, u64)>,
    done: bool,
}

impl Watch {
    pub fn new(every: Option<Duration>) -> Watch {
        let every = every.map(ns).filter(|every| *every > 0);
        Watch { every, next_line: every.unwrap_or(0), stop_from: None, done: false }
    }

    /// At `now`: the stop asked, the status asked (taken), whether the driver claimed the stop.
    pub fn look(&mut self, now: u64, stop: Option<By>, status: Option<By>, claimed: bool) -> Act {
        if self.done {
            return Act::Nothing;
        }
        if let Some(by) = stop {
            let (by, from) = *self.stop_from.get_or_insert((by, now));
            if claimed {
                self.done = true;
            } else if now.saturating_sub(from) >= ns(STOP_BOUND) {
                self.done = true;
                return Act::Stopped(by);
            }
            return Act::Nothing;
        }
        if let Some(by) = status {
            return Act::Status(by);
        }
        match self.every {
            Some(every) if now >= self.next_line => {
                self.next_line = now.saturating_add(every);
                Act::Line
            }
            Some(_) | None => Act::Nothing,
        }
    }
}

#[cfg(test)]
mod tests {
    use blaze_own::String;

    use super::{LABEL, Label};

    #[test]
    fn label_keeps_only_the_utf8_prefix_that_fits() -> Result<(), core::str::Utf8Error> {
        let alloc = blaze_own::testing::heap().alloc();
        let prefix = core::str::from_utf8(&[b'x'; LABEL - 1])?;
        let mut text = String::from_str_in(prefix, alloc);
        text.push_str("é!");
        assert_eq!(Label::of(&text).as_str(), prefix);

        // The opening debug quote consumes one byte. The closing quote must not fill the gap.
        let debug_prefix = core::str::from_utf8(&[b'x'; LABEL - 2])?;
        let mut value = String::from_str_in(debug_prefix, alloc);
        value.push('é');
        let mut expected = String::from_str_in("\"", alloc);
        expected.push_str(debug_prefix);
        assert_eq!(Label::debug(&value.as_str()).as_str(), expected.as_str());
        Ok(())
    }
}

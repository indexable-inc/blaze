//! THE GUEST'S MACHINE: the compile-time process's side, sans-IO (C5), under its standard
//! library's `sys` layer (comptime-native.md, "The std backend"). The library calls
//! [`Guest::call`], writes the frame [`Guest::next_effect`] gives it, reads one frame back and
//! steps it in; [`Guest::answer`] is then the typed answer, checked to fit the call it answers.
//! One call is in flight at a time (call.rs, "Lockstep").

#![blaze::sans_io]

use blaze_own::cap::Vec;
use blaze_own::{Alloc, DropWith};

use crate::call::{Answer, Call, CallKind, SysError, Want};
use crate::host::{Guard, Nanos, guard};
use crate::wire::{WireError, WireLimits, read_answer, write_call};

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum GuestState {
    /// No call in flight.
    Ready,
    /// A call sent, its answer not yet in.
    Waiting { on: CallKind },
    /// The answer to `on` is in ([`Guest::answer`]); the next call may be made.
    Answered { on: CallKind },
    /// `Return` or `Exit` sent: nothing more crosses.
    Ended,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum GuestEvent<'e> {
    /// One frame's body from the host.
    Frame(&'e [u8]),
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum GuestEffect<'g> {
    Send { frame: &'g [u8] },
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum GuestError {
    /// A call while one is in flight, or after the end.
    Busy { state: GuestState },
    /// A frame while none was awaited.
    Unasked,
    /// A frame that is not this protocol's.
    Wire(WireError),
    /// An answer of a kind the call cannot have.
    Mismatch { on: CallKind },
    /// [`Guest::answer`] with no answer in.
    NoAnswer,
}

pub struct GuestOpts<'a> {
    pub wire: WireLimits = WireLimits::SHIPPED,
    pub alloc: Alloc<'a>,
}

// A single grant releases both frames if a call is abandoned.
#[blaze::linear]
struct Frames {
    send: Vec<u8>,
    answer: Vec<u8>,
}

impl DropWith<Alloc<'_>> for Frames {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'_>) {
        let Self { send, answer } = self;
        (send, answer).drop_with(alloc);
    }
}

// Keep the request details lost by CallKind until we have verified its reply.
#[derive(Clone, Copy)]
enum Expected {
    Hello(u32),
    Look(Want),
    Random(u32),
    Kind(CallKind),
}

impl Expected {
    fn kind(self) -> CallKind {
        match self {
            Self::Hello(_) => CallKind::Hello,
            Self::Look(_) => CallKind::Look,
            Self::Random(_) => CallKind::Random,
            Self::Kind(kind) => kind,
        }
    }

    fn accepts(self, answer: &Answer<'_>) -> bool {
        if matches!(answer, Answer::Error(_)) {
            return fits(self.kind(), answer);
        }
        match self {
            Self::Hello(version) => matches!(answer, Answer::Hello { protocol } if *protocol == version),
            Self::Look(Want::Read) => matches!(answer, Answer::File { .. }),
            Self::Look(Want::Stat) => matches!(answer, Answer::Stat { .. }),
            Self::Look(Want::List) => matches!(answer, Answer::Listing { .. }),
            Self::Random(len) => matches!(answer, Answer::Random { bytes } if u32::try_from(bytes.len()) == Ok(len)),
            Self::Kind(kind) => fits(kind, answer),
        }
    }
}

#[derive(Clone, Copy)]
enum Phase {
    Ready,
    Queued(Option<Expected>),
    Waiting(Expected),
    Answered(CallKind),
    Ended,
}

pub struct Guest<'a> {
    wire: WireLimits,
    phase: Phase,
    frames: Guard<'a, Frames>,
}

impl<'a> Guest<'a> {
    pub fn new(opts: GuestOpts<'a>) -> Guest<'a> {
        let frames = Frames { send: Vec::new(), answer: Vec::new() };
        Guest {
            wire: opts.wire,
            phase: Phase::Ready,
            frames: guard(frames, opts.alloc),
        }
    }

    /// The caps checked when encoding requests and decoding replies.
    pub const fn wire_limits(&self) -> WireLimits {
        self.wire
    }

    pub fn state(&self) -> GuestState {
        match self.phase {
            Phase::Ready => GuestState::Ready,
            Phase::Queued(Some(expected)) | Phase::Waiting(expected) => GuestState::Waiting { on: expected.kind() },
            Phase::Answered(on) => GuestState::Answered { on },
            Phase::Queued(None) | Phase::Ended => GuestState::Ended,
        }
    }

    /// The guest waits on nothing but its answer, which the host bounds.
    pub fn next_deadline(&self) -> Option<Nanos> {
        None
    }

    pub fn call(&mut self, call: &Call<'_>) -> Result<(), GuestError> {
        let first = match self.phase {
            Phase::Ready => true,
            Phase::Answered(_) => false,
            Phase::Queued(_) | Phase::Waiting(_) | Phase::Ended => return Err(GuestError::Busy { state: self.state() }),
        };
        if first != matches!(call, Call::Hello { .. }) {
            return Err(GuestError::Mismatch { on: call.kind() });
        }
        with alloc = self.frames.1 {
            self.frames.0.send.clear();
            write_call(call, &mut self.frames.0.send, self.wire).map_err(GuestError::Wire)?;
        }
        self.phase = Phase::Queued(match call {
            Call::Return { .. } | Call::Exit { .. } => None,
            Call::Hello { protocol } => Some(Expected::Hello(*protocol)),
            Call::Look { want, .. } => Some(Expected::Look(*want)),
            Call::Random { len } => Some(Expected::Random(*len)),
            Call::Env { .. } | Call::EnvAll | Call::Args | Call::Cwd | Call::Clock { .. }
            | Call::Write { .. } | Call::WriteFile { .. } | Call::SetLen { .. } | Call::CreateDir { .. }
            | Call::Remove { .. } | Call::Rename { .. } | Call::Sleep { .. } | Call::Thread | Call::Socket
            | Call::Spawn { .. } | Call::Bridge { .. } | Call::TrackEnv { .. } | Call::TrackPath { .. }
            | Call::Denied { .. } => Some(Expected::Kind(call.kind())),
        });
        Ok(())
    }

    pub fn next_effect(&mut self) -> Option<GuestEffect<'_>> {
        let Phase::Queued(expected) = self.phase else { return None };
        self.phase = match expected {
            Some(expected) => Phase::Waiting(expected),
            None => Phase::Ended,
        };
        Some(GuestEffect::Send { frame: &self.frames.0.send })
    }

    pub fn step(&mut self, _now: Nanos, event: GuestEvent<'_>) -> Result<(), GuestError> {
        let GuestEvent::Frame(body) = event;
        let Phase::Waiting(expected) = self.phase else { return Err(GuestError::Unasked) };
        let on = expected.kind();
        let answer = read_answer(body, self.wire).map_err(GuestError::Wire)?;
        if !expected.accepts(&answer) {
            return Err(GuestError::Mismatch { on });
        }
        with alloc = self.frames.1 {
            self.frames.0.answer.clear();
            self.frames.0.answer.extend_from_slice(body);
        }
        self.phase = Phase::Answered(on);
        Ok(())
    }

    pub fn answer(&self) -> Result<Answer<'_>, GuestError> {
        match self.phase {
            Phase::Answered(_) => read_answer(self.frames.0.answer.as_slice(), self.wire).map_err(GuestError::Wire),
            Phase::Ready | Phase::Queued(_) | Phase::Waiting(_) | Phase::Ended => Err(GuestError::NoAnswer),
        }
    }
}

/// Whether `answer` is one the call `on` can have.
pub fn fits(on: CallKind, answer: &Answer<'_>) -> bool {
    use CallKind as K;
    if matches!(on, K::Return | K::Exit) {
        return false;
    }
    match answer {
        Answer::Hello { .. } => on == K::Hello,
        Answer::File { .. } | Answer::Listing { .. } => on == K::Look,
        Answer::Stat { .. } => on == K::Look,
        Answer::Value { .. } => matches!(on, K::Env | K::Cwd),
        Answer::Words { .. } => matches!(on, K::EnvAll | K::Args),
        Answer::Clock { .. } => on == K::Clock,
        Answer::Random { .. } => on == K::Random,
        Answer::Done => matches!(
            on,
            K::Write | K::WriteFile | K::SetLen | K::CreateDir | K::Remove | K::Rename | K::Sleep | K::TrackEnv | K::TrackPath
        ),
        Answer::Spawned { .. } => on == K::Spawn,
        Answer::Bridge { .. } => on == K::Bridge,
        Answer::Error(SysError::TooLarge) => !matches!(on, K::Hello | K::Clock | K::Sleep | K::TrackEnv),
        Answer::Error(SysError::Invalid) if on == K::Args => true,
        Answer::Error(SysError::Invalid | SysError::NotFound | SysError::NotADir | SysError::IsADir
            | SysError::ReadOnly | SysError::Unsupported | SysError::NoSpace | SysError::Exists | SysError::NotEmpty) =>
            !matches!(on, K::Hello | K::EnvAll | K::Args | K::Cwd | K::Clock | K::Random | K::Sleep | K::TrackEnv),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::wire::{split_frame, write_answer};

    fn reply(guest: &mut Guest<'_>, answer: Answer<'_>) -> Result<(), GuestError> {
        let alloc = blaze_own::testing::heap().alloc();
        let mut frame = guard(Vec::new(), alloc);
        with alloc = alloc { write_answer(&answer, &mut frame.0, guest.wire).unwrap(); }
        let (body, _) = split_frame(&frame.0, guest.wire).unwrap().unwrap();
        guest.step(Nanos(0), GuestEvent::Frame(body))
    }

    #[test]
    fn only_a_sent_request_can_be_answered() {
        let mut guest = Guest::new(GuestOpts { alloc: blaze_own::testing::heap().alloc(), .. });
        let hello = Call::Hello { protocol: crate::PROTOCOL };
        let accepted = Answer::Hello { protocol: crate::PROTOCOL };
        assert_eq!(guest.call(&Call::Args), Err(GuestError::Mismatch { on: CallKind::Args }));
        guest.call(&hello).unwrap();
        assert_eq!(reply(&mut guest, accepted), Err(GuestError::Unasked));
        assert!(guest.next_effect().is_some());
        assert!(guest.next_effect().is_none());
        assert_eq!(reply(&mut guest, Answer::Hello { protocol: 0 }), Err(GuestError::Mismatch { on: CallKind::Hello }));
        reply(&mut guest, accepted).unwrap();
        assert_eq!(reply(&mut guest, accepted), Err(GuestError::Unasked));
        assert_eq!(guest.call(&hello), Err(GuestError::Mismatch { on: CallKind::Hello }));
        guest.call(&Call::Exit { code: 0 }).unwrap();
        assert!(guest.next_effect().is_some());
        assert!(guest.next_effect().is_none());
        assert_eq!(reply(&mut guest, accepted), Err(GuestError::Unasked));
        for kind in [CallKind::Exit, CallKind::Return] {
            assert!(!fits(kind, &Answer::Error(SysError::TooLarge)));
            assert!(!fits(kind, &Answer::Error(SysError::Invalid)));
        }
    }

    #[test]
    fn reply_must_match_requested_lookup_and_random_length() {
        let mut guest = Guest::new(GuestOpts { alloc: blaze_own::testing::heap().alloc(), .. });
        guest.call(&Call::Hello { protocol: crate::PROTOCOL }).unwrap();
        assert!(guest.next_effect().is_some());
        reply(&mut guest, Answer::Hello { protocol: crate::PROTOCOL }).unwrap();
        guest.call(&Call::Look { path: b"/file", want: Want::Stat }).unwrap();
        assert!(guest.next_effect().is_some());
        assert_eq!(reply(&mut guest, Answer::File { bytes: b"" }), Err(GuestError::Mismatch { on: CallKind::Look }));
        assert_eq!(guest.answer(), Err(GuestError::NoAnswer));
        reply(&mut guest, Answer::Error(SysError::NotFound)).unwrap();
        guest.call(&Call::Random { len: 2 }).unwrap();
        assert!(guest.next_effect().is_some());
        for bytes in [&b"x"[..], &b"xyz"[..]] {
            assert_eq!(reply(&mut guest, Answer::Random { bytes }), Err(GuestError::Mismatch { on: CallKind::Random }));
        }
        reply(&mut guest, Answer::Random { bytes: b"xy" }).unwrap();
        assert_eq!(guest.answer(), Ok(Answer::Random { bytes: b"xy" }));
    }
}

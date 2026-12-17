//! The remote-execution protocol: types and their wire form (decision 16). A remote worker is
//! the same task code on another machine, reading nothing but the records its action names.
//!
//! The worker contract:
//! 1. A [`Batch`] arrives: the namespace, the toolchain, and actions. Each action is the core's
//!    [`Action`] (the record it makes, the records it may read).
//! 2. The worker pulls each action's inputs from the bucket (verified like any pull) and runs
//!    the task with an [`Inputs`] reader holding those records and nothing else. A read of
//!    anything else is the core's [`NotAnInput`], and the action fails with it.
//! 3. The worker writes all results of the batch as segments of the batch's namespace, each
//!    with a statement signed by its builder key (role build), as a push does: each record made
//!    is filed under its own kind and key (the action's `made`). It answers an [`Outcome`] per
//!    action: the segments holding its records, its logs and its usage. The outcome is a record
//!    of the core's `ActionResult` kind, keyed by the toolchain, the record made and the inputs
//!    ([`Outcome::record`]).
//! 4. The results must be byte-identical to a local run of the same action (rule
//!    deterministic-output). The simulation checks it, and a push's determinism check compares
//!    them to what a second builder made.
//!
//! Where an action runs is the driver's rule, not this crate's
//! (`blaze_keyed::driver::stays_local`): under [`blaze_keyed::exec::LOCAL_TASKS`] misses
//! everything stays local, and cold fan-out goes remote in batches.
//!
//! Wire form of a batch, little-endian: `BLRA`, format u32, namespace u64, toolchain digest 32,
//! actions u32, zero u32. Per action: made (tag u16, zero u16, key 32), inputs u32, then inputs
//! of 36 bytes each (tag u16, zero u16, key 32). An outcome per action: `BLRO`, format u32,
//! action key 32, status u32 (0 made, 1 not an input, 2 failed), segments u32, log length u32,
//! zero u32, cpu ns u64, peak bytes u64, then segments of 56 bytes (as a bundle's), the log,
//! and for status 1 the record asked (36 bytes).
//!
//! Batch and outcome counts fit in u32 by construction. If those limits change,
//! the encoders use u32::MAX so the decoder rejects an oversized count instead of wrapping.
//!
//! Everything owned is in the allocator `'a` its caller names.

#![blaze::sans_io]
#![deny(blaze::sans_io_core)]

use core::fmt;

use blaze_cas::plain::Namespace;
use blaze_ids::ContentId;
pub use blaze_keyed::exec::{Action, NotAnInput, RecordRef};
use blaze_keyed::kind::{ActionInputs, ActionResult, Kind, Tag, ToolId};
use blaze_keyed::store::WireError;
#[cfg(any(feature = "sign", test))]
use blaze_keyed::store::StoreError;
use blaze_own::{Alloc, AllocFailure, BTreeMap, DropWith, LinearGuard, Vec, cap, replace_linear};

use crate::{
    bundle::SEGMENTS_MOST,
    segment::SegmentRef,
    wire::{Bounded, id_at, u32_at, u64_at},
};

const ROW: usize = SegmentRef::ROW;

/// The most actions a batch holds.
pub const ACTIONS_MOST: usize = 4096;
/// The most inputs an action names.
pub const INPUTS_MOST: usize = 1 << 16;
/// The most bytes a batch may be.
pub const BATCH_MOST: u64 = 64 << 20;
/// The most bytes an action's log may be.
pub const LOG_MOST: usize = 1 << 20;

/// Why a batch or an outcome is refused: by its bound or its form.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ExecRefused {
    /// A batch of more actions than [`ACTIONS_MOST`].
    TooManyActions,
    /// A batch larger than [`BATCH_MOST`] encoded.
    BatchTooLarge,
    /// Not a batch of format 1.
    NotABatch,
    /// A batch or an outcome cut short.
    CutShort,
    /// An action of more inputs than [`INPUTS_MOST`] or than the batch holds.
    TooManyInputs,
    /// A batch with bytes past its last action.
    BatchTrailing,
    /// Not an outcome of format 1.
    NotAnOutcome,
    /// An outcome for another action than the one asked.
    OtherAction,
    /// An outcome past its bounds (its log, its segments, its reserved field).
    OutcomePastBounds,
    /// An outcome naming segments for an action that made nothing.
    SegmentsForNothing,
    /// An outcome naming a malformed segment.
    MalformedSegment(WireError),
    /// The allocator refused a bounded request.
    Allocate(AllocFailure),
    /// An outcome of an unknown status.
    UnknownStatus(u32),
    /// An outcome with bytes past its end.
    OutcomeTrailing,
}

impl fmt::Display for ExecRefused {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            ExecRefused::TooManyActions => f.write_str("a batch of more actions than a batch holds"),
            ExecRefused::BatchTooLarge => f.write_str("a batch larger than a batch may be"),
            ExecRefused::NotABatch => f.write_str("not a batch of format 1"),
            ExecRefused::CutShort => f.write_str("a batch or an outcome cut short"),
            ExecRefused::TooManyInputs => f.write_str("an action of more inputs than an action names or the batch holds"),
            ExecRefused::BatchTrailing => f.write_str("a batch with bytes past its last action"),
            ExecRefused::NotAnOutcome => f.write_str("not an outcome of format 1"),
            ExecRefused::OtherAction => f.write_str("an outcome for another action"),
            ExecRefused::OutcomePastBounds => f.write_str("an outcome past its bounds"),
            ExecRefused::SegmentsForNothing => f.write_str("an outcome naming segments for an action that made nothing"),
            ExecRefused::MalformedSegment(cause) => write!(f, "an outcome naming a malformed segment: {cause}"),
            ExecRefused::Allocate(cause) => write!(f, "remote execution allocation failed: {cause}"),
            ExecRefused::UnknownStatus(status) => write!(f, "an outcome of an unknown status {status}"),
            ExecRefused::OutcomeTrailing => f.write_str("an outcome with bytes past its end"),
        }
    }
}

impl core::error::Error for ExecRefused {}

/// An action as owned and sent: at most [`INPUTS_MOST`] inputs, by construction.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Sent<'a> {
    pub made: RecordRef,
    pub inputs: Bounded<RecordRef, INPUTS_MOST, Alloc<'a>>,
}

impl Sent<'_> {
    pub fn as_action(&self) -> Action<'_> {
        Action { made: self.made, inputs: &self.inputs }
    }

    /// Its bytes on the wire: made (36), inputs u32, inputs (36 each).
    fn wire_len(&self) -> u64 {
        40 + 36 * crate::wide(self.inputs.len())
    }
}

/// A batch: at most [`ACTIONS_MOST`] actions and [`BATCH_MOST`] bytes encoded. Made only by
/// [`Batch::new`] or [`Batch::decode`], so every batch that exists decodes back to itself.
#[derive(Debug)]
pub struct Batch<'a> {
    namespace: Namespace,
    toolchain: ContentId,
    actions: cap::Vec<Sent<'a>>,
    alloc: Alloc<'a>,
}

impl Drop for Batch<'_> {
    fn drop(&mut self) {
        replace_linear(&mut self.actions, cap::Vec::new()).drop_with(self.alloc);
    }
}

impl PartialEq for Batch<'_> {
    fn eq(&self, other: &Self) -> bool {
        self.namespace == other.namespace && self.toolchain == other.toolchain && self.actions == other.actions
    }
}

impl Eq for Batch<'_> {}

fn buffer<'a, T>(len: usize, alloc: Alloc<'a>) -> Result<LinearGuard<cap::Vec<T>, impl FnOnce(cap::Vec<T>) + 'a>, AllocFailure> {
    let items = with alloc = alloc { cap::Vec::try_with_capacity(len)? };
    Ok(LinearGuard::new(items, move |v: cap::Vec<T>| v.drop_with(alloc)))
}

fn put_ref(out: &mut cap::Vec<u8>, it: &RecordRef) -> Result<(), AllocFailure> using alloc: Alloc<'_> {
    out.try_extend_from_slice(&it.tag.0.to_le_bytes())?;
    out.try_extend_from_slice(&[0, 0])?;
    out.try_extend_from_slice(&it.key.0)
}

fn ref_at(bytes: &[u8], at: usize) -> Option<RecordRef> {
    let [lo, hi, 0, 0, key @ ..] = bytes.get(at..)?.get(..36)? else {
        return None;
    };
    Some(RecordRef { tag: Tag(u16::from_le_bytes([*lo, *hi])), key: id_at(key, 0)? })
}

impl<'a> Batch<'a> {
    /// The batch, or why not: more actions than [`ACTIONS_MOST`] or more bytes encoded than
    /// [`BATCH_MOST`], the bounds its decoder holds it to.
    pub fn new(namespace: Namespace, toolchain: ContentId, actions: impl IntoIterator<Item = Sent<'a>>, alloc: Alloc<'a>) -> Result<Batch<'a>, ExecRefused> {
        let mut batch = Batch { namespace, toolchain, actions: cap::Vec::new(), alloc };
        let mut len = 56;
        for action in actions {
            if batch.actions.len() == ACTIONS_MOST {
                return Err(ExecRefused::TooManyActions);
            }
            len += action.wire_len();
            if len > BATCH_MOST {
                return Err(ExecRefused::BatchTooLarge);
            }
            with alloc = alloc {
                batch.actions.try_push(action).map_err(|err| ExecRefused::Allocate(err.why))?;
            }
        }
        Ok(batch)
    }

    pub fn namespace(&self) -> Namespace {
        self.namespace
    }

    pub fn toolchain(&self) -> ContentId {
        self.toolchain
    }

    pub fn actions(&self) -> &[Sent<'a>] {
        &self.actions
    }

    pub fn encode<'o>(&self, alloc: Alloc<'o>) -> Result<LinearGuard<cap::Vec<u8>, impl FnOnce(cap::Vec<u8>) + 'o>, AllocFailure> {
        let len = 56 + self.actions.iter().map(Sent::wire_len).sum::<u64>();
        let mut out = buffer(usize::try_from(len).unwrap_or(usize::MAX), alloc)?;
        with alloc = alloc {
            out.try_extend_from_slice(b"BLRA")?;
            out.try_extend_from_slice(&1u32.to_le_bytes())?;
            out.try_extend_from_slice(&self.namespace.0.to_le_bytes())?;
            out.try_extend_from_slice(&self.toolchain.0)?;
            out.try_extend_from_slice(&u32::try_from(self.actions.len()).unwrap_or(u32::MAX).to_le_bytes())?;
            out.try_extend_from_slice(&0u32.to_le_bytes())?;
            for action in self.actions.iter() {
                put_ref(&mut out, &action.made)?;
                out.try_extend_from_slice(&u32::try_from(action.inputs.len()).unwrap_or(u32::MAX).to_le_bytes())?;
                for input in &action.inputs {
                    put_ref(&mut out, input)?;
                }
            }
        }
        Ok(out)
    }

    /// The batch in `bytes`, within its bounds, in `alloc`.
    pub fn decode(bytes: &[u8], alloc: Alloc<'a>) -> Result<Batch<'a>, ExecRefused> {
        if crate::wide(bytes.len()) > BATCH_MOST {
            return Err(ExecRefused::BatchTooLarge);
        }
        if bytes.len() < 56 || !bytes.starts_with(b"BLRA") || u32_at(bytes, 4).ok_or(ExecRefused::CutShort)? != 1 || u32_at(bytes, 52).ok_or(ExecRefused::CutShort)? != 0 {
            return Err(ExecRefused::NotABatch);
        }
        let count = crate::index(u32_at(bytes, 48).ok_or(ExecRefused::CutShort)?);
        if count > ACTIONS_MOST {
            return Err(ExecRefused::TooManyActions);
        }
        if count > (bytes.len() - 56) / 40 {
            return Err(ExecRefused::CutShort);
        }
        let mut at = 56;
        let mut actions = buffer(count, alloc).map_err(ExecRefused::Allocate)?;
        for _ in 0..count {
            let made = ref_at(bytes, at).ok_or(ExecRefused::CutShort)?;
            let n = crate::index(u32_at(bytes, at + 36).ok_or(ExecRefused::CutShort)?);
            if n > INPUTS_MOST || n > (bytes.len() - at - 40) / 36 {
                return Err(ExecRefused::TooManyInputs);
            }
            at += 40;
            let mut inputs = Vec::try_with_capacity_in(n, alloc).map_err(ExecRefused::Allocate)?;
            for _ in 0..n {
                inputs.try_push(ref_at(bytes, at).ok_or(ExecRefused::CutShort)?).map_err(|err| ExecRefused::Allocate(err.why))?;
                at += 36;
            }
            let inputs = Bounded::within_limit(inputs).ok_or(ExecRefused::TooManyInputs)?;
            with alloc = alloc {
                actions.try_push(Sent { made, inputs }).map_err(|err| ExecRefused::Allocate(err.why))?;
            }
        }
        if at != bytes.len() {
            return Err(ExecRefused::BatchTrailing);
        }
        Ok(Batch {
            namespace: Namespace(u64_at(bytes, 8).ok_or(ExecRefused::CutShort)?),
            toolchain: id_at(bytes, 16).ok_or(ExecRefused::CutShort)?,
            actions: LinearGuard::dismiss(actions),
            alloc,
        })
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Default, Debug)]
pub struct Usage {
    pub cpu_ns: u64,
    pub peak_bytes: u64,
}

/// What became of one action.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Status<'a> {
    /// Its records are in these segments.
    Made(Bounded<SegmentRef, SEGMENTS_MOST, Alloc<'a>>),
    NotAnInput(NotAnInput),
    Failed,
}

/// An action's outcome; every bounded field is bounded by its type, so it decodes back.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Outcome<'a> {
    pub action: ContentId,
    pub status: Status<'a>,
    pub logs: Bounded<u8, LOG_MOST, Alloc<'a>>,
    pub usage: Usage,
}

impl<'a> Outcome<'a> {
    pub fn encode<'o>(&self, alloc: Alloc<'o>) -> Result<LinearGuard<cap::Vec<u8>, impl FnOnce(cap::Vec<u8>) + 'o>, AllocFailure> {
        let (status, segments): (u32, &[SegmentRef]) = match &self.status {
            Status::Made(segments) => (0, segments),
            Status::NotAnInput(_) => (1, &[]),
            Status::Failed => (2, &[]),
        };
        let len = 72 + segments.len() * ROW + self.logs.len() + usize::from(status == 1) * 36;
        let mut out = buffer(len, alloc)?;
        with alloc = alloc {
            out.try_extend_from_slice(b"BLRO")?;
            out.try_extend_from_slice(&1u32.to_le_bytes())?;
            out.try_extend_from_slice(&self.action.0)?;
            out.try_extend_from_slice(&status.to_le_bytes())?;
            out.try_extend_from_slice(&u32::try_from(segments.len()).unwrap_or(u32::MAX).to_le_bytes())?;
            out.try_extend_from_slice(&u32::try_from(self.logs.len()).unwrap_or(u32::MAX).to_le_bytes())?;
            out.try_extend_from_slice(&0u32.to_le_bytes())?;
            out.try_extend_from_slice(&self.usage.cpu_ns.to_le_bytes())?;
            out.try_extend_from_slice(&self.usage.peak_bytes.to_le_bytes())?;
            for it in segments {
                out.try_extend_from_slice(&it.encode())?;
            }
            out.try_extend_from_slice(&self.logs)?;
            if let Status::NotAnInput(it) = &self.status {
                put_ref(&mut out, &it.asked)?;
            }
        }
        Ok(out)
    }

    /// The outcome in `bytes` for the action making `action`, in `alloc`.
    pub fn decode(bytes: &[u8], action: RecordRef, alloc: Alloc<'a>) -> Result<Outcome<'a>, ExecRefused> {
        if bytes.len() < 72 || !bytes.starts_with(b"BLRO") || u32_at(bytes, 4).ok_or(ExecRefused::CutShort)? != 1 {
            return Err(ExecRefused::NotAnOutcome);
        }
        if id_at(bytes, 8).ok_or(ExecRefused::CutShort)? != action.key {
            return Err(ExecRefused::OtherAction);
        }
        let status = u32_at(bytes, 40).ok_or(ExecRefused::CutShort)?;
        let segments = crate::index(u32_at(bytes, 44).ok_or(ExecRefused::CutShort)?);
        let log = crate::index(u32_at(bytes, 48).ok_or(ExecRefused::CutShort)?);
        if log > LOG_MOST || segments > SEGMENTS_MOST || u32_at(bytes, 52).ok_or(ExecRefused::CutShort)? != 0 {
            return Err(ExecRefused::OutcomePastBounds);
        }
        if status != 0 && segments != 0 {
            return Err(ExecRefused::SegmentsForNothing);
        }
        // Validate the entire frame before allocating, including the optional record.
        // The limits above bound the product and the sum even on 32-bit targets.
        let logs_at = 72 + segments * ROW;
        let end = logs_at + log;
        let expected = end + usize::from(status == 1) * 36;
        if bytes.len() < expected {
            return Err(ExecRefused::CutShort);
        }
        if bytes.len() > expected {
            return Err(ExecRefused::OutcomeTrailing);
        }
        let status = match status {
            0 => {
                let mut refs = Vec::try_with_capacity_in(segments, alloc).map_err(ExecRefused::Allocate)?;
                for row in bytes.get(72..logs_at).ok_or(ExecRefused::CutShort)?.chunks_exact(ROW) {
                    let segment = SegmentRef::decode(row).map_err(ExecRefused::MalformedSegment)?;
                    refs.try_push(segment).map_err(|err| ExecRefused::Allocate(err.why))?;
                }
                Status::Made(Bounded::within_limit(refs).ok_or(ExecRefused::OutcomePastBounds)?)
            }
            1 => {
                let asked = ref_at(bytes, end).ok_or(ExecRefused::CutShort)?;
                Status::NotAnInput(NotAnInput { asked, action })
            }
            2 => Status::Failed,
            other => return Err(ExecRefused::UnknownStatus(other)),
        };
        let logs = bytes.get(logs_at..end).ok_or(ExecRefused::CutShort)?;
        let mut bytes_log = Vec::new_in(alloc);
        bytes_log.try_extend_from_slice(logs).map_err(ExecRefused::Allocate)?;
        let logs = Bounded::within_limit(bytes_log).ok_or(ExecRefused::OutcomePastBounds)?;
        Ok(Outcome { action: action.key, status, logs, usage: Usage { cpu_ns: u64_at(bytes, 56).ok_or(ExecRefused::CutShort)?, peak_bytes: u64_at(bytes, 64).ok_or(ExecRefused::CutShort)? } })
    }

    /// The outcome as the record the store files it under: of the core's `ActionResult` kind,
    /// keyed by `tool`, the record `sent` makes and its inputs; its bytes this outcome's
    /// encoding, in `alloc`. Filed once its segments are known (the outcome names them, so it is
    /// never in the segment of the records it names).
    pub fn record<'o>(&self, tool: ToolId, sent: &Sent<'_>, alloc: Alloc<'o>) -> Result<(RecordRef, LinearGuard<cap::Vec<u8>, impl FnOnce(cap::Vec<u8>) + 'o>), AllocFailure> {
        let key = <ActionResult as Kind>::key(&ActionInputs { tool, made: sent.made, inputs: &sent.inputs });
        Ok((RecordRef::of(&key), self.encode(alloc)?))
    }
}

/// The records a worker holds: each record's bytes by its reference.
pub type Records<'a> = BTreeMap<RecordRef, &'a [u8], Alloc<'a>>;

/// What a task reads: its action's inputs and nothing else.
pub struct Inputs<'r, 'a> {
    action: Action<'r>,
    records: &'r Records<'a>,
}

impl<'r, 'a> Inputs<'r, 'a> {
    /// `records` must hold every input of `action`; it may hold more, never readable here.
    pub fn new(action: Action<'r>, records: &'r Records<'a>) -> Inputs<'r, 'a> {
        Inputs { action, records }
    }

    pub fn read(&self, asked: RecordRef) -> Result<&'r [u8], NotAnInput> {
        let refused = NotAnInput { asked, action: self.action.made };
        if !self.action.inputs.contains(&asked) {
            return Err(refused);
        }
        self.records.get(&asked).copied().ok_or(refused)
    }
}

/// A denied read is an action outcome. Resource exhaustion stops the batch.
#[derive(Debug)]
pub enum TaskError {
    Denied(NotAnInput),
    Allocate(AllocFailure),
}

/// The worker owns the output even if the task fails partway through it.
pub type Task<'t, 'a> = &'t dyn Fn(&Inputs<'_, 'a>, &mut cap::Vec<u8>, Alloc<'a>) -> Result<(), TaskError>;

#[cfg(any(feature = "sign", test))]
#[derive(Debug)]
pub enum RunError {
    Allocate(AllocFailure),
    Store(StoreError),
}

/// Runs a batch's actions with `task`, each over its own inputs. Each record made is filed under
/// its own kind and key (the action's `made`), all in one segment of the batch's namespace,
/// written by the store's own writer. With the segment it answers an outcome per action, the
/// segment's place left for the caller to fill once it is written. The same code a local run
/// uses. Why not, as the store's writer says it.
///
/// Only under `sign` or a test, as [`crate::segment::make`] it calls.
#[cfg(any(feature = "sign", test))]
pub fn run<'a>(
    batch: &Batch<'_>,
    records: &Records<'a>,
    task: Task<'_, 'a>,
    alloc: Alloc<'a>,
) -> Result<(
    LinearGuard<cap::Vec<u8>, impl FnOnce(cap::Vec<u8>) + 'a>,
    LinearGuard<cap::Vec<Outcome<'a>>, impl FnOnce(cap::Vec<Outcome<'a>>) + 'a>,
), RunError> {
    let mut made = LinearGuard::new(cap::Vec::new(), |v: cap::Vec<(RecordRef, cap::Vec<u8>)>| {
        v.drop_with_fn(alloc, |(_, bytes)| bytes.drop_with(alloc));
    });
    with alloc = alloc {
        made.try_reserve_exact(batch.actions.len()).map_err(RunError::Allocate)?;
    }
    let mut outcomes = buffer(batch.actions.len(), alloc).map_err(RunError::Allocate)?;
    let mut remaining = blaze_keyed::store::SEGMENT_MOST;
    for sent in batch.actions.iter() {
        let inputs = Inputs::new(sent.as_action(), records);
        let mut bytes = buffer(0, alloc).map_err(RunError::Allocate)?;
        let status = match task(&inputs, &mut bytes, alloc) {
            Ok(()) => {
                remaining = remaining.checked_sub(crate::wide(bytes.len()))
                    .ok_or(RunError::Store(StoreError::Other { what: "action outputs exceed one store segment" }))?;
                with alloc = alloc {
                    if let Err(err) = made.try_push((sent.made, LinearGuard::dismiss(bytes))) {
                        err.value.1.drop_with(alloc);
                        return Err(RunError::Allocate(err.why));
                    }
                }
                Status::Made(Bounded::empty(alloc))
            }
            Err(TaskError::Denied(not)) => Status::NotAnInput(not),
            Err(TaskError::Allocate(cause)) => return Err(RunError::Allocate(cause)),
        };
        with alloc = alloc {
            outcomes.try_push(Outcome { action: sent.made.key, status, logs: Bounded::empty(alloc), usage: Usage::default() })
                .map_err(|err| RunError::Allocate(err.why))?;
        }
    }
    // The store's writer still owns its std vector. Copy only the sealed payload.
    let sealed = crate::segment::make(batch.namespace, made.as_slice(), alloc).map_err(RunError::Store)?;
    let mut bytes = buffer(sealed.len(), alloc).map_err(RunError::Allocate)?;
    with alloc = alloc {
        bytes.try_extend_from_slice(&sealed).map_err(RunError::Allocate)?;
    }
    Ok((bytes, outcomes))
}

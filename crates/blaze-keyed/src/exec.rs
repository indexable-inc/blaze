//! Who makes a record: the executor, the driver's second policy type parameter
//! (`Driver<M: Memo, X: Executor>`), static like the memo.
//!
//! A task is an action: a plain value of (kind, key, the records it may read). The task's code is
//! handed only an [`ActionReader`] over those inputs, so it can read nothing else, and the same
//! code runs on a local worker or on a remote one that has only those records. Results are
//! records, filed in the store (remotely: returned as segments, not one object per record).
//!
//! The rule of where an action runs is the driver's, not the executor's
//! ([`crate::driver::stays_local`]): a key task, and every task of a request whose misses are
//! under [`LOCAL_TASKS`], run locally, because a round trip costs more than the task; a cold
//! fan-out goes remote in batches.

#![blaze::sans_io]

use core::{alloc::Allocator, fmt, ops::Deref};

use blaze_ids::ContentId;

use crate::{
    kind::{Key, Kind, Tag},
    pool::Ticket,
    proof::{Holds, Snapshot},
    record,
    store::{Read, SegmentProof, Store, StoreError},
};

/// Under this many tasks a request runs all of them locally: the edit loop never waits on the
/// network.
pub const LOCAL_TASKS: u32 = 64;

/// One record, by kind and key.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct RecordRef {
    pub tag: Tag,
    pub key: ContentId,
}

impl RecordRef {
    pub fn of<K: Kind>(key: &Key<K>) -> RecordRef {
        RecordRef { tag: K::TAG, key: key.id() }
    }
}

/// What to make: the record of `made`, from exactly `inputs` (sorted).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Action<'a> {
    pub made: RecordRef,
    pub inputs: &'a [RecordRef],
}

/// A read outside the action's inputs: refused, naming the record and the action.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct NotAnInput {
    pub asked: RecordRef,
    pub action: RecordRef,
}

impl fmt::Display for NotAnInput {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "the action making kind {} {:?} read kind {} {:?}, which is not one of its inputs",
            self.action.tag.0, self.action.key, self.asked.tag.0, self.asked.key
        )
    }
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub enum ReadError {
    NotAnInput(NotAnInput),
    Store(StoreError),
    /// A proved input the store no longer holds: the action cannot run here.
    Missing(RecordRef),
}

/// The only way a task reads: records named in its action, nothing else, each by its proof.
///
/// The invariants: every byte a task's output depends on came through [`ActionReader::read`] of
/// a record its action names; so the action's key and inputs determine the output, wherever it
/// ran. A read takes the input's [`Holds`] of this snapshot and checks that the record
/// selected within the proved segment has the expected kind, version and key.
pub struct ActionReader<'a, 's, S: Store> {
    store: &'a S,
    action: Action<'a>,
    snap: Snapshot<'s>,
}

impl<'a, 's, S: Store> ActionReader<'a, 's, S> {
    pub fn new(store: &'a S, action: Action<'a>, snap: Snapshot<'s>) -> ActionReader<'a, 's, S> {
        ActionReader { store, action, snap }
    }

    pub fn action(&self) -> Action<'a> {
        self.action
    }

    pub fn snapshot(&self) -> Snapshot<'s> {
        self.snap
    }

    pub fn read<K: Kind, A: Allocator>(&self, input: &Holds<'s, K>, frame: A) -> Result<S::Held<A>, ReadError> {
        let key = input.key();
        let asked = RecordRef::of(&key);
        if self.action.inputs.binary_search(&asked).is_err() {
            return Err(ReadError::NotAnInput(NotAnInput { asked, action: self.action.made }));
        }
        let read = self.store.read(&key, frame).map_err(ReadError::Store)?;
        let read = read.ok_or(ReadError::Missing(asked))?;
        input_bytes(input, read)
    }
}

// A verified segment can contain many records. Bind the index result to
// the action's proved input before exposing any of its bytes.
fn input_bytes<K: Kind, V: SegmentProof, H: Deref<Target = [u8]>>(input: &Holds<'_, K>, read: Read<V, H>) -> Result<H, ReadError> {
    record::open(&read.bytes, &input.key()).map_err(|error| {
        use record::RecordError;
        let (at, what) = match error {
            RecordError::Format(error) => crate::format_location(error),
            RecordError::Kind { .. } => (0, "action input kind mismatch"),
            RecordError::Version { .. } => (0, "action input version mismatch"),
            RecordError::Key { .. } => (0, "action input key mismatch"),
            RecordError::Address { .. } => (0, "action input address mismatch"),
            RecordError::Unsorted { .. } => (0, "action input rows out of order"),
            RecordError::Malformed { what, .. } => (0, what),
        };
        ReadError::Store(StoreError::Layout { segment: read.from.segment(), what, at })
    })?;
    Ok(read.bytes)
}

#[cfg(test)]
#[test]
fn a_verified_segment_cannot_substitute_another_action_input() {
    use crate::{kind::Body, proof, store::InProcess};
    use blaze_format::Aligned;
    use alloc::alloc::Global;

    let key = Key::<Body>::from_id(ContentId([1; 32]));
    let other = Key::<Body>::from_id(ContentId([2; 32]));
    let bytes = Aligned::copy_from(&record::write_traced(&key, &[], &[], b"input", Global));
    let wrong = Aligned::copy_from(&record::write_traced(&other, &[], &[], b"other", Global));
    proof::scope(|snap| {
        let input = proof::hit(snap, key, &bytes).unwrap().holds();
        let read = Read { bytes: &wrong[..], from: InProcess };
        assert!(matches!(
            input_bytes(&input, read),
            Err(ReadError::Store(StoreError::Layout { what: "action input key mismatch", .. }))
        ));
    });
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub enum ExecError {
    /// The remote service refused or failed, by name.
    Remote { what: &'static str, status: u32 },
}

/// Who runs actions: a policy. Static: the driver is monomorphized per executor, and nothing is
/// checked per action but the driver's own placement rule. The host submits local actions to its
/// [`crate::pool::Pool`] and remote ones through [`RemoteService`].
pub trait Executor {
    const NAME: &'static str;
    /// Whether actions may leave the machine: false folds every placement branch away.
    const REMOTE: bool;

    /// Actions that may be in flight at once.
    fn capacity(&self) -> u32;
}

/// The local pool: actions run on this machine's workers.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Local {
    pub workers: u32,
}

impl Executor for Local {
    const NAME: &'static str = "local";
    const REMOTE: bool = false;

    fn capacity(&self) -> u32 {
        self.workers.max(1)
    }
}

/// What a remote execution service implements: it runs the same task code hermetically, from
/// the action's inputs only, files the results in the shared store under its namespace, and
/// answers with the segments that hold them.
pub trait RemoteService: Executor {
    /// Sends a batch of actions in one round trip.
    fn send(&self, batch: &[(Ticket, Action<'_>)]) -> Result<(), ExecError>;
}

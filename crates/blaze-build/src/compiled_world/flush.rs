//! Sealing queues a dense address. The producer keeps borrowing phase columns while
//! the driver encodes one immutable shard per step. Only the final sync grants durability.

use core::alloc::Allocator;

use blaze_ids::ContentId;

use super::dense::{CrateIdx, DenseShardId, DenseShardWorld, InsertError, LocalItemIdx, ShardPhase};
use super::{WorldFormatError, WorldResult};

/// Each sealed shard gets one submission attempt, even if another write fails.
#[must_use = "drain the queue through AsyncShardFlusher::finish_and_sync"]
pub struct ShardFlushQueue<A: Allocator + Copy> {
    pending: Vec<DenseShardId, A>,
    head: usize,
    len: usize,
    limit: usize,
}

impl<A: Allocator + Copy> ShardFlushQueue<A> {
    fn new_in(limit: usize, alloc: A) -> WorldResult<Self> {
        if limit == 0 {
            return Err(WorldFormatError::Invalid("zero flush queue capacity"));
        }
        if limit > isize::MAX as usize / core::mem::size_of::<DenseShardId>() {
            return Err(WorldFormatError::Overflow("flush queue capacity"));
        }
        Ok(Self { pending: Vec::with_capacity_in(limit, alloc), limit, head: 0, len: 0 })
    }

    // The initialized prefix grows only on the first lap. After that each
    // enqueue reuses a retired slot without moving any other queued shard.
    fn enqueue(&mut self, id: DenseShardId) {
        let tail = (self.head + self.len) % self.limit;
        if tail == self.pending.len() {
            self.pending.push(id);
        } else {
            self.pending[tail] = id;
        }
        self.len += 1;
    }

    fn retire(&mut self) {
        self.head = (self.head + 1) % self.limit;
        self.len -= 1;
    }

    pub fn len(&self) -> usize {
        self.len
    }

    pub fn is_empty(&self) -> bool {
        self.len == 0
    }

    pub fn is_full(&self) -> bool {
        self.len() == self.limit
    }
}

/// One build's borrowed phase outputs and authenticated mounts, indexed in the same space.
#[must_use = "pass the world to AsyncShardFlusher and finish_and_sync its sealed shards"]
pub struct InRamShardWorld<'a, A: Allocator + Copy> {
    dense: DenseShardWorld<'a, A>,
    queue: ShardFlushQueue<A>,
}

impl<'a, A: Allocator + Copy> InRamShardWorld<'a, A> {
    /// Each entry in `counts` is the number of local items in one crate.
    pub fn new_in(counts: &[u32], capacity: usize, alloc: A) -> WorldResult<Self> {
        let queue = ShardFlushQueue::new_in(capacity, alloc)?;
        let dense = DenseShardWorld::new_in(counts, alloc)?;
        Ok(Self { dense, queue })
    }

    pub fn queue(&self) -> &ShardFlushQueue<A> {
        &self.queue
    }

    pub fn mount(&mut self, id: DenseShardId, expected: ContentId, bytes: &'a [u8]) -> WorldResult<()> {
        self.dense.mount(id, expected, bytes)
    }

    /// A full queue blocks only the final phase slot of a shard. On `Full` the slot
    /// is still vacant, so the producer can advance the flusher and retry the same input.
    pub fn insert(
        &mut self,
        krate: CrateIdx,
        item: LocalItemIdx,
        phase: ShardPhase,
        bytes: &'a [u8],
    ) -> Result<(), InsertError> {
        if let Some(id) = self.dense.insert(krate, item, phase, bytes, self.queue.is_full())? {
            self.queue.enqueue(id);
        }
        Ok(())
    }

    pub fn heads_by_idx(&self, krate: CrateIdx, item: LocalItemIdx) -> Option<&'a [u8]> {
        self.dense.get(krate, item, ShardPhase::Heads)
    }

    pub fn bodies_by_idx(&self, krate: CrateIdx, item: LocalItemIdx) -> Option<&'a [u8]> {
        self.dense.get(krate, item, ShardPhase::Bodies)
    }

    pub fn lower_by_idx(&self, krate: CrateIdx, item: LocalItemIdx) -> Option<&'a [u8]> {
        self.dense.get(krate, item, ShardPhase::Lower)
    }

    pub fn code_by_idx(&self, krate: CrateIdx, item: LocalItemIdx) -> Option<&'a [u8]> {
        self.dense.get(krate, item, ShardPhase::Code)
    }

    fn submit<S: ShardPersistSink>(&mut self, sink: &mut S) -> Result<bool, FlushError<S::Error>> {
        if self.queue.is_empty() {
            return Ok(false);
        }
        let id = self.queue.pending[self.queue.head];
        // Retire once. An error can mean a partial write, so never retry it.
        self.queue.retire();
        let (digest, bytes) = self.dense.encode(id).map_err(|error| FlushError::Format(id, error))?;
        sink.write(id, digest, &bytes).map_err(|error| FlushError::Write(id, error))?;
        Ok(true)
    }
}

/// A write must consume the whole frame before returning or retain its own copy.
/// Each id is independent. After a failure, accept or explicitly reject later
/// submissions. Sync waits for all earlier writes and reports deferred failures.
/// Only the caller of a successful finish may publish the resulting shard set.
pub trait ShardPersistSink {
    type Error;

    fn write(&mut self, id: DenseShardId, digest: ContentId, bytes: &[u8]) -> Result<(), Self::Error>;
    fn sync(&mut self) -> Result<(), Self::Error>;
}

#[derive(Debug, Eq, PartialEq)]
pub enum FlushError<E> {
    Format(DenseShardId, WorldFormatError),
    Write(DenseShardId, E),
    Sync(E),
    Incomplete(usize),
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct FlushSummary {
    /// Shards written and synced in this build. Unchanged mounts are excluded.
    pub shards: usize,
}

/// Drive a step between completions, or hand the driver to a scoped writer.
/// The first failure closes the producer. Only the final barrier can drain the rest.
#[must_use = "finish_and_sync must succeed before publishing the build"]
pub struct AsyncShardFlusher<'a, A: Allocator + Copy, S: ShardPersistSink> {
    world: InRamShardWorld<'a, A>,
    sink: S,
    failure: Option<FlushError<S::Error>>,
    written: usize,
}

impl<'a, A: Allocator + Copy, S: ShardPersistSink> AsyncShardFlusher<'a, A, S> {
    pub fn new(world: InRamShardWorld<'a, A>, sink: S) -> Self {
        Self { world, sink, failure: None, written: 0 }
    }

    pub fn world(&self) -> &InRamShardWorld<'a, A> {
        &self.world
    }

    pub fn mount(&mut self, id: DenseShardId, expected: ContentId, bytes: &'a [u8]) -> WorldResult<()> {
        if self.failure.is_some() {
            return Err(WorldFormatError::Invalid("mount after flush failure"));
        }
        self.world.mount(id, expected, bytes)
    }

    pub fn insert(
        &mut self,
        krate: CrateIdx,
        item: LocalItemIdx,
        phase: ShardPhase,
        bytes: &'a [u8],
    ) -> Result<(), InsertError> {
        if self.failure.is_some() {
            return Err(InsertError::Failed);
        }
        self.world.insert(krate, item, phase, bytes)
    }

    /// Returns false when idle. A failed step is replayed by every later step
    /// and by the consuming barrier, without retrying a possibly partial write.
    pub fn step(&mut self) -> Result<bool, &FlushError<S::Error>> {
        if self.failure.is_none() {
            match self.world.submit(&mut self.sink) {
                Ok(wrote) => {
                    self.written += usize::from(wrote);
                    return Ok(wrote);
                }
                Err(error) => self.failure = Some(error),
            }
        }
        Err(self.failure.as_ref().expect("failed submission retained"))
    }

    /// Drain all accepted work and sync once, including after a failed step.
    /// Errors are in submission order, followed by sync and completeness errors.
    /// The success path allocates no error storage.
    pub fn finish_and_sync(mut self) -> Result<FlushSummary, Vec<FlushError<S::Error>, A>> {
        let mut errors = Vec::new_in(*self.world.queue.pending.allocator());
        if let Some(error) = self.failure {
            errors.push(error);
        }
        loop {
            match self.world.submit(&mut self.sink) {
                Ok(true) => self.written += 1,
                Ok(false) => break,
                Err(error) => errors.push(error),
            }
        }
        if let Err(error) = self.sink.sync() {
            errors.push(FlushError::Sync(error));
        }
        let unfinished = self.world.dense.unfinished();
        if unfinished != 0 {
            errors.push(FlushError::Incomplete(unfinished));
        }
        if !errors.is_empty() {
            return Err(errors);
        }
        Ok(FlushSummary { shards: self.written })
    }
}

//! Sealing queues a dense address. The producer keeps borrowing phase columns while
//! the driver encodes one immutable shard per step. Only the final sync grants durability.

use alloc::vec::Vec;
use core::alloc::Allocator;

use blaze_ids::ContentId;
use blaze_own::{DropWith, Erased};
use blaze_own::cap::VecDeque;

use super::dense::{CrateIdx, DenseShardId, DenseShardWorld, InsertError, LocalItemIdx, ShardPhase};
use super::{WorldFormatError, WorldResult};

/// Each sealed shard gets one submission attempt, even if another write fails.
#[must_use = "drain the queue through AsyncShardFlusher::finish_and_sync"]
pub struct ShardFlushQueue<A: Allocator + Copy> {
    alloc: Erased<A>,
    pending: VecDeque<DenseShardId>,
    limit: usize,
}

impl<A: Allocator + Copy> Drop for ShardFlushQueue<A> {
    fn drop(&mut self) {
        blaze_own::replace_linear(&mut self.pending, VecDeque::new()).drop_with(self.alloc.handle());
    }
}

impl<A: Allocator + Copy> ShardFlushQueue<A> {
    fn new_in(limit: usize, alloc: A) -> WorldResult<Self> {
        if limit == 0 {
            return Err(WorldFormatError::Invalid("zero flush queue capacity"));
        }
        let alloc = Erased::new(alloc);
        let pending = with alloc = alloc.handle() { VecDeque::try_with_capacity(limit) }
            .map_err(WorldFormatError::Allocation)?;
        Ok(Self { alloc, pending, limit })
    }

    pub fn len(&self) -> usize {
        self.pending.len()
    }

    pub fn is_empty(&self) -> bool {
        self.pending.is_empty()
    }

    pub fn is_full(&self) -> bool {
        self.len() == self.limit
    }
}

/// One build's borrowed phase outputs and authenticated mounts, indexed in the same space.
#[must_use = "pass the world to AsyncShardFlusher and finish_and_sync its sealed shards"]
pub struct InRamShardWorld<'a, A: Allocator + Copy> {
    dense: DenseShardWorld<'a>,
    queue: ShardFlushQueue<A>,
}

impl<A: Allocator + Copy> Drop for InRamShardWorld<'_, A> {
    fn drop(&mut self) {
        self.dense.release(self.queue.alloc.handle());
    }
}

impl<'a, A: Allocator + Copy> InRamShardWorld<'a, A> {
    /// Each entry in `counts` is the number of local items in one crate.
    pub fn new_in(counts: &[u32], capacity: usize, alloc: A) -> WorldResult<Self> {
        let queue = ShardFlushQueue::new_in(capacity, alloc)?;
        let dense = with alloc = queue.alloc.handle() { DenseShardWorld::new(counts) }?;
        Ok(Self { dense, queue })
    }

    pub fn queue(&self) -> &ShardFlushQueue<A> {
        &self.queue
    }

    pub fn mount(&mut self, id: DenseShardId, expected: ContentId, bytes: &'a [u8]) -> WorldResult<()> {
        with alloc = self.queue.alloc.handle() { self.dense.mount(id, expected, bytes) }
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
        with alloc = self.queue.alloc.handle() {
            if let Some(id) = self.dense.insert(krate, item, phase, bytes, self.queue.is_full())? {
                // The queue reserves its full limit before any slot can be sealed.
                self.queue.pending.push_back(id);
            }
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
        // Retire once. An error can mean a partial write, so never retry it.
        let Some(id) = self.queue.pending.pop_front() else {
            return Ok(false);
        };
        let scratch = self.queue.alloc.handle();
        let mut bytes = crate::guarded::scratch(blaze_own::cap::Vec::new(), scratch);
        let digest = with alloc = scratch { self.dense.encode(id, &mut bytes) }
            .map_err(|error| FlushError::Format(id, error))?;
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
        match &mut self.failure {
            Some(error) => Err(error),
            slot @ None => match self.world.submit(&mut self.sink) {
                Ok(wrote) => {
                    self.written += usize::from(wrote);
                    Ok(wrote)
                }
                Err(error) => Err(slot.insert(error)),
            },
        }
    }

    /// Drain all accepted work and sync once, including after a failed step.
    /// Errors are in submission order, followed by sync and completeness errors.
    /// The success path allocates no error storage.
    pub fn finish_and_sync(mut self) -> Result<FlushSummary, Vec<FlushError<S::Error>, A>> {
        let mut errors = Vec::new_in(*self.world.queue.alloc.inner());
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

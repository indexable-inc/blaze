//! Copy-on-write scene transaction stack ([`ModelTx`]) over immutable [`Part`] slices.
//!
//! Because [`blaze_cad_field::Graph`] is hash-consed and append-only, every [`Solid`] `NodeId`
//! created before a checkpoint remains valid forever after rollback or undo. [`ModelTx`] stores
//! compact packed snapshots of `Model::parts()` and `Model::features()` in zero-stored-allocator
//! [`CompactVec`] buffers grown and released with the same [`Alloc`] capability.

#![blaze::sans_io]

use blaze_own::{Alloc, DropWith, cap::CompactVec};
use core::ops::Range;

use crate::{Model, ModelError, Part, PartFeature};

/// Identifier of a saved checkpoint in a [`ModelTx`] stack.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct CheckpointId(pub u32);

#[derive(Clone, Copy, PartialEq, Eq)]
struct CheckpointSpan {
    id: CheckpointId,
    parts_end: u32,
    features_end: u32,
}

#[cfg(all(target_pointer_width = "64", not(mblaze)))]
const _: () = assert!(core::mem::size_of::<CheckpointSpan>() == 12);

impl CheckpointSpan {
    // Both pools are contiguous and rollback and undo only remove suffixes.
    fn pool_range(stack: &[Self], index: usize, end: impl Fn(&Self) -> u32) -> Option<Range<usize>> {
        let (before, rest) = stack.split_at_checked(index)?;
        let Ok(start) = usize::try_from(before.last().map_or(0, &end)) else { return None };
        let Ok(stop) = usize::try_from(end(rest.first()?)) else { return None };
        Some(start..stop)
    }
}

/// Zero-stored-allocator copy-on-write scene transaction stack over immutable [`Part`] slices.
///
/// Use the same allocator for checkpoint creation and teardown.
/// - [`ModelTx::checkpoint`] captures the current immutable `parts` and `features` slices.
/// - [`ModelTx::rollback`] restores a specific [`CheckpointId`] and discards newer checkpoints.
/// - [`ModelTx::undo`] pops the latest checkpoint and restores the model to it.
/// - [`ModelTx::free`] (or [`DropWith`]) releases the backing buffers through the active allocator.
#[blaze::linear]
pub struct ModelTx {
    parts_pool: CompactVec<Part>,
    features_pool: CompactVec<PartFeature>,
    checkpoints: CompactVec<CheckpointSpan>,
    most_checkpoints: u32,
    next_id: Option<u32>,
}

impl ModelTx {
    /// Creates an empty transaction stack bounded to at most `most_checkpoints` saved snapshots
    /// (zero allocations at construction).
    pub const fn new(most_checkpoints: u32) -> ModelTx {
        ModelTx {
            parts_pool: CompactVec::new(),
            features_pool: CompactVec::new(),
            checkpoints: CompactVec::new(),
            most_checkpoints,
            next_id: Some(0),
        }
    }

    /// Number of active checkpoints on the stack.
    pub fn depth(&self) -> u32 {
        // CompactVec stores its length in a u32.
        u32::try_from(self.checkpoints.len()).unwrap_or(u32::MAX)
    }

    /// Whether no checkpoints are currently saved.
    pub fn is_empty(&self) -> bool {
        self.checkpoints.is_empty()
    }

    /// Captures an immutable snapshot of `model`'s parts and features onto the transaction stack.
    pub fn checkpoint(&mut self, model: &Model<'_>) -> Result<CheckpointId, ModelError>
    using alloc: Alloc<'_> {
        if self.depth() >= self.most_checkpoints {
            return Err(ModelError::TooManyParts { most: self.most_checkpoints });
        }
        // A removed checkpoint id must never refer to a different snapshot after another push.
        let id = CheckpointId(self.next_id.ok_or(ModelError::Argument {
            function: "ModelTx::checkpoint",
            arg: "checkpoint id",
            accepted: "an unused u32 checkpoint id",
        })?);
        let parts = model.parts();
        let features = model.features();

        let prev_parts_len = self.parts_pool.len();
        let prev_feat_len = self.features_pool.len();
        let parts_start = u32::try_from(prev_parts_len)
            .map_err(crate::out_of_range(ModelError::Alloc { what: "tx parts pool" }))?;
        let parts_len = u32::try_from(parts.len())
            .map_err(crate::out_of_range(ModelError::Alloc { what: "tx parts snapshot" }))?;
        let features_start = u32::try_from(prev_feat_len)
            .map_err(crate::out_of_range(ModelError::Alloc { what: "tx features pool" }))?;
        let features_len = u32::try_from(features.len())
            .map_err(crate::out_of_range(ModelError::Alloc { what: "tx features snapshot" }))?;
        let parts_end = parts_start.checked_add(parts_len).ok_or(ModelError::Alloc { what: "tx parts pool" })?;
        let features_end = features_start.checked_add(features_len).ok_or(ModelError::Alloc { what: "tx features pool" })?;

        if let Err(cause) = self.parts_pool.try_extend_from_slice(parts) {
            self.parts_pool.truncate(prev_parts_len);
            return Err(ModelError::Allocation { what: "tx parts snapshot", cause });
        }
        if let Err(cause) = self.features_pool.try_extend_from_slice(features) {
            self.parts_pool.truncate(prev_parts_len);
            self.features_pool.truncate(prev_feat_len);
            return Err(ModelError::Allocation { what: "tx features snapshot", cause });
        }
        let span = CheckpointSpan { id, parts_end, features_end };
        if let Err(cause) = self.checkpoints.try_push(span) {
            self.parts_pool.truncate(prev_parts_len);
            self.features_pool.truncate(prev_feat_len);
            return Err(ModelError::Allocation { what: "tx checkpoint stack", cause: cause.why });
        }
        self.next_id = id.0.checked_add(1);
        Ok(id)
    }

    /// Returns the immutable `&[Part]` slice captured at `id`, if `id` is still live.
    pub fn snapshot_parts(&self, id: CheckpointId) -> Option<&[Part]> {
        let stack = self.checkpoints.as_slice();
        let idx = match stack.binary_search_by_key(&id, |span| span.id) {
            Ok(at) => at,
            Err(_) => return None,
        };
        let parts = CheckpointSpan::pool_range(stack, idx, |span| span.parts_end)?;
        self.parts_pool.as_slice().get(parts)
    }

    fn restore(
        &self,
        model: &mut Model<'_>,
        index: usize,
        function: &'static str,
        arg: &'static str,
    ) -> Result<(Range<usize>, Range<usize>), ModelError> {
        let invalid = || ModelError::Argument { function, arg, accepted: "a valid checkpoint slice" };
        let stack = self.checkpoints.as_slice();
        let parts = CheckpointSpan::pool_range(stack, index, |span| span.parts_end).ok_or_else(invalid)?;
        let features = CheckpointSpan::pool_range(stack, index, |span| span.features_end).ok_or_else(invalid)?;
        model.restore_snapshot(
            self.parts_pool.as_slice().get(parts.clone()).ok_or_else(invalid)?,
            self.features_pool.as_slice().get(features.clone()).ok_or_else(invalid)?,
        )?;
        Ok((parts, features))
    }

    /// Restores `model` to checkpoint `id` and discards any checkpoints created after `id`
    /// (keeping `id` on top of the stack so it can be rolled back to again).
    pub fn rollback(&mut self, model: &mut Model<'_>, id: CheckpointId) -> Result<(), ModelError> {
        let stack = self.checkpoints.as_slice();
        let invalid = ModelError::Argument {
            function: "ModelTx::rollback",
            arg: "id",
            accepted: "a live CheckpointId",
        };
        let Ok(idx) = stack.binary_search_by_key(&id, |span| span.id) else { return Err(invalid) };
        let (parts, features) = self.restore(model, idx, "ModelTx::rollback", "id")?;

        // Truncate strictly newer checkpoints while keeping `id` intact.
        self.checkpoints.truncate(idx + 1);
        self.parts_pool.truncate(parts.end);
        self.features_pool.truncate(features.end);
        Ok(())
    }

    /// Pops the most recent checkpoint from the stack and restores `model` to it.
    ///
    /// Returns `Ok(true)` if a checkpoint was popped and restored, or `Ok(false)` if empty.
    pub fn undo(&mut self, model: &mut Model<'_>) -> Result<bool, ModelError> {
        let Some(idx) = self.checkpoints.len().checked_sub(1) else {
            return Ok(false);
        };
        let (parts, features) = self.restore(model, idx, "ModelTx::undo", "top")?;

        self.checkpoints.truncate(idx);
        self.parts_pool.truncate(parts.start);
        self.features_pool.truncate(features.start);
        Ok(true)
    }

    /// Releases all transaction snapshot buffers through `alloc`.
    #[blaze::consumes]
    pub fn free(self) using alloc: Alloc<'_> {
        self.checkpoints.free();
        self.features_pool.free();
        self.parts_pool.free();
    }
}

impl<'a> DropWith<Alloc<'a>> for ModelTx {
    fn drop_with(self, alloc: Alloc<'a>) {
        with alloc = alloc { self.free() }
    }
}

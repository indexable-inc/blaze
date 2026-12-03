//! Copy-on-write scene transaction stack ([`ModelTx`]) over immutable [`Part`] slices.
//!
//! Because [`blaze_cad_field::Graph`] is hash-consed and append-only, every [`Solid`] `NodeId`
//! created before a checkpoint remains valid forever after rollback or undo. [`ModelTx`] stores
//! compact packed snapshots of `Model::parts()` and `Model::features()` in zero-stored-allocator
//! [`UnmanagedVec`] buffers tied to a [`BrandedAlloc`] (rule 11, zero `stored_alloc_adts`).

#![blaze::sans_io]

use core::alloc::Allocator;

use blaze_own::{BrandedAlloc, DropWith, UnmanagedVec};

use crate::{Model, ModelError, Part, PartFeature};

/// Identifier of a saved checkpoint in a [`ModelTx`] stack.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct CheckpointId(pub u32);

#[derive(Clone, Copy, PartialEq, Eq)]
struct CheckpointSpan {
    parts_start: u32,
    parts_len: u32,
    features_start: u32,
    features_len: u32,
}

/// Zero-stored-allocator copy-on-write scene transaction stack over immutable [`Part`] slices.
///
/// Use inside `blaze_own::with_brand` with a `&BrandedAlloc<'id, A>`:
/// - [`ModelTx::checkpoint`] captures the current immutable `parts` and `features` slices.
/// - [`ModelTx::rollback`] restores a specific [`CheckpointId`] and discards newer checkpoints.
/// - [`ModelTx::undo`] pops the latest checkpoint and restores the model to it.
/// - [`ModelTx::free`] (or [`DropWith`]) releases the backing buffers through the branded allocator.
#[blaze::linear]
pub struct ModelTx<'id> {
    parts_pool: UnmanagedVec<'id, Part>,
    features_pool: UnmanagedVec<'id, PartFeature>,
    checkpoints: UnmanagedVec<'id, CheckpointSpan>,
    most_checkpoints: u32,
}

impl<'id> ModelTx<'id> {
    /// Creates an empty transaction stack bounded to at most `most_checkpoints` saved snapshots
    /// (zero allocations at construction).
    pub const fn new(most_checkpoints: u32) -> ModelTx<'id> {
        ModelTx {
            parts_pool: UnmanagedVec::new(),
            features_pool: UnmanagedVec::new(),
            checkpoints: UnmanagedVec::new(),
            most_checkpoints,
        }
    }

    /// Number of active checkpoints on the stack.
    pub fn depth(&self) -> u32 {
        u32::try_from(self.checkpoints.len()).unwrap_or(u32::MAX)
    }

    /// Whether no checkpoints are currently saved.
    pub fn is_empty(&self) -> bool {
        self.checkpoints.is_empty()
    }

    /// Captures an immutable snapshot of `model`'s parts and features onto the transaction stack.
    pub fn checkpoint<A: Allocator>(
        &mut self,
        model: &Model<'_>,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<CheckpointId, ModelError> {
        let cur_depth = self.depth();
        if cur_depth >= self.most_checkpoints {
            return Err(ModelError::TooManyParts { most: self.most_checkpoints });
        }
        let parts = model.parts();
        let features = model.features();

        let parts_start = u32::try_from(self.parts_pool.len())
            .map_err(|_| ModelError::Alloc { what: "tx parts pool" })?;
        let parts_len = u32::try_from(parts.len())
            .map_err(|_| ModelError::Alloc { what: "tx parts snapshot" })?;
        let features_start = u32::try_from(self.features_pool.len())
            .map_err(|_| ModelError::Alloc { what: "tx features pool" })?;
        let features_len = u32::try_from(features.len())
            .map_err(|_| ModelError::Alloc { what: "tx features snapshot" })?;

        let prev_parts_len = self.parts_pool.len();
        let prev_feat_len = self.features_pool.len();

        if self.parts_pool.try_extend_from_slice(alloc, parts).is_err() {
            self.parts_pool.truncate(prev_parts_len);
            return Err(ModelError::Alloc { what: "tx parts snapshot" });
        }
        if self.features_pool.try_extend_from_slice(alloc, features).is_err() {
            self.parts_pool.truncate(prev_parts_len);
            self.features_pool.truncate(prev_feat_len);
            return Err(ModelError::Alloc { what: "tx features snapshot" });
        }
        let span = CheckpointSpan { parts_start, parts_len, features_start, features_len };
        if self.checkpoints.try_push(alloc, span).is_err() {
            self.parts_pool.truncate(prev_parts_len);
            self.features_pool.truncate(prev_feat_len);
            return Err(ModelError::Alloc { what: "tx checkpoint stack" });
        }
        Ok(CheckpointId(cur_depth))
    }

    /// Returns the immutable `&[Part]` slice captured at `id`, if `id` is still live.
    pub fn snapshot_parts(&self, id: CheckpointId) -> Option<&[Part]> {
        let idx = usize::try_from(id.0).ok()?;
        let span = self.checkpoints.as_slice().get(idx)?;
        let start = usize::try_from(span.parts_start).ok()?;
        let len = usize::try_from(span.parts_len).ok()?;
        let end = start.checked_add(len)?;
        self.parts_pool.as_slice().get(start..end)
    }

    fn snapshot_features(&self, id: CheckpointId) -> Option<&[PartFeature]> {
        let idx = usize::try_from(id.0).ok()?;
        let span = self.checkpoints.as_slice().get(idx)?;
        let start = usize::try_from(span.features_start).ok()?;
        let len = usize::try_from(span.features_len).ok()?;
        let end = start.checked_add(len)?;
        self.features_pool.as_slice().get(start..end)
    }

    /// Restores `model` to checkpoint `id` and discards any checkpoints created after `id`
    /// (keeping `id` on top of the stack so it can be rolled back to again).
    pub fn rollback(&mut self, model: &mut Model<'_>, id: CheckpointId) -> Result<(), ModelError> {
        let idx = usize::try_from(id.0).map_err(|_| ModelError::Argument {
            function: "ModelTx::rollback",
            arg: "id",
            accepted: "a live CheckpointId",
        })?;
        let Some(&span) = self.checkpoints.as_slice().get(idx) else {
            return Err(ModelError::Argument {
                function: "ModelTx::rollback",
                arg: "id",
                accepted: "a live CheckpointId",
            });
        };
        let parts = self.snapshot_parts(id).ok_or(ModelError::Argument {
            function: "ModelTx::rollback",
            arg: "id",
            accepted: "a valid checkpoint slice",
        })?;
        let features = self.snapshot_features(id).ok_or(ModelError::Argument {
            function: "ModelTx::rollback",
            arg: "id",
            accepted: "a valid checkpoint slice",
        })?;

        model.restore_snapshot(parts, features)?;

        // Truncate strictly newer checkpoints while keeping `id` intact.
        let keep_parts = usize::try_from(span.parts_start)
            .unwrap_or(0)
            .saturating_add(usize::try_from(span.parts_len).unwrap_or(0));
        let keep_feats = usize::try_from(span.features_start)
            .unwrap_or(0)
            .saturating_add(usize::try_from(span.features_len).unwrap_or(0));
        self.checkpoints.truncate(idx + 1);
        self.parts_pool.truncate(keep_parts);
        self.features_pool.truncate(keep_feats);
        Ok(())
    }

    /// Pops the most recent checkpoint from the stack and restores `model` to it.
    ///
    /// Returns `Ok(true)` if a checkpoint was popped and restored, or `Ok(false)` if empty.
    pub fn undo(&mut self, model: &mut Model<'_>) -> Result<bool, ModelError> {
        let len = self.checkpoints.len();
        if len == 0 {
            return Ok(false);
        }
        let top_idx = len - 1;
        let top_id = CheckpointId(u32::try_from(top_idx).unwrap_or(0));
        let Some(&span) = self.checkpoints.as_slice().get(top_idx) else {
            return Ok(false);
        };
        let parts = self.snapshot_parts(top_id).ok_or(ModelError::Argument {
            function: "ModelTx::undo",
            arg: "top",
            accepted: "a valid checkpoint slice",
        })?;
        let features = self.snapshot_features(top_id).ok_or(ModelError::Argument {
            function: "ModelTx::undo",
            arg: "top",
            accepted: "a valid checkpoint slice",
        })?;

        model.restore_snapshot(parts, features)?;

        let prev_parts = usize::try_from(span.parts_start).unwrap_or(0);
        let prev_feats = usize::try_from(span.features_start).unwrap_or(0);
        self.checkpoints.truncate(top_idx);
        self.parts_pool.truncate(prev_parts);
        self.features_pool.truncate(prev_feats);
        Ok(true)
    }

    /// Releases all transaction snapshot buffers through `alloc`.
    #[blaze::consumes]
    pub fn free<A: Allocator>(self, alloc: &BrandedAlloc<'id, A>) {
        self.checkpoints.free(alloc);
        self.features_pool.free(alloc);
        self.parts_pool.free(alloc);
    }
}

impl<'id, A: Allocator> DropWith<&BrandedAlloc<'id, A>> for ModelTx<'id> {
    fn drop_with(self, alloc: &BrandedAlloc<'id, A>) {
        self.free(alloc);
    }
}

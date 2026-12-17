//! Commit one complete Names/Heads partition. The answer must retain clean frames too,
//! including empty slots, so the next edit can reopen the same partition.

use blaze_build::compiled_world::{
    EnqueueError, ShardId, ShardItem, ShardSet, ShardSetBuilder,
};
use blaze_own::Alloc;
use crate::guarded::Scratch;
use blaze_typeck::ItemKey;

use crate::CliError;

/// `updated` includes standing rows. An omitted item is a deletion. Keep the original
/// partition even when a small edit crosses a cold-build sizing boundary.
pub(super) fn build<'a>(
    old: &[&[u8]],
    updated: &[(ItemKey, u128, &[u8])],
    alloc: Alloc<'a>,
    mut enqueue: impl FnMut(ShardId, &[u8]) -> Result<(), CliError>,
) -> Result<ShardSet<Alloc<'a>>, CliError> {
    if old.is_empty() {
        let mut builder = ShardSetBuilder::new_in(alloc);
        for &(key, hash, payload) in updated {
            builder.push_item(key, hash, payload);
        }
        let set = builder.finish().map_err(|error| super::EngineCheckError::Shard { what: "cannot build the initial Names/Heads shard partition", error })?;
        // The builder emits every slot in order, including empty ones.
        for shard in set.shards() {
            enqueue(ShardId(shard.view().header().shard_index), shard.as_bytes())?;
        }
        return Ok(set);
    }
    let mut set = ShardSet::from_existing_shards_in(old, alloc)
        .map_err(|error| super::EngineCheckError::Shard { what: "invalid standing Names/Heads shard partition", error })?;
    let hashes = with alloc = alloc {
        let mut hashes = Scratch::with_capacity(updated.len());
        hashes.extend_from_iter(updated.iter().map(|&(key, hash, _)| (key, hash)));
        hashes
    };
    let plan = set.manifest().diff(&hashes)
        .map_err(|error| super::EngineCheckError::Shard { what: "cannot compare Names/Heads shard manifests", error })?;
    let upserts = with alloc = alloc {
        let mut upserts = Scratch::with_capacity(plan.added_items.len() + plan.changed_items.len());
        for &(key, content_hash, payload) in updated {
            if plan.changed_items.binary_search(&key).is_ok() || plan.added_items.binary_search(&key).is_ok() {
                upserts.push(ShardItem { key, content_hash, payload });
            }
        }
        upserts
    };
    set.apply_delta(&plan, &upserts)
        .map_err(|error| super::EngineCheckError::Shard { what: "cannot apply the Names/Heads shard delta", error })?;
    set.enqueue_dirty(&plan, enqueue).map_err(|error| match error {
        EnqueueError::InvalidShard(_) => CliError::Text { what: "invalid Names/Heads shard publication order" },
        EnqueueError::Sink(error) => error,
    })?;
    Ok(set)
}

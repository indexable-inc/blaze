//! A worker owns its slab and its backlog across maker epochs. Only sealed,
//! independently owned records leave the worker on the completion channel.

use blaze_build::compiled_world::CompiledWorldView;
use blaze_build::l1_tile::L1TileArena;
use blaze_ladder::front2::program::WorldBridge;
use blaze_ladder::front2::source::NamesSource;
use blaze_own::{Alloc, FixedVec};
use blaze_scope::items_record::{ItemPrefix, ItemReadError};
use blaze_scope::resolve::At;

use super::{
    CompileRequest, EntryBuffer, ItemKey, Make, Maker, NamesRecords, Order, PoolGrant, RecordsProgram,
    RecvError, RowKind, RunError, SharedLazyFront, Typing, WalkError, WalkInbox, WorldImage,
};

const CLUSTER_MAX: usize = 16;
pub(super) type Batch<J> = FixedVec<J, CLUSTER_MAX>;

#[derive(Clone, Copy, Eq, Ord, PartialEq, PartialOrd)]
struct Location {
    module: Option<u128>,
    file: u32,
    start: u32,
    ordinal: u32,
}

// Only consult immutable resident columns. Reading a missing names record
// speculatively can charge its failure to the current function.
fn location<Image>(view: &CompiledWorldView<'_, Image>, key: ItemKey) -> Option<Location> {
    let id = view.lookup_item(key)?;
    let row = view.outline(id)?;
    Some(Location {
        module: view.name(id).map(|name| u128::from(name.module_id)),
        file: row.file_id,
        start: row.span_start,
        ordinal: id.0,
    })
}

#[derive(Debug)]
pub(super) enum TileError {
    Receive(RecvError),
    Identity(usize, ItemReadError),
    Ordinal(usize),
    EmptyBatch,
    BatchCapacity,
    InvalidPermutation,
}

impl core::fmt::Display for TileError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            Self::Receive(why) => write!(f, "tile receive failed: {why:?}"),
            Self::Identity(index, why) => write!(f, "invalid tile item identity at row {index}: {why:?}"),
            Self::Ordinal(index) => write!(f, "tile item row {index} exceeds u32"),
            Self::EmptyBatch => f.write_str("empty tile batch after receiving a job"),
            Self::BatchCapacity => f.write_str("tile batch exceeded its capacity"),
            Self::InvalidPermutation => f.write_str("invalid tile batch permutation"),
        }
    }
}

// A run without a world still has the owner and language crates' item
// columns. identity_at reads their declaration order without asking for
// current source text, expanding macros or adding observations to a body.
fn declaration(names: NamesRecords<'_>, item: ItemKey) -> Result<Option<Location>, TileError> {
    if names.records.incoherent_crates().is_none() {
        return Ok(None);
    }
    let prefix = item.0.to_be_bytes();
    let Some(krate) = blaze_ladder::front2::program::lazy::key_crate(names.records, item) else { return Ok(None) };
    if !names.lang_crates.contains(&krate) {
        return Ok(None);
    }
    let Some(record) = names.records.items_record(krate) else { return Ok(None) };
    let ItemPrefix::One(index) = record.find_item_prefix(&prefix) else { return Ok(None) };
    let Some(row) = record.identity_at(index).map_err(|why| TileError::Identity(index, why))? else { return Ok(None) };
    let file = match row.at {
        Some(At::File(file)) => file,
        Some(At::Expansion(_)) | None => u32::MAX,
    };
    Ok(Some(Location {
        module: Some(blaze_ladder::front2::keys::checker_of(row.module).0),
        file,
        start: row.outline.0,
        ordinal: u32::try_from(index).map_err(|_| TileError::Ordinal(index))?,
    }))
}

fn locality(world: Option<&WorldImage<'_>>, names: NamesRecords<'_>, item: ItemKey) -> Result<Option<Location>, TileError> {
    let home = match world {
        Some(WorldImage::Framed(view)) => location(view, item),
        Some(WorldImage::Live(view)) => location(view, item),
        None => None,
    };
    match home {
        Some(row) => Ok(Some(row)),
        None => declaration(names, item),
    }
}

/// Keep instances of an item together within its module. Order the small
/// keys first, then permute the much larger requests in place. Pop from the
/// end, retaining FIFO order among equal items. Unknown rows stay in
/// dispatch order within their crate.
fn cluster<J>(batch: &mut Batch<J>, locality: impl Fn(&J) -> Result<(ItemKey, Option<Location>), TileError>) -> Result<(), TileError> {
    if batch.len() < 2 {
        return Ok(());
    }
    let mut keys = Batch::new();
    for (index, job) in batch.as_slice().iter().enumerate() {
        let (item, location) = locality(job)?;
        let key = (item.0 >> 64, location, index);
        keys.push(key).map_err(|_| TileError::BatchCapacity)?;
    }
    // keys[target].2 is the source index of the job wanted at target.
    let keys = keys.as_mut_slice();
    keys.sort_unstable_by(|a, b| b.cmp(a));
    let rows = batch.as_mut_slice();
    for target in 0..keys.len() {
        let mut at = target;
        loop {
            let key = keys.get_mut(at).ok_or(TileError::InvalidPermutation)?;
            let source = core::mem::replace(&mut key.2, at);
            if source == target {
                break;
            }
            if source == at || source >= rows.len() || at >= rows.len() {
                return Err(TileError::InvalidPermutation);
            }
            rows.swap(at, source);
            at = source;
        }
    }
    Ok(())
}

impl<G, B> WalkInbox<'_, G, B> {
    /// Block only for the first job. A soft epoch boundary passes None and
    /// can take an already-buffered job without waiting for another dispatch.
    pub(super) fn next_tile_job(
        &mut self,
        wait: Option<&bstd::cx::Cx>,
        world: Option<&WorldImage<'_>>,
        names: NamesRecords<'_>,
    ) -> Result<CompileRequest<G>, TileError> {
        if self.batch.is_empty() {
            let first = match wait {
                Some(cx) => self.jobs.recv(cx),
                None => self.jobs.try_recv(),
            }.map_err(TileError::Receive)?;
            self.batch.push(first).map_err(|_| TileError::BatchCapacity)?;
            while !self.batch.is_full() {
                let Ok(job) = self.jobs.try_recv() else { break };
                self.batch.push(job).map_err(|_| TileError::BatchCapacity)?;
            }
            cluster(&mut self.batch, |job| {
                let item = job.order.tabled;
                Ok((item, locality(world, names, item)?))
            })?;
        }
        let job = self.batch.pop().ok_or(TileError::EmptyBatch)?;
        Ok(self.accept(job))
    }

    /// Only extend a soft epoch through jobs already in this bounded batch.
    pub(super) fn continues_cluster(
        &self, current: ItemKey, world: Option<&WorldImage<'_>>, names: NamesRecords<'_>,
    ) -> Result<bool, TileError> {
        let Some(next) = self.batch.as_slice().last() else { return Ok(false) };
        let next = next.order.tabled;
        if current.0 >> 64 != next.0 >> 64 {
            return Ok(false);
        }
        let Some(id) = locality(world, names, current)?.and_then(|row| row.module) else { return Ok(false) };
        Ok(locality(world, names, next)?.and_then(|row| row.module) == Some(id))
    }

    // Called after selecting the current job, including on epoch carry and
    // retry. Do not dequeue the successor or open any records on its behalf.
    pub(super) fn prefetch_next(&self, world: Option<&WorldBridge<'_>>, shared: &SharedLazyFront) {
        let Some(next) = self.batch.as_slice().last() else { return };
        let key = next.order.tabled;
        if let Some(world) = world {
            if let Some(view) = world.fn_emit_view(key) {
                probe(view.air_bytes);
                if !view.body_bytes.is_empty() {
                    probe(view.body_bytes);
                    return;
                }
            } else if let Some(body) = world.checked_bytes(key).filter(|bytes| !bytes.is_empty()) {
                // A checked function need not have AIR yet.
                probe(body);
                return;
            }
            if let Some(head) = world.head_bytes(key) {
                probe(head);
            }
        }
        shared.prefetch_checked(key);
    }
}

// Read actual bytes from at most two cache lines worth of payload.
fn probe(bytes: &[u8]) {
    for line in bytes.chunks(64).take(2) {
        if let Some(&byte) = line.first() {
            core::hint::black_box(byte);
        }
    }
}

/// Preserve Order::make's digest handoff and sealed proof. The instance path
/// borrows the tile only through lowering, emission and record sealing.
pub(super) fn make<'n, G, T: Typing<RecordsProgram<'n>>>(
    tile: &L1TileArena,
    order: Order,
    maker: &mut Maker<'n, PoolGrant<G>, T>,
    grant: &PoolGrant<G>,
    name: &[u8],
    entry: &mut EntryBuffer<'_>,
) -> Result<(), WalkError<RunError>> {
    match order.kind {
        RowKind::Instance => {
            maker.set_checked_body_digest(order.checked_body_digest);
            maker.make_instance_in(grant, order.tabled, name, entry, Alloc::of(tile))
                .map_err(|why| WalkError::Make { tabled: order.tabled, why })
        }
        RowKind::Static | RowKind::ThreadLocal => order.make(maker, grant, name, entry),
    }
}

#[cfg(test)]
mod tests {
    use super::{Batch, CLUSTER_MAX, ItemKey, cluster, location};

    use blaze_build::compiled_world::{CompiledWorldBuilder, NameRow, OutlineRow};

    #[test]
    fn drains_each_crate_module_in_source_order_once() {
        let mut builder = CompiledWorldBuilder::new_in(blaze_own::testing::heap().alloc());
        let mut jobs = Batch::new();
        for ticket in 0..CLUSTER_MAX {
            let krate = bstd::int::Cast::<usize, u128>::widen(ticket % 2);
            let module = u32::try_from(ticket / 2 % 2).expect("cluster index");
            let item = ItemKey((krate << 64) | bstd::int::Cast::<usize, u128>::widen(ticket));
            // Both the item key and the insertion ordinal oppose source order.
            let id = builder.push_outline(OutlineRow {
                item_key: item.0,
                parent_item: u32::MAX,
                file_id: u32::try_from(ticket / 8).expect("cluster index"),
                span_start: u32::try_from(CLUSTER_MAX - ticket).expect("cluster index"),
                span_len: 1,
                ..Default::default()
            }).expect("outline");
            builder.push_name(NameRow { item_id: id.0, module_id: module, ..Default::default() })
                .expect("module");
            jobs.push((item, ticket)).expect("within cap");
        }
        let view = builder.view().expect("valid live world");
        cluster(&mut jobs, |&(item, _)| Ok((item, location(&view, item)))).expect("cluster");
        for expected in [4, 0, 12, 8, 6, 2, 14, 10, 5, 1, 13, 9, 7, 3, 15, 11] {
            assert_eq!(jobs.pop().expect("missing ticket").1, expected);
        }
        assert!(jobs.is_empty());
    }

    #[test]
    fn full_cluster_keeps_equal_instances_fifo_and_rejects_excess() {
        assert!((16..=32).contains(&CLUSTER_MAX));
        let mut jobs = Batch::new();
        for ticket in 0..CLUSTER_MAX {
            jobs.push(ticket).expect("within cap");
        }
        assert!(jobs.push(CLUSTER_MAX).is_err());
        cluster(&mut jobs, |_| Ok((ItemKey(7), None))).expect("cluster");
        for expected in 0..CLUSTER_MAX {
            assert_eq!(jobs.pop(), Some(expected));
        }
        assert!(jobs.is_empty());
    }
}

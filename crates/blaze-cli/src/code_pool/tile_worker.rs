//! A worker owns its slab and its backlog across maker epochs. Only sealed,
//! independently owned records leave the worker on the completion channel.

use blaze_build::compiled_world::CompiledWorldView;
use blaze_build::l1_tile::L1TileArena;
use blaze_ladder::front2::program::WorldBridge;
use blaze_ladder::front2::source::NamesSource;
use blaze_own::{Alloc, FixedVec};
use blaze_scope::items_record::ItemPrefix;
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

// A run without a world still has the owner and language crates' item
// columns. identity_at reads their declaration order without asking for
// current source text, expanding macros or adding observations to a body.
fn declaration(names: NamesRecords<'_>, item: ItemKey) -> Option<Location> {
    names.records.incoherent_crates()?;
    let prefix = item.0.to_be_bytes();
    let krate = blaze_ladder::front2::program::lazy::key_crate(names.records, item)?;
    if !names.lang_crates.contains(&krate) {
        return None;
    }
    let record = names.records.items_record(krate)?;
    let ItemPrefix::One(index) = record.find_item_prefix(&prefix) else { return None };
    let row = record.identity_at(index).expect("invalid verified tile item identity")?;
    let file = match row.at {
        Some(At::File(file)) => file,
        Some(At::Expansion(_)) | None => u32::MAX,
    };
    Some(Location {
        module: Some(blaze_ladder::front2::keys::checker_of(row.module).0),
        file,
        start: row.outline.0,
        ordinal: u32::try_from(index).expect("item column exceeds u32"),
    })
}

fn locality(world: Option<&WorldImage<'_>>, names: NamesRecords<'_>, item: ItemKey) -> Option<Location> {
    let home = match world {
        Some(WorldImage::Framed(view)) => location(view, item),
        Some(WorldImage::Live(view)) => location(view, item),
        None => None,
    };
    home.or_else(|| declaration(names, item))
}

/// Keep instances of an item together within its module. Order the small
/// keys first, then permute the much larger requests in place. Pop from the
/// end, retaining FIFO order among equal items. Unknown rows stay in
/// dispatch order within their crate.
fn cluster<J>(batch: &mut Batch<J>, locality: impl Fn(&J) -> (ItemKey, Option<Location>)) {
    if batch.len() < 2 {
        return;
    }
    let mut keys = Batch::new();
    for (index, job) in batch.as_slice().iter().enumerate() {
        let (item, location) = locality(job);
        let key = (item.0 >> 64, location, index);
        assert!(keys.push(key).is_ok());
    }
    // keys[target].2 is the source index of the job wanted at target.
    let keys = keys.as_mut_slice();
    keys.sort_unstable_by(|a, b| b.cmp(a));
    let rows = batch.as_mut_slice();
    for target in 0..keys.len() {
        let mut at = target;
        while keys[at].2 != target {
            let source = keys[at].2;
            rows.swap(at, source);
            keys[at].2 = at;
            at = source;
        }
        keys[at].2 = at;
    }
}

impl<G, B> WalkInbox<'_, G, B> {
    /// Block only for the first job. A soft epoch boundary passes None and
    /// can take an already-buffered job without waiting for another dispatch.
    pub(super) fn next_tile_job(
        &mut self,
        wait: Option<&bstd::cx::Cx>,
        world: Option<&WorldImage<'_>>,
        names: NamesRecords<'_>,
    ) -> Result<CompileRequest<G>, RecvError> {
        if self.batch.is_empty() {
            let first = match wait {
                Some(cx) => self.jobs.recv(cx)?,
                None => self.jobs.try_recv()?,
            };
            assert!(self.batch.push(first).is_ok());
            while !self.batch.is_full() {
                let Ok(job) = self.jobs.try_recv() else { break };
                assert!(self.batch.push(job).is_ok());
            }
            cluster(&mut self.batch, |job| {
                let item = job.order.tabled;
                (item, locality(world, names, item))
            });
        }
        let job = self.batch.pop().expect("batch contains the first request");
        Ok(self.accept(job))
    }

    /// Only extend a soft epoch through jobs already in this bounded batch.
    pub(super) fn continues_cluster(
        &self, current: ItemKey, world: Option<&WorldImage<'_>>, names: NamesRecords<'_>,
    ) -> bool {
        let Some(next) = self.batch.as_slice().last() else { return false };
        let next = next.order.tabled;
        if current.0 >> 64 != next.0 >> 64 {
            return false;
        }
        let module = |item| locality(world, names, item).and_then(|row| row.module);
        module(current).is_some_and(|id| module(next) == Some(id))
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
        core::hint::black_box(line[0]);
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
    use super::*;

    use blaze_build::compiled_world::{CompiledWorldBuilder, NameRow, OutlineRow};

    #[test]
    fn drains_each_crate_module_in_source_order_once() {
        let mut builder = CompiledWorldBuilder::new_in(blaze_own::testing::heap().alloc());
        let mut jobs = Batch::new();
        for ticket in 0..CLUSTER_MAX {
            let krate = (ticket % 2) as u128;
            let module = (ticket / 2 % 2) as u32;
            let item = ItemKey((krate << 64) | ticket as u128);
            // Both the item key and the insertion ordinal oppose source order.
            let id = builder.push_outline(OutlineRow {
                item_key: item.0,
                parent_item: u32::MAX,
                file_id: (ticket / 8) as u32,
                span_start: (CLUSTER_MAX - ticket) as u32,
                span_len: 1,
                ..Default::default()
            }).expect("outline");
            builder.push_name(NameRow { item_id: id.0, module_id: module, ..Default::default() })
                .expect("module");
            jobs.push((item, ticket)).expect("within cap");
        }
        let view = builder.view().expect("valid live world");
        cluster(&mut jobs, |&(item, _)| (item, location(&view, item)));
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
        cluster(&mut jobs, |_| (ItemKey(7), None));
        for expected in 0..CLUSTER_MAX {
            assert_eq!(jobs.pop(), Some(expected));
        }
        assert!(jobs.is_empty());
    }
}

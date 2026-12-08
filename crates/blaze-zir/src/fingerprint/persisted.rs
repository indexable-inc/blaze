//! Cutoff observations over checked, persisted declaration rows.

use blaze_own::{Alloc, DropWith, cap::Vec};
use blaze_surface::FileItemsView;

use super::{CutoffRow, EarlyCutoffStats, ItemIdentityKey, join_cutoff};
use crate::{ItemIdx, file_items::file_chain};

/// Compare declarations by their persisted, span-free chain identity and digests.
pub fn verify_file_items_cutoff(
    old: FileItemsView<'_>,
    new: FileItemsView<'_>,
) -> EarlyCutoffStats using alloc: Alloc<'_> {
    let mut before = cutoff_rows(old);
    let mut after = cutoff_rows(new);
    let mut stats = EarlyCutoffStats::default();
    join_cutoff(&mut before, &mut after, |decision| stats.record(decision.verdict));
    after.drop_with(alloc);
    before.drop_with(alloc);
    stats
}

fn cutoff_rows(file: FileItemsView<'_>) -> Vec<CutoffRow> using alloc: Alloc<'_> {
    let mut rows = Vec::with_capacity(file.len());
    for (index, entry) in file.items().enumerate() {
        let index = index as u32;
        rows.push(CutoffRow {
            identity: ItemIdentityKey(file_chain(file, entry).0),
            idx: ItemIdx(index),
            sig: entry.signature_hash.0,
            body: entry.hash.0,
        });
    }
    rows
}

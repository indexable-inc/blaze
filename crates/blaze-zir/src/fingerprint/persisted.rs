//! Cutoff observations over checked, persisted declaration rows.

use blaze_own::{Alloc, cap::Vec};
use blaze_surface::FileItemsView;

use super::{CutoffRow, EarlyCutoffStats, ItemIdentityKey, join_cutoff};
use crate::scratch::{Guarded, guard};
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
    stats
}

fn cutoff_rows<'a>(file: FileItemsView<'_>) -> Guarded<'a, Vec<CutoffRow>> using alloc: Alloc<'a> {
    let mut rows = guard(Vec::<CutoffRow>::with_capacity(file.len()), alloc);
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

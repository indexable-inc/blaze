//! Project the CLI's outline into the file facts used by listing records.

use blaze_ids::ContentId;

pub(crate) use blaze_cli_records::engine_listing_record::{
    Check, CrateFacts, FileFacts, Head, JoinKey, Joined, ListingRefused, PartKey, PlacedCall,
    PlacedHead, Rows, VERSION, bytes_digest, call_row, directory_digest, encode_join, encode_part,
    join, join_key, name_part, open_join, open_part, part_key, rows_digest,
};
pub(crate) use crate::guarded::dedup_sorted_by_key;

/// Use the entire outline source when no readable outline is available.
pub(crate) fn entries_of(one: &crate::engine_tasks::Outlined<'_>) -> ContentId {
    let view = match &one.made {
        Ok(record) => match record.file_items() {
            Ok(Ok(items)) => Some((items, crate::engine_tasks::surface_of(record))),
            Ok(Err(_)) | Err(_) => None,
        },
        Err(_) => None,
    };
    blaze_cli_records::engine_listing_record::entries_of(one.edition, one.outline_source, view)
}

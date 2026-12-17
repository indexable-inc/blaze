//! Answer rows still serve two readers that ask only for the constructor trailer
//! (run IDs) and the named semantic dependency parts (unused dependencies). Keep
//! one listed record per distinct trailer in a shard. Its source names the shard
//! carrying the actual frozen runs. A change of constructor coverage must never
//! make a sibling task appear to own those constructors.

use blaze_drive::{Key, Kind, Name, Part};
use blaze_drive::record::{Listed, write_listed};
use blaze_ids::ContentId;
use blaze_own::Alloc;
use blaze_run::guarded::GuardedVec;
use bstd::cx::Cx;

use crate::CliError;
use crate::store::Store;

pub(crate) fn record_key(bytes: &[u8]) -> Key {
    Key(ContentId::of("blaze-cli head shard constructor facts", bytes))
}

pub(super) fn publish(
    cx: &Cx,
    store: &mut dyn Store<'_>,
    shard: Key,
    rows: &[(Name, &[u8], Option<Part>)],
    alloc: Alloc<'_>,
    mut filed: impl FnMut(Name, Key),
) -> Result<u32, CliError> {
    let mut entries = GuardedVec::with_capacity_in(rows.len(), alloc);
    for &(name, payload, part) in rows {
        // A signature held by no unit has no record. Every listed record must
        // have a trailer, even when it has no runs (engine_run_answer::facts_of).
        let (runs, facts) = crate::engine_seeds::runs_from(payload).map_err(|what| CliError::Text { what })?;
        crate::engine_body_facts::read(facts).map_err(|_| CliError::Text {
            what: "a head shard contains malformed constructor facts (engine_check/groups.rs)",
        })?;
        let trailer = payload.get(runs.len()..).ok_or_else(|| CliError::Text { what: "invalid head shard run length" })?;
        entries.push((trailer, name, part));
    }
    entries.sort_unstable_by_key(|&(trailer, name, _)| (trailer, name));
    let mut parts = GuardedVec::new_in(alloc);
    let mut count = 0u32;
    for group in crate::adjacent_runs(entries.as_slice(), |a, b| a.0 == b.0) {
        let trailer = group.first().ok_or_else(|| CliError::Text { what: "empty head shard group" })?.0;
        parts.clear();
        parts.extend(group.iter().filter_map(|entry| entry.2));
        let listed = Listed { parts: &parts, paths: &[], findings: &[] };
        let name = Name::new(Kind::Signature, shard.0);
        let encoded = write_listed(name, shard.0, shard.0, &[], &listed, trailer, alloc);
        let record = encoded.try_as_slice().map_err(CliError::RecordEncode)?;
        let key = record_key(record);
        store.put(cx, key, record)?;
        count = count.saturating_add(1);
        for &(_, member, _) in group {
            filed(member, key);
        }
    }
    Ok(count)
}

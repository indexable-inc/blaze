//! Strict JSON representation of the bootstrap tag index.

use blaze_own::Alloc;

use super::{BOOTSTRAP_TAGS_SCHEMA, BootstrapProvenance, BootstrapTagError, Index, TaggedBootstrapBin};
use crate::bin_shelf::Json;
#[cfg(unix)]
use crate::bin_shelf::{json_encode, json_number, json_object, json_text};

fn text(value: &Json<'_>, field: &str) -> Result<String, BootstrapTagError> {
    value.get(field).and_then(Json::as_str).map(String::from)
        .ok_or_else(|| BootstrapTagError::InvalidIndex(format!("expected string field {field}")))
}

fn nullable_text(value: &Json<'_>, field: &str) -> Result<Option<String>, BootstrapTagError> {
    if value.get(field).is_some_and(Json::is_null) {
        return Ok(None);
    }
    text(value, field).map(Some)
}

// The parser rejects duplicate keys. Reading all required fields and checking
// the count prevents silently dropping unknown fields on the next publication.
fn check_fields(value: &Json<'_>, name: &str, count: usize) -> Result<(), BootstrapTagError> {
    if value.as_map().is_some_and(|map| map.len() == count) {
        return Ok(());
    }
    Err(BootstrapTagError::InvalidIndex(format!("expected {count} fields in {name}")))
}

fn decode_entry(value: &Json<'_>) -> Result<TaggedBootstrapBin, BootstrapTagError> {
    let source = value.get("provenance")
        .ok_or_else(|| BootstrapTagError::InvalidIndex(String::from("missing provenance")))?;
    let provenance = match source.get("kind").and_then(Json::as_str) {
        Some("from_scratch") => {
            check_fields(source, "from_scratch", 1)?;
            BootstrapProvenance::FromScratch
        }
        Some("from_prior") => {
            check_fields(source, "from_prior", 2)?;
            BootstrapProvenance::FromPrior { parent_digest: text(source, "parent_digest")? }
        }
        Some(kind) => return Err(BootstrapTagError::InvalidIndex(format!("unknown provenance kind {kind}"))),
        None => return Err(BootstrapTagError::InvalidIndex(String::from("expected string provenance.kind"))),
    };
    let entry = TaggedBootstrapBin {
        version: text(value, "version")?,
        git_commit: text(value, "git_commit")?,
        git_commit_short: text(value, "git_commit_short")?,
        tree_digest: text(value, "tree_digest")?,
        binary_digest: text(value, "binary_digest")?,
        launcher_digest: nullable_text(value, "launcher_digest")?,
        fact_shim_digest: nullable_text(value, "fact_shim_digest")?,
        target_triple: text(value, "target_triple")?,
        provenance,
        published_at_epoch_s: value.get("published_at_epoch_s").and_then(Json::as_u64)
            .ok_or_else(|| BootstrapTagError::InvalidIndex(String::from("expected u64 published_at_epoch_s")))?,
    };
    check_fields(value, "entry", 10)?;
    entry.validate().map_err(|error| BootstrapTagError::InvalidIndex(error.to_string()))?;
    Ok(entry)
}

pub(super) fn decode(bytes: &[u8], alloc: Alloc<'_>) -> Result<Index, BootstrapTagError> {
    if bytes.is_empty() {
        return Err(BootstrapTagError::InvalidIndex("empty index.json".into()));
    }
    let root = bstd::json::read_in(bytes, bstd::json::Limits::SHIPPED, alloc)
        .map_err(|error| BootstrapTagError::Json(error.to_string()))?;
    if root.get("schema").and_then(Json::as_str) != Some(BOOTSTRAP_TAGS_SCHEMA) {
        return Err(BootstrapTagError::InvalidIndex(String::from("missing or unsupported schema")));
    }
    let latest = nullable_text(&root, "latest")?;
    let rows = root.get("entries").and_then(Json::as_list)
        .ok_or_else(|| BootstrapTagError::InvalidIndex(String::from("expected entries array")))?;
    check_fields(&root, "index", 3)?;
    let mut entries = Vec::new();
    for row in rows {
        entries.push(decode_entry(row)?);
    }
    Ok(Index { latest, entries })
}

#[cfg(unix)]
fn encode_entry<'a>(entry: &TaggedBootstrapBin, alloc: Alloc<'a>) -> Json<'a> {
    let provenance = match &entry.provenance {
        BootstrapProvenance::FromScratch => json_object([
            ("kind", json_text("from_scratch", alloc)),
        ], alloc),
        BootstrapProvenance::FromPrior { parent_digest } => json_object([
            ("kind", json_text("from_prior", alloc)),
            ("parent_digest", json_text(parent_digest, alloc)),
        ], alloc),
    };
    json_object([
        ("version", json_text(&entry.version, alloc)),
        ("git_commit", json_text(&entry.git_commit, alloc)),
        ("git_commit_short", json_text(&entry.git_commit_short, alloc)),
        ("tree_digest", json_text(&entry.tree_digest, alloc)),
        ("binary_digest", json_text(&entry.binary_digest, alloc)),
        ("launcher_digest", entry.launcher_digest.as_deref().map_or(Json::Null, |s| json_text(s, alloc))),
        ("fact_shim_digest", entry.fact_shim_digest.as_deref().map_or(Json::Null, |s| json_text(s, alloc))),
        ("target_triple", json_text(&entry.target_triple, alloc)),
        ("provenance", provenance),
        ("published_at_epoch_s", json_number(entry.published_at_epoch_s)),
    ], alloc)
}

#[cfg(unix)]
pub(super) fn encode<'a>(
    index: &Index,
    alloc: Alloc<'a>,
) -> Result<blaze_own::String<Alloc<'a>>, BootstrapTagError> {
    let mut rows = blaze_own::Vec::try_with_capacity_in(index.entries.len(), alloc)
        .map_err(|_| BootstrapTagError::Json(String::from("bootstrap entries exceeded the command frame")))?;
    rows.extend(index.entries.iter().map(|entry| encode_entry(entry, alloc)));
    let root = json_object([
        ("schema", json_text(BOOTSTRAP_TAGS_SCHEMA, alloc)),
        ("latest", index.latest.as_deref().map_or(Json::Null, |s| json_text(s, alloc))),
        ("entries", Json::List(rows)),
    ], alloc);
    json_encode(&root, alloc).map_err(|error| BootstrapTagError::Json(error.to_string()))
}

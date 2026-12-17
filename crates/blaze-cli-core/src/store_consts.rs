//! Store layout and commit threshold shared by CLI drivers.

use blaze_cas::plain::PlaceName;

/// The process heap backs the store arena and all scratch lists.
pub type StoreAlloc = blaze_own::Alloc<'static>;

/// Home-relative directory containing all store formats and legacy files.
pub const STORE_ROOT: &str = blaze_paths::home::names::STORE;

/// The current store lives under the format name owned by blaze-cas.
//
// Keep the exact array length so no const slice split is needed on Stage 0.
pub const STORE_DIR: &str = match core::str::from_utf8(&STORE_DIR_BYTES) {
    Ok(it) => it,
    Err(_) => "",
};
const _: () = assert!(STORE_DIR.len() == STORE_DIR_BYTES.len());

const STORE_DIR_LEN: usize = STORE_ROOT.len() + 1 + PlaceName::THIS.as_str().len();
const STORE_DIR_BYTES: [u8; STORE_DIR_LEN] = {
    let (root, leaf) = (STORE_ROOT.as_bytes(), PlaceName::THIS.as_str().as_bytes());
    assert!(STORE_DIR_LEN <= 64, "a store's place is short");
    let mut bytes = [0u8; STORE_DIR_LEN];
    let mut i = 0;
    while i < root.len() {
        bytes[i] = root[i];
        i += 1;
    }
    bytes[i] = b'/';
    let mut j = 0;
    while j < leaf.len() {
        bytes[i + 1 + j] = leaf[j];
        j += 1;
    }
    bytes
};

/// Past this many uncommitted bytes in the arena, a put stages the previous payloads first.
/// 32 MiB bounds the transient `Arena + lay_out` spike to ~64 MiB on large cold builds
/// while incremental edits (a few KB to a few MB) still commit once after the answer.
pub const COMMIT_BYTES: u64 = 32 << 20;

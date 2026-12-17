//! The digests a spawn request and answer hold, one home (rule 30): a file's bytes, a served
//! tree, a folder that exists, a lent variable's value. The proc-macro route
//! (blaze-proc-macro/src/spawn_route.rs) wrote the first two as crate-private helpers; the
//! sandbox's answer (blaze-hvbox's job.rs) must give the very same digests for the very same
//! bytes, so both take them from here and the proc-macro copies go (wiring
//! hvbox-digests-1.md says how).
//!
//! No allocation but the scratch the caller passes; no host.

use blaze_ids::ContentId;
use blaze_own::Alloc;
use blaze_own::cap::Vec;

/// The domain of a file's digest (`Input::File`, `present`, `Seen::Read`).
pub const FILE_DOMAIN: &str = "blaze v2 spawn file 1";
/// The domain of a tree's digest (`Input::Tree`).
pub const TREE_DOMAIN: &str = "blaze v2 spawn tree 1";
/// The domain of a `Seen::Read` of a folder (opened, not listed: only that it exists).
pub const DIR_DOMAIN: &str = "blaze v2 spawn dir 1";
/// The domain of a `Seen::Read` of a lent variable (`env:<NAME>`).
pub const ENV_DOMAIN: &str = "blaze v2 spawn env 1";

/// A file's digest.
pub fn file_digest(bytes: &[u8]) -> ContentId {
    ContentId::of(FILE_DOMAIN, bytes)
}

/// The digest a `Seen::Read` of a folder carries: one value, since what an open of a folder
/// learns is only that it is one (its names are a `Seen::List`).
pub fn dir_digest() -> ContentId {
    ContentId::of(DIR_DOMAIN, b"")
}

/// A lent variable's digest: its value's bytes.
pub fn env_digest(value: &[u8]) -> ContentId {
    ContentId::of(ENV_DOMAIN, value)
}

/// A lent variable's locally keyed digest under a 32-byte per-install secret (BLAKE3 `KEYED_HASH`
/// mode, issue #1623) so local store digests resist offline rainbow-table guessing of secret
/// environment variable values.
pub fn env_digest_keyed(secret: &[u8; 32], value: &[u8]) -> ContentId {
    ContentId::keyed_of(secret, ENV_DOMAIN, value)
}

/// Why a tree digest was not made.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TreeError {
    /// The files were not strictly sorted by path: the one at `at` is not after the one before.
    Unsorted { at: usize },
    /// A path longer than `u32::MAX` bytes (`at`).
    PathTooLong { at: usize },
    /// The scratch allocator had no room.
    NoRoom(blaze_own::AllocFailure),
}

/// A tree's digest, the coarse proof covering every file under it: for each file in path
/// order, its path's length (u32, little-endian), its path (relative to the tree) and its bytes'
/// [`file_digest`]. The bytes are the proc-macro route's, so one tree has one digest whoever
/// computes it. `files` must be strictly sorted by path (refused, never sorted here);
/// `scratch` is cleared and holds the encoding.
pub fn tree_digest<'f, I>(files: I, scratch: &mut Vec<u8>) -> Result<ContentId, TreeError>
using alloc: Alloc<'_>
where
    I: IntoIterator<Item = (&'f [u8], &'f [u8])>,
{
    scratch.clear();
    let mut prev: Option<&[u8]> = None;
    for (at, (path, bytes)) in files.into_iter().enumerate() {
        if prev.is_some_and(|p| p >= path) {
            return Err(TreeError::Unsorted { at });
        }
        prev = Some(path);
        let Ok(len) = u32::try_from(path.len()) else { return Err(TreeError::PathTooLong { at }) };
        scratch.try_extend_from_slice(&len.to_le_bytes()).map_err(TreeError::NoRoom)?;
        scratch.try_extend_from_slice(path).map_err(TreeError::NoRoom)?;
        scratch.try_extend_from_slice(&file_digest(bytes).0).map_err(TreeError::NoRoom)?;
    }
    Ok(ContentId::of(TREE_DOMAIN, scratch.as_slice()))
}

#[cfg(test)]
mod tests {
    use blaze_own::{DropWith, LinearGuard};

    use super::*;

    /// The proc-macro route's bytes, written out by hand: a refactor that changes the encoding
    /// changes every key, and this test names it.
    #[test]
    fn tree_digest_is_the_proc_macro_routes_encoding() {
        let alloc = blaze_own::testing::heap().alloc();
        let mut scratch = LinearGuard::new(Vec::new(), |v| v.drop_with(alloc));
        let files: [(&[u8], &[u8]); 2] = [(b"a.rs", b"fn a() {}"), (b"src/b.rs", b"")];
        let got = with alloc = alloc { tree_digest(files, &mut scratch) }.unwrap();
        let mut want = LinearGuard::new(Vec::new(), |v| v.drop_with(alloc));
        with alloc = alloc {
            for (path, bytes) in files {
                let len = u32::try_from(path.len()).expect("fixture path length fits in u32");
                want.extend_from_slice(&len.to_le_bytes());
                want.extend_from_slice(path);
                want.extend_from_slice(&ContentId::of("blaze v2 spawn file 1", bytes).0);
            }
        }
        assert_eq!(got, ContentId::of("blaze v2 spawn tree 1", want.as_slice()));
    }

    #[test]
    fn an_unsorted_tree_is_refused() {
        let alloc = blaze_own::testing::heap().alloc();
        let mut scratch = LinearGuard::new(Vec::new(), |v| v.drop_with(alloc));
        let files: [(&[u8], &[u8]); 2] = [(b"b", b""), (b"a", b"")];
        let result = with alloc = alloc { tree_digest(files, &mut scratch) };
        assert_eq!(result, Err(TreeError::Unsorted { at: 1 }));
    }

    #[test]
    fn env_digest_keyed_depends_on_install_secret_and_value() {
        let secret_a = [0x11u8; 32];
        let secret_b = [0x22u8; 32];
        assert_eq!(env_digest_keyed(&secret_a, b"tok-123"), env_digest_keyed(&secret_a, b"tok-123"));
        assert_ne!(env_digest_keyed(&secret_a, b"tok-123"), env_digest_keyed(&secret_b, b"tok-123"));
        assert_ne!(env_digest_keyed(&secret_a, b"tok-123"), env_digest_keyed(&secret_a, b"tok-456"));
        assert_ne!(env_digest_keyed(&secret_a, b"tok-123"), env_digest(b"tok-123"));
    }
}

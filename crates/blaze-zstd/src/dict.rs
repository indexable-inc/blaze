//! Pre-hashed RFC 8878 §5 raw-content dictionary for compressing many small related records
//! (such as Rust source files or columnar records) without re-hashing the dictionary per frame.

use core::alloc::Allocator;

use blaze_own::{
    Erased, LZ77_DEF_BUCKETS, LZ77_FAST_HASH_SIZE, LinearGuard, cap::Vec, lz77_preload_default,
    lz77_preload_fast, replace_linear,
};

use crate::ZstdError;

/// Maximum raw-content dictionary size (128 KiB, well within both fast 512 KiB and default 2 MiB
/// LZ77 windows).
pub const MAX_DICT_BYTES: usize = 128 * 1024;

/// A pre-hashed RFC 8878 raw-content dictionary.
///
/// Built once from representative bytes (e.g. concatenated Rust source idioms or a pack's
/// embedded dictionary) and reused across arbitrarily many [`crate::ZstdEncoder::compress_with_dict_into`]
/// calls: each frame copies the pre-hashed LZ77 table in one `memcpy` and matches directly into
/// the dictionary prefix.
pub struct ZstdDict<A: Allocator + Copy> {
    alloc: A,
    bytes: Vec<u8>,
    fast_table: Vec<u32>,
    default_table: Vec<u64>,
}

impl<A: Allocator + Copy> Drop for ZstdDict<A> {
    #[blaze::consumes]
    fn drop(&mut self) {
        let alloc = &self.alloc;
        let _default = LinearGuard::new(replace_linear(&mut self.default_table, Vec::new()), |v| {
            v.drop_with_fn(alloc, drop)
        });
        let _fast = LinearGuard::new(replace_linear(&mut self.fast_table, Vec::new()), |v| {
            v.drop_with_fn(alloc, drop)
        });
        replace_linear(&mut self.bytes, Vec::new()).drop_with_fn(alloc, drop);
    }
}

impl<A: Allocator + Copy> ZstdDict<A> {
    /// Build a pre-hashed raw-content dictionary from `dict_bytes` in `alloc`.
    ///
    /// If `dict_bytes` exceeds [`MAX_DICT_BYTES`], only its trailing [`MAX_DICT_BYTES`] are kept
    /// (the closest prefix to the start of compressed frames).
    pub fn try_new_in(dict_bytes: &[u8], alloc: A) -> Result<Self, ZstdError> {
        let slice = dict_bytes
            .get(dict_bytes.len().saturating_sub(MAX_DICT_BYTES)..)
            .ok_or(ZstdError::CorruptSequences)?;
        let mut dict = Self {
            alloc,
            bytes: Vec::new(),
            fast_table: Vec::new(),
            default_table: Vec::new(),
        };
        let storage = Erased::new(alloc);
        with alloc = storage.handle() {
            dict.bytes.try_reserve_exact(slice.len())?;
            dict.bytes.try_extend_from_slice(slice)?;
            dict.fast_table.try_resize(LZ77_FAST_HASH_SIZE, 0)?;
            dict.default_table.try_resize(LZ77_DEF_BUCKETS, 0)?;
        }
        let Ok(fast) = dict.fast_table.as_mut_slice().try_into() else {
            return Err(ZstdError::CorruptSequences);
        };
        lz77_preload_fast(slice, fast);
        let Ok(default) = dict.default_table.as_mut_slice().try_into() else {
            return Err(ZstdError::CorruptSequences);
        };
        lz77_preload_default(slice, default);

        Ok(dict)
    }

    /// Raw dictionary bytes (at most [`MAX_DICT_BYTES`]).
    #[inline]
    pub fn bytes(&self) -> &[u8] {
        self.bytes.as_slice()
    }

    #[inline]
    pub(crate) fn history(&self) -> Option<(&[u8], &[u32], &[u64])> {
        if self.bytes.is_empty() {
            return None;
        }
        Some((self.bytes(), self.fast_table.as_slice(), self.default_table.as_slice()))
    }
}

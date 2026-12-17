//! Page compression, one of the codecs every Parquet reader knows: none, LZ4_RAW ([`crate::lz4`],
//! blaze-parquet's own) and ZSTD (`blaze-zstd`, pure `#![no_std]` zero-unsafe RFC 8878 zstd).
//! Which a file takes is the crate doc's table.

use core::alloc::Allocator;

use blaze_own::Vec;
use blaze_zstd::{CompressOpts, Level, ZstdDecoder, ZstdEncoder, ZstdError, ZstdLimits};

use crate::{ParquetError, column_name, lz4, meta::codec};

/// How a file's pages are compressed.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Compression {
    /// Pages as their bytes are.
    None,
    /// Each page one LZ4 block (Parquet's LZ4_RAW).
    Lz4,
    /// Each page a zstd frame at `level`.
    Zstd { level: i32 },
}

impl Compression {
    /// A file a build writes: its encodings alone ([`Options::DEFAULT`](crate::Options::DEFAULT);
    /// LZ4_RAW cost more than 5% of the write, the crate doc's table).
    pub const HOT: Compression = Compression::None;
    /// A file merged or gone cold: zstd at its default level (level 1 was 1% larger and no
    /// faster to read, the crate doc's table).
    pub const COLD: Compression = Compression::Zstd { level: 3 };

    /// The footer's `CompressionCodec`.
    pub(crate) fn codec(self) -> i32 {
        match self {
            Compression::None => codec::UNCOMPRESSED,
            Compression::Lz4 => codec::LZ4_RAW,
            Compression::Zstd { .. } => codec::ZSTD,
        }
    }

    /// `body` compressed, appended to `out`; false when the page is written as it is.
    pub(crate) fn compress<A: Allocator + Copy>(self, body: &[u8], out: &mut Vec<u8, A>) -> Result<bool, ParquetError> {
        match self {
            Compression::None => Ok(false),
            Compression::Lz4 => {
                let start = out.len();
                if out.try_reserve(lz4::bound(body.len())).is_err() || lz4::encode(body, out).is_err() {
                    out.truncate(start);
                    return Err(ParquetError::TooLarge { column: column_name("a page"), what: "an LZ4 page allocation refused" });
                }
                Ok(true)
            }
            Compression::Zstd { level } => {
                let opts = CompressOpts {
                    level: if level <= 1 { Level::Fast } else { Level::Default },
                    checksum: false,
                };
                let start = out.len();
                let Ok(mut encoder) = ZstdEncoder::try_new_in(*out.allocator()) else {
                    return Err(ParquetError::TooLarge { column: column_name("a page"), what: "a page zstd refused" });
                };
                if encoder.compress_into(body, opts, out).is_err() {
                    out.truncate(start);
                    return Err(ParquetError::TooLarge { column: column_name("a page"), what: "a page zstd refused" });
                }
                Ok(true)
            }
        }
    }
}

/// The most bytes one page is read into: past it a page header is refused, never allocated.
pub(crate) const MOST_PAGE: usize = 1 << 30;

/// A page of codec `codec`, `size` bytes uncompressed, from `body`, appended to `out`: false
/// when uncompressed (`out` untouched; read `body`).
pub(crate) fn decompress<A: Allocator + Copy>(
    name: &str,
    codec: i32,
    body: &[u8],
    size: usize,
    out: &mut Vec<u8, A>,
) -> Result<bool, ParquetError> {
    let start = out.len();
    let end = start.checked_add(size).filter(|&n| n <= MOST_PAGE)
        .ok_or_else(|| ParquetError::TooLarge { column: column_name(name), what: "a page past 1 GiB uncompressed" })?;
    match codec {
        codec::UNCOMPRESSED => {
            if body.len() != size {
                return Err(ParquetError::Corrupt { column: column_name(name), what: "an uncompressed page of inconsistent sizes" });
            }
            Ok(false)
        }
        codec::LZ4_RAW => {
            // Validate before allocating or zero-filling a large reused buffer.
            if end > out.capacity() || size > 64 * 1024 {
                lz4::walk(body, size, None)
                    .map_err(|lz4::Corrupt(what)| ParquetError::Corrupt { column: column_name(name), what })?;
            }
            if out.try_reserve_exact(size).is_err() {
                return Err(ParquetError::TooLarge { column: column_name(name), what: "an LZ4 page allocation refused" });
            }
            out.resize(end, 0);
            let page = out.get_mut(start..).ok_or_else(|| ParquetError::Corrupt {
                column: column_name(name), what: "invalid LZ4 output offset",
            })?;
            if let Err(lz4::Corrupt(what)) = lz4::decompress(body, page) {
                out.truncate(start);
                return Err(ParquetError::Corrupt { column: column_name(name), what });
            }
            Ok(true)
        }
        codec::ZSTD => {
            let limits = ZstdLimits {
                most_output_bytes: size,
                most_window_bytes: MOST_PAGE,
                most_frames: ZstdLimits::USUAL.most_frames,
            };
            let mut decoder = ZstdDecoder::new_in(*out.allocator());
            if let Err(err) = decoder.decompress_into(body, limits, out) {
                out.truncate(start);
                return Err(match err {
                    ZstdError::OutputTooLarge { .. } => ParquetError::Corrupt {
                        column: column_name(name),
                        what: "a zstd page of another size than its header's",
                    },
                    ZstdError::WindowTooLarge { .. } | ZstdError::Alloc(_) => ParquetError::TooLarge {
                        column: column_name(name),
                        what: "a zstd page past its memory limit",
                    },
                    ZstdError::BadMagic
                    | ZstdError::Truncated
                    | ZstdError::ReservedBitSet
                    | ZstdError::UnsupportedDictionary { .. }
                    | ZstdError::TooManyFrames { .. }
                    | ZstdError::BadBlockType
                    | ZstdError::BlockTooLarge { .. }
                    | ZstdError::CorruptLiterals
                    | ZstdError::CorruptHuffman
                    | ZstdError::CorruptFse
                    | ZstdError::CorruptSequences
                    | ZstdError::BadOffset { .. }
                    | ZstdError::ContentSizeMismatch { .. }
                    | ZstdError::ChecksumMismatch { .. } => ParquetError::Corrupt {
                        column: column_name(name),
                        what: "a zstd page that does not decompress",
                    },
                });
            }
            if out.len() != end {
                out.truncate(start);
                return Err(ParquetError::Corrupt {
                    column: column_name(name),
                    what: "a zstd page of another size than its header's",
                });
            }
            Ok(true)
        }
        other => Err(ParquetError::Unsupported {
            column: column_name(name),
            what: "a column of a codec other than LZ4_RAW and zstd",
            code: other.into(),
        }),
    }
}

#[test]
fn page_limits_include_the_prefix_and_precede_allocation() {
    use blaze_own::testing::TestHeap;

    let mut out = Vec::from_slice_in(&[42u8], TestHeap);
    let capacity = out.capacity();
    for code in [codec::UNCOMPRESSED, codec::LZ4_RAW, codec::ZSTD] {
        for size in [MOST_PAGE, usize::MAX] {
            assert!(matches!(decompress("v", code, &[], size, &mut out), Err(ParquetError::TooLarge { .. })));
        }
    }
    assert!(decompress("v", codec::LZ4_RAW, &[0], 4096, &mut out).is_err());
    // SNAPPY has no decoder here. Neither its length prefix nor the page size
    // should cause a reservation on the unsupported-codec path.
    assert!(matches!(decompress("v", 1, &[0xff; 5], MOST_PAGE - 1, &mut out),
        Err(ParquetError::Unsupported { code: 1, .. })));
    assert_eq!(out.capacity(), capacity);
    assert_eq!(out.as_slice(), &[42]);
}

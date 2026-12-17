//! Sans-IO completion disk cache codec, freshness policy, and traversal-safe cache filename
//! derivation for [`crate::cli::complete::Candidate`].
//!
//! Wire format (`BLZCOMP1`):
//! - Header line: `BLZCOMP1\t<fetched_at_secs>\t<ttl_secs>\t<escaped_key>\n`
//! - Candidate lines (0..=[`MAX_CACHE_CANDIDATES`]):
//!   `<escaped_value>\t<escaped_description>[\t<escaped_group>]\n`
//! - Escape sequences inside fields: `\\`, `\t`, `\n`, `\r`.
//! - Strict decoding (no silent fallback): rejects empty input, oversized payloads, bad magic,
//!   malformed headers, invalid escape sequences, wrong column counts, trailing blank lines,
//!   and candidate counts above [`MAX_CACHE_CANDIDATES`].

use core::alloc::Allocator;
use core::fmt::{self, Write as _};

use blaze_own::{AllocFailure, String, Vec};

use super::TryStringWriter;
use super::complete::Candidate;

/// Versioned header magic for encoded completion cache entries.
pub const CACHE_MAGIC: &str = "BLZCOMP1";

/// Maximum number of candidates accepted by [`decode_cache_entry_in`].
pub const MAX_CACHE_CANDIDATES: usize = 512;

/// Maximum byte size accepted by [`decode_cache_entry_in`] (256 KiB).
pub const MAX_CACHE_BYTES: usize = 256 * 1024;

/// Maximum length of the sanitized `kind` prefix in [`cache_filename_in`].
const MAX_KIND_PREFIX_LEN: usize = 48;

/// Freshness state of a cached completion entry relative to an explicit clock timestamp.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum CacheFreshness {
    /// Entry is within its `ttl_secs` window; serve directly without refreshing.
    Fresh,
    /// Entry is past `ttl_secs` but within `ttl_secs + stale_grace_secs`; serve immediately and
    /// optionally refresh in the background.
    StaleUsable,
    /// Entry is past `ttl_secs + stale_grace_secs`; must be refreshed before serving.
    Expired,
}

/// Evaluate cache freshness from explicit timestamps (zero ambient clock access).
#[inline]
#[must_use]
pub const fn freshness(
    fetched_at_secs: u64,
    ttl_secs: u64,
    now_secs: u64,
    stale_grace_secs: u64,
) -> CacheFreshness {
    let age = now_secs.saturating_sub(fetched_at_secs);
    if age < ttl_secs {
        CacheFreshness::Fresh
    } else if age < ttl_secs.saturating_add(stale_grace_secs) {
        CacheFreshness::StaleUsable
    } else {
        CacheFreshness::Expired
    }
}

/// One cached dynamic completion result set stored on disk by a CLI driver.
pub struct CompletionCacheEntry<A: Allocator> {
    /// Logical cache key (for example `"github-repo:Burnt"`).
    pub key: String<A>,
    /// Unix epoch timestamp (seconds) when the candidates were fetched.
    pub fetched_at_secs: u64,
    /// Freshness lifetime in seconds.
    pub ttl_secs: u64,
    /// Cached completion candidates in display order.
    pub candidates: Vec<Candidate<A>, A>,
}

impl<A: Allocator> CompletionCacheEntry<A> {
    /// Evaluate this entry's [`CacheFreshness`] at explicit timestamp `now_secs`.
    #[inline]
    #[must_use]
    pub fn freshness(&self, now_secs: u64, stale_grace_secs: u64) -> CacheFreshness {
        freshness(self.fetched_at_secs, self.ttl_secs, now_secs, stale_grace_secs)
    }
}

impl<A: Allocator> fmt::Debug for CompletionCacheEntry<A> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("CompletionCacheEntry")
            .field("key", &self.key.as_str())
            .field("fetched_at_secs", &self.fetched_at_secs)
            .field("ttl_secs", &self.ttl_secs)
            .field("candidates", &self.candidates.as_slice())
            .finish()
    }
}

impl<A: Allocator> PartialEq for CompletionCacheEntry<A> {
    fn eq(&self, other: &Self) -> bool {
        self.key.as_str() == other.key.as_str()
            && self.fetched_at_secs == other.fetched_at_secs
            && self.ttl_secs == other.ttl_secs
            && self.candidates.as_slice() == other.candidates.as_slice()
    }
}

impl<A: Allocator> Eq for CompletionCacheEntry<A> {}

/// Typed error returned by [`decode_cache_entry_in`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum CacheCodecError {
    /// Input text was empty.
    EmptyInput,
    /// Input exceeded [`MAX_CACHE_BYTES`].
    TooLarge { len: usize, max: usize },
    /// Header line did not begin with [`CACHE_MAGIC`].
    BadMagic,
    /// Header line did not contain exactly 4 tab-separated fields.
    BadHeader,
    /// Header `fetched_at_secs` field was not a valid unsigned 64-bit integer.
    BadTimestamp,
    /// Header `ttl_secs` field was not a valid unsigned 64-bit integer.
    BadTtl,
    /// An invalid or truncated backslash escape appeared on 1-based `line`.
    BadEscape { line: usize },
    /// A candidate line on 1-based `line` was empty or had fewer than 2 or more than 3 fields.
    BadLine { line: usize },
    /// Input contained more than [`MAX_CACHE_CANDIDATES`] candidate lines.
    TooManyCandidates { max: usize },
    /// The caller's allocator refused an allocation.
    Alloc(AllocFailure),
}

impl fmt::Display for CacheCodecError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            CacheCodecError::EmptyInput => f.write_str("bstd::cli::cache: empty cache entry"),
            CacheCodecError::TooLarge { len, max } => {
                write!(f, "bstd::cli::cache: cache entry size {len} exceeds maximum {max} bytes")
            }
            CacheCodecError::BadMagic => {
                write!(f, "bstd::cli::cache: invalid cache header magic (expected {CACHE_MAGIC})")
            }
            CacheCodecError::BadHeader => {
                f.write_str("bstd::cli::cache: malformed cache header line")
            }
            CacheCodecError::BadTimestamp => {
                f.write_str("bstd::cli::cache: invalid fetched_at timestamp in header")
            }
            CacheCodecError::BadTtl => {
                f.write_str("bstd::cli::cache: invalid ttl_secs value in header")
            }
            CacheCodecError::BadEscape { line } => {
                write!(f, "bstd::cli::cache: invalid escape sequence on line {line}")
            }
            CacheCodecError::BadLine { line } => {
                write!(f, "bstd::cli::cache: malformed candidate record on line {line}")
            }
            CacheCodecError::TooManyCandidates { max } => {
                write!(f, "bstd::cli::cache: candidate count exceeds maximum {max}")
            }
            CacheCodecError::Alloc(err) => {
                write!(f, "bstd::cli::cache: allocation failed ({err})")
            }
        }
    }
}

impl core::error::Error for CacheCodecError {}

fn escape_field_into<W: fmt::Write>(text: &str, out: &mut W) -> fmt::Result {
    for ch in text.chars() {
        match ch {
            '\\' => out.write_str("\\\\")?,
            '\t' => out.write_str("\\t")?,
            '\n' => out.write_str("\\n")?,
            '\r' => out.write_str("\\r")?,
            _ => out.write_char(ch)?,
        }
    }
    Ok(())
}

fn unescape_field_in<A: Allocator + Copy>(
    encoded: &str,
    line: usize,
    alloc: A,
) -> Result<String<A>, CacheCodecError> {
    let mut out = String::try_with_capacity_in(encoded.len(), alloc)
        .map_err(CacheCodecError::Alloc)?;
    let mut chars = encoded.chars();
    while let Some(ch) = chars.next() {
        if ch == '\\' {
            let Some(next) = chars.next() else {
                return Err(CacheCodecError::BadEscape { line });
            };
            let decoded = match next {
                '\\' => '\\',
                't' => '\t',
                'n' => '\n',
                'r' => '\r',
                _ => return Err(CacheCodecError::BadEscape { line }),
            };
            out.try_push(decoded).map_err(CacheCodecError::Alloc)?;
        } else {
            out.try_push(ch).map_err(CacheCodecError::Alloc)?;
        }
    }
    Ok(out)
}

/// Encode `entry` into the versioned `BLZCOMP1` wire format in `alloc`.
pub fn encode_cache_entry_in<A: Allocator + Copy>(
    entry: &CompletionCacheEntry<A>,
    alloc: A,
) -> Result<String<A>, AllocFailure> {
    let mut buf = String::new_in(alloc);
    let mut writer = TryStringWriter { buf: &mut buf, err: None };
    let res = (|| -> fmt::Result {
        write!(
            writer,
            "{CACHE_MAGIC}\t{}\t{}\t",
            entry.fetched_at_secs, entry.ttl_secs
        )?;
        escape_field_into(entry.key.as_str(), &mut writer)?;
        writer.write_char('\n')?;

        for cand in entry.candidates.as_slice() {
            escape_field_into(cand.value.as_str(), &mut writer)?;
            writer.write_char('\t')?;
            escape_field_into(cand.description.as_str(), &mut writer)?;
            if let Some(ref grp) = cand.group {
                writer.write_char('\t')?;
                escape_field_into(grp.as_str(), &mut writer)?;
            }
            writer.write_char('\n')?;
        }
        Ok(())
    })();

    if res.is_err() {
        let len = writer.buf.len();
        return Err(writer.err.unwrap_or(AllocFailure::CapacityOverflow {
            what: "bstd::cli::cache::encode_cache_entry_in",
            len,
            additional: 1,
        }));
    }
    Ok(buf)
}

/// Strictly decode a `BLZCOMP1` cache entry from `bytes` into `alloc`.
pub fn decode_cache_entry_in<A: Allocator + Copy>(
    bytes: &str,
    alloc: A,
) -> Result<CompletionCacheEntry<A>, CacheCodecError> {
    if bytes.is_empty() {
        return Err(CacheCodecError::EmptyInput);
    }
    if bytes.len() > MAX_CACHE_BYTES {
        return Err(CacheCodecError::TooLarge { len: bytes.len(), max: MAX_CACHE_BYTES });
    }

    // Require clean single trailing newline stripping without swallowing extra blank lines.
    let body = bytes.strip_suffix('\n').unwrap_or(bytes);
    let mut lines = body.split('\n');
    let Some(header_raw) = lines.next() else {
        return Err(CacheCodecError::EmptyInput);
    };
    let header = header_raw.strip_suffix('\r').unwrap_or(header_raw);

    let mut hdr_parts = header.split('\t');
    let Some(magic) = hdr_parts.next() else {
        return Err(CacheCodecError::BadHeader);
    };
    if magic != CACHE_MAGIC {
        return Err(CacheCodecError::BadMagic);
    }
    let Some(fetched_str) = hdr_parts.next() else {
        return Err(CacheCodecError::BadHeader);
    };
    let Some(ttl_str) = hdr_parts.next() else {
        return Err(CacheCodecError::BadHeader);
    };
    let Some(key_enc) = hdr_parts.next() else {
        return Err(CacheCodecError::BadHeader);
    };
    if hdr_parts.next().is_some() {
        return Err(CacheCodecError::BadHeader);
    }

    let fetched_at_secs =
        fetched_str.parse::<u64>().map_err(|_| CacheCodecError::BadTimestamp)?;
    let ttl_secs = ttl_str.parse::<u64>().map_err(|_| CacheCodecError::BadTtl)?;
    let key = unescape_field_in(key_enc, 1, alloc)?;

    let mut candidates = Vec::new_in(alloc);
    for (idx, raw_line) in lines.enumerate() {
        let line_no = idx + 2;
        let line = raw_line.strip_suffix('\r').unwrap_or(raw_line);
        if line.is_empty() {
            return Err(CacheCodecError::BadLine { line: line_no });
        }
        if candidates.len() >= MAX_CACHE_CANDIDATES {
            return Err(CacheCodecError::TooManyCandidates { max: MAX_CACHE_CANDIDATES });
        }
        let mut parts = line.split('\t');
        let Some(val_enc) = parts.next() else {
            return Err(CacheCodecError::BadLine { line: line_no });
        };
        let Some(desc_enc) = parts.next() else {
            return Err(CacheCodecError::BadLine { line: line_no });
        };
        let grp_enc = parts.next();
        if parts.next().is_some() {
            return Err(CacheCodecError::BadLine { line: line_no });
        }

        let value = unescape_field_in(val_enc, line_no, alloc)?;
        let description = unescape_field_in(desc_enc, line_no, alloc)?;
        let group = match grp_enc {
            Some(g) => Some(unescape_field_in(g, line_no, alloc)?),
            None => None,
        };
        candidates
            .try_push(Candidate { value, description, group })
            .map_err(|r| CacheCodecError::Alloc(r.why))?;
    }

    Ok(CompletionCacheEntry { key, fetched_at_secs, ttl_secs, candidates })
}

/// Derive a deterministic, path-traversal-safe cache filename `<kind>-<blake3_16hex>.comp`.
///
/// Arbitrary queries (such as `"BurntSushi/ripgrep"` or `"../../etc/passwd"`) are hashed with
/// BLAKE3 (`crate::digest::Blake3`) and `kind` is sanitized to ASCII `[A-Za-z0-9_-]`, ensuring
/// the output is always a single safe filename with no `/`, `\`, or `..` components.
pub fn cache_filename_in<A: Allocator + Copy>(
    kind: &str,
    query: &str,
    alloc: A,
) -> Result<String<A>, AllocFailure> {
    let mut hasher = crate::digest::Blake3::new();
    hasher.update(b"blaze-completion-cache-v2\0");
    hasher.update(&u64::try_from(kind.len()).unwrap_or(u64::MAX).to_le_bytes());
    hasher.update(kind.as_bytes());
    hasher.update(&u64::try_from(query.len()).unwrap_or(u64::MAX).to_le_bytes());
    hasher.update(query.as_bytes());
    let digest = hasher.finalize();

    let mut prefix8 = [0u8; 8];
    if let Some(head) = digest.get(..8) {
        prefix8.copy_from_slice(head);
    }
    let mut hex_buf = [0u8; 16];
    let hex = crate::hex::encode_array_str(&prefix8, &mut hex_buf);

    let mut out = String::new_in(alloc);
    let mut kind_written = 0usize;
    for ch in kind.chars() {
        if kind_written >= MAX_KIND_PREFIX_LEN {
            break;
        }
        if ch.is_ascii_alphanumeric() || ch == '_' || ch == '-' {
            out.try_push(ch)?;
        } else {
            out.try_push('_')?;
        }
        kind_written += 1;
    }
    if kind_written == 0 {
        out.try_push_str("unknown")?;
    }
    out.try_push('-')?;
    out.try_push_str(hex)?;
    out.try_push_str(".comp")?;
    Ok(out)
}

#[cfg(test)]
mod tests {
    use blaze_own::{String as OwnString, Vec as OwnVec, testing::heap};
    use blaze_sim::{Config, check};

    use super::{
        CACHE_MAGIC, CacheCodecError, CacheFreshness, CompletionCacheEntry, MAX_CACHE_CANDIDATES,
        cache_filename_in, decode_cache_entry_in, encode_cache_entry_in, freshness,
    };
    use crate::cli::complete::Candidate;

    #[test]
    fn encode_decode_round_trip_preserves_escapes_and_groups() {
        let h = heap();
        let mut cands = OwnVec::new_in(h.alloc());
        cands.push(
            Candidate::with_group_in(
                "github:BurntSushi/ripgrep",
                "Line-oriented\tsearch\\tool\nfast\r!",
                "repos",
                h.alloc(),
            )
            .expect("c1"),
        );
        cands.push(Candidate::new_in("plain", "", h.alloc()).expect("c2"));

        let entry = CompletionCacheEntry {
            key: OwnString::from_str_in("github-repo:Burnt\t\\x", h.alloc()),
            fetched_at_secs: 1_764_460_800,
            ttl_secs: 300,
            candidates: cands,
        };

        let encoded = encode_cache_entry_in(&entry, h.alloc()).expect("encode");
        assert!(encoded.as_str().starts_with(CACHE_MAGIC));
        let decoded = decode_cache_entry_in(encoded.as_str(), h.alloc()).expect("decode");
        assert_eq!(decoded, entry);
    }

    #[test]
    fn freshness_transitions_and_saturation() {
        assert_eq!(freshness(1000, 60, 1000, 300), CacheFreshness::Fresh);
        assert_eq!(freshness(1000, 60, 1059, 300), CacheFreshness::Fresh);
        assert_eq!(freshness(1000, 60, 1060, 300), CacheFreshness::StaleUsable);
        assert_eq!(freshness(1000, 60, 1359, 300), CacheFreshness::StaleUsable);
        assert_eq!(freshness(1000, 60, 1360, 300), CacheFreshness::Expired);

        // Zero TTL and zero grace immediately expire.
        assert_eq!(freshness(1000, 0, 1000, 0), CacheFreshness::Expired);
        assert_eq!(freshness(1000, 0, 1000, 10), CacheFreshness::StaleUsable);

        // Overflow safety near u64::MAX.
        assert_eq!(freshness(u64::MAX - 5, u64::MAX, u64::MAX, 10), CacheFreshness::Fresh);
    }

    #[test]
    fn decoder_refuses_corrupt_and_over_limit_inputs() {
        let h = heap();
        assert_eq!(decode_cache_entry_in("", h.alloc()), Err(CacheCodecError::EmptyInput));
        assert_eq!(
            decode_cache_entry_in("BADMAGIC\t1\t2\tk\n", h.alloc()),
            Err(CacheCodecError::BadMagic)
        );
        assert_eq!(
            decode_cache_entry_in("BLZCOMP1\t1\t2\n", h.alloc()),
            Err(CacheCodecError::BadHeader)
        );
        assert_eq!(
            decode_cache_entry_in("BLZCOMP1\t1\t2\tk\textra\n", h.alloc()),
            Err(CacheCodecError::BadHeader)
        );
        assert_eq!(
            decode_cache_entry_in("BLZCOMP1\tnan\t2\tk\n", h.alloc()),
            Err(CacheCodecError::BadTimestamp)
        );
        assert_eq!(
            decode_cache_entry_in("BLZCOMP1\t1\tnan\tk\n", h.alloc()),
            Err(CacheCodecError::BadTtl)
        );
        assert_eq!(
            decode_cache_entry_in("BLZCOMP1\t1\t2\tbad\\x\n", h.alloc()),
            Err(CacheCodecError::BadEscape { line: 1 })
        );
        assert_eq!(
            decode_cache_entry_in("BLZCOMP1\t1\t2\tk\nval_only\n", h.alloc()),
            Err(CacheCodecError::BadLine { line: 2 })
        );
        assert_eq!(
            decode_cache_entry_in("BLZCOMP1\t1\t2\tk\na\tb\tc\td\n", h.alloc()),
            Err(CacheCodecError::BadLine { line: 2 })
        );
        assert_eq!(
            decode_cache_entry_in("BLZCOMP1\t1\t2\tk\n\n", h.alloc()),
            Err(CacheCodecError::BadLine { line: 2 })
        );
        assert_eq!(
            decode_cache_entry_in("BLZCOMP1\t1\t2\tk\nval\\\tdesc\n", h.alloc()),
            Err(CacheCodecError::BadEscape { line: 2 })
        );

        // Exceeding MAX_CACHE_CANDIDATES is refused.
        let mut big = OwnString::from_str_in("BLZCOMP1\t1\t2\tk\n", h.alloc());
        for _ in 0..=MAX_CACHE_CANDIDATES {
            big.push_str("v\td\n");
        }
        assert_eq!(
            decode_cache_entry_in(big.as_str(), h.alloc()),
            Err(CacheCodecError::TooManyCandidates { max: MAX_CACHE_CANDIDATES })
        );
    }

    #[test]
    fn cache_filename_distinguishes_embedded_nuls() {
        let h = heap();
        let left = cache_filename_in("a\0b", "c", h.alloc()).expect("NUL in kind");
        let right = cache_filename_in("a", "b\0c", h.alloc()).expect("NUL in query");
        assert_ne!(left, right);
        // The sanitized kind prefixes already differ, so compare the digests too.
        assert_ne!(
            left.as_str().strip_prefix("a_b-").expect("sanitized kind"),
            right.as_str().strip_prefix("a-").expect("plain kind"),
        );
    }

    #[test]
    fn cache_filename_is_deterministic_and_traversal_safe() {
        let h = heap();
        let f1 = cache_filename_in("github-repo", "BurntSushi/ripgrep", h.alloc()).expect("f1");
        let f2 = cache_filename_in("github-repo", "BurntSushi/ripgrep", h.alloc()).expect("f2");
        let f3 = cache_filename_in("github-repo", "tokio-rs/tokio", h.alloc()).expect("f3");
        assert_eq!(f1, f2);
        assert_ne!(f1, f3);
        assert!(f1.as_str().starts_with("github-repo-"));
        assert!(f1.as_str().ends_with(".comp"));
        assert!(!f1.as_str().contains('/'));
        assert!(!f1.as_str().contains(".."));

        let hostile = cache_filename_in("../../etc/passwd", "../secret\\path", h.alloc()).expect("h");
        assert!(!hostile.as_str().contains('/'));
        assert!(!hostile.as_str().contains('\\'));
        assert!(!hostile.as_str().contains(".."));
        assert!(hostile.as_str().ends_with(".comp"));

        let empty_kind = cache_filename_in("", "q", h.alloc()).expect("empty");
        assert!(empty_kind.as_str().starts_with("unknown-"));
    }

    #[test]
    fn property_cache_codec_round_trips_arbitrary_entries() {
        let h = heap();
        const ALPHABET: &[char] = &['a', 'Z', '0', '/', ':', '\\', '\t', '\n', '\r', ' ', '-'];
        check(Config::cases(128), |tape| {
            let draw_str = |tag: &'static str| {
                let len = tape.int_in(0usize..=16, tag);
                let mut s = OwnString::new_in(h.alloc());
                for _ in 0..len {
                    s.push(ALPHABET[tape.index(ALPHABET.len(), "ch")]);
                }
                s
            };
            let key = draw_str("key_len");
            let fetched_at_secs = tape.int_in(0u64..=10_000_000, "ts");
            let ttl_secs = tape.int_in(0u64..=86_400, "ttl");
            let n = tape.int_in(0usize..=8, "n");
            let mut candidates = OwnVec::new_in(h.alloc());
            for _ in 0..n {
                let value = draw_str("val_len");
                let description = draw_str("desc_len");
                let group = if tape.coin("has_group") { Some(draw_str("grp_len")) } else { None };
                candidates.push(Candidate { value, description, group });
            }
            let entry = CompletionCacheEntry { key, fetched_at_secs, ttl_secs, candidates };
            let encoded = encode_cache_entry_in(&entry, h.alloc()).expect("encode");
            let decoded = decode_cache_entry_in(encoded.as_str(), h.alloc()).expect("decode");
            assert_eq!(decoded, entry);
        });
    }
}

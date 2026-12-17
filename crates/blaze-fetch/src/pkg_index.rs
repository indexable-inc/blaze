//! Zero-copy `BZIX01` package index & curated Rust CLI seed for instant `<Tab>` completion
//! and `blaze run ~<query>` interactive selection.
//!
//! # Wire Format (`BZIX01`)
//!
//! All multi-byte integers are little-endian:
//!
//! ```text
//! [0..6]   magic:      b"BZIX01"
//! [6..8]   version:    u16 (= 1)
//! [8..12]  count:      u32 (<= MAX_INDEX_ENTRIES)
//! [12..16] pool_bytes: u32 (total UTF-8 string pool length in bytes)
//! [16 .. 16 + count * 24]
//!          entry table (24 bytes per entry):
//!            [0..4]   alias_off:   u32
//!            [4..6]   alias_len:   u16
//!            [6..8]   target_len:  u16
//!            [8..12]  target_off:  u32
//!            [12..16] summary_off: u32
//!            [16..18] summary_len: u16
//!            [18..20] flags:       u16 (reserved, must be 0 in v1)
//!            [20..24] stars:       u32
//! [16 + count * 24 .. 16 + count * 24 + pool_bytes]
//!          flat UTF-8 string pool
//! ```
//!
//! Verification runs **once** on [`PkgIndexView::open`] (Rule 74): magic, version, entry count
//! cap, total byte length, UTF-8 validity of the entire pool, every entry's `(off, len)` slice
//! bounds and UTF-8 char boundaries, reserved flags, and non-empty `target` are validated up
//! front so every subsequent lookup and prefix search is zero-allocation and panic-free.

#![blaze::sans_io]
#![forbid(unsafe_code)]

use core::alloc::Allocator;
use core::cmp::Ordering;
use core::fmt;

use blaze_own::{AllocFailure, Vec as OwnVec};
use blaze_text::{Put, Show, Writes as _};

/// 6-byte magic header identifying a Blaze zero-copy package index.
pub const MAGIC: &[u8; 6] = b"BZIX01";

/// Current wire format version.
pub const VERSION: u16 = 1;

/// Header size in bytes (`magic[6] + version[2] + count[4] + pool_bytes[4]`).
pub const HEADER_BYTES: usize = 16;

/// Size of one entry row in the binary table.
pub const ENTRY_BYTES: usize = 24;

/// Maximum entries permitted in one `BZIX01` file (Rule 18).
pub const MAX_INDEX_ENTRIES: u32 = 65_536;

/// Maximum total byte size accepted for a `BZIX01` file (16 MiB, Rule 18).
pub const MAX_INDEX_BYTES: usize = 16 * 1024 * 1024;

/// Maximum UTF-8 byte length of one entry field (`u16::MAX`).
pub const MAX_FIELD_BYTES: usize = (1usize << u16::BITS) - 1;

/// One package entry in the index (borrowed directly from either [`BUILTIN_SEED`] or a
/// verified [`PkgIndexView`]).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct PkgEntry<'a> {
    /// Short binary or command alias (e.g. `"rg"`, `"fd"`, `"hx"`, `"nu"`).
    pub alias: &'a str,
    /// Explicit reproducible Blaze target (e.g. `"github:BurntSushi/ripgrep"`).
    pub target: &'a str,
    /// Approximate GitHub star count used for deterministic popularity ranking.
    pub stars: u32,
    /// Concise one-line description shown in `<Tab>` menus and the interactive picker.
    pub summary: &'a str,
}

impl<'a> PkgEntry<'a> {
    /// Constructs a [`PkgEntry`] in `const` contexts.
    pub const fn new(alias: &'a str, target: &'a str, stars: u32, summary: &'a str) -> Self {
        Self { alias, target, stars, summary }
    }

    /// Returns the `owner/repo` slug after stripping any leading `github:` prefix.
    #[must_use]
    pub fn target_slug(self) -> &'a str {
        strip_prefix_ascii_ci(self.target, "github:").unwrap_or(self.target)
    }

    /// Returns `(owner, repo)` split from [`Self::target_slug`].
    #[must_use]
    pub fn owner_repo(self) -> (&'a str, &'a str) {
        let slug = self.target_slug();
        match slug.split_once('/') {
            Some((owner, repo)) => (owner, repo),
            None => ("", slug),
        }
    }
}

/// One ranked search hit returned by [`search_with_overlay`], [`search_builtin`], or
/// [`search_view`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct PkgMatch<'a> {
    pub entry: PkgEntry<'a>,
    /// Match tier (higher = stronger match: exact alias/repo > alias prefix > repo prefix >
    /// `owner/repo` prefix > owner prefix > substring).
    pub score: u8,
}

impl PkgMatch<'static> {
    /// Placeholder value for initializing stack arrays before passing to search functions.
    pub const EMPTY: Self = Self {
        entry: PkgEntry::new("", "", 0, ""),
        score: 0,
    };
}

/// Why opening or encoding a `BZIX01` package index was refused (Rule 19).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum PkgIndexError {
    /// Input exceeds [`MAX_INDEX_BYTES`].
    TooLarge { bytes: usize },
    /// Input is shorter than the 16-byte header.
    TruncatedHeader { got: usize },
    /// First 6 bytes are not `b"BZIX01"`.
    InvalidMagic,
    /// Wire version is not [`VERSION`].
    UnsupportedVersion { got: u16 },
    /// Entry count exceeds [`MAX_INDEX_ENTRIES`].
    TooManyEntries { count: u32 },
    /// Arithmetic overflow computing table/pool offsets.
    OffsetOverflow,
    /// Actual byte length does not match `HEADER_BYTES + count * ENTRY_BYTES + pool_bytes`.
    LengthMismatch { expected: usize, got: usize },
    /// Flat string pool is not valid UTF-8.
    InvalidUtf8Pool,
    /// Entry `index` has non-zero reserved flags in v1.
    NonZeroFlags { index: u32, flags: u16 },
    /// Entry `index` slice `(offset, len)` falls outside the pool or off a UTF-8 char boundary.
    EntryOutOfBounds { index: u32 },
    /// Entry `index` has an empty `target` string.
    EmptyTarget { index: u32 },
    /// While encoding, a field exceeded [`MAX_FIELD_BYTES`] (`u16::MAX`).
    FieldTooLong { index: usize, len: usize },
    /// While encoding, the combined string pool exceeded `u32::MAX` or [`MAX_INDEX_BYTES`].
    PoolTooLarge { bytes: usize },
    /// Allocator refused while encoding a `BZIX01` buffer.
    Alloc(AllocFailure),
}

impl Show for PkgIndexError {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        match *self {
            PkgIndexError::TooLarge { bytes } => {
                out.str("BZIX01 package index too large (").int(bytes).str(" bytes)");
            }
            PkgIndexError::TruncatedHeader { got } => {
                out.str("BZIX01 package index truncated header (got ").int(got).str(" bytes)");
            }
            PkgIndexError::InvalidMagic => {
                out.str("BZIX01 package index has invalid magic header");
            }
            PkgIndexError::UnsupportedVersion { got } => {
                out.str("BZIX01 package index has unsupported version ").int(got);
            }
            PkgIndexError::TooManyEntries { count } => {
                out.str("BZIX01 package index exceeds max entries (").int(count).str(")");
            }
            PkgIndexError::OffsetOverflow => {
                out.str("BZIX01 package index offset overflow");
            }
            PkgIndexError::LengthMismatch { expected, got } => {
                out.str("BZIX01 package index length mismatch (expected ")
                    .int(expected)
                    .str(", got ")
                    .int(got)
                    .str(")");
            }
            PkgIndexError::InvalidUtf8Pool => {
                out.str("BZIX01 package index string pool is not valid UTF-8");
            }
            PkgIndexError::NonZeroFlags { index, flags } => {
                out.str("BZIX01 package index entry ")
                    .int(index)
                    .str(" has non-zero reserved flags ")
                    .int(flags);
            }
            PkgIndexError::EntryOutOfBounds { index } => {
                out.str("BZIX01 package index entry ")
                    .int(index)
                    .str(" points outside the UTF-8 pool");
            }
            PkgIndexError::EmptyTarget { index } => {
                out.str("BZIX01 package index entry ")
                    .int(index)
                    .str(" has empty target");
            }
            PkgIndexError::FieldTooLong { index, len } => {
                out.str("BZIX01 package index encode entry ")
                    .int(index)
                    .str(" field too long (")
                    .int(len)
                    .str(" bytes)");
            }
            PkgIndexError::PoolTooLarge { bytes } => {
                out.str("BZIX01 package index encode pool too large (")
                    .int(bytes)
                    .str(" bytes)");
            }
            PkgIndexError::Alloc(_) => {
                out.str("BZIX01 package index allocation failed");
            }
        }
    }
}

impl blaze_text::DebugForm for PkgIndexError {
    fn debug_form(&self, out: &mut dyn Put) {
        self.show(out);
    }
}

// The wire format's offset conversions can fail only when the value does
// not fit the destination integer. TryFromIntError carries no other data.
fn offset_overflow(_: core::num::TryFromIntError) -> PkgIndexError {
    PkgIndexError::OffsetOverflow
}

impl fmt::Display for PkgIndexError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            PkgIndexError::TooLarge { bytes } => {
                write!(f, "BZIX01 package index too large ({bytes} bytes, max {MAX_INDEX_BYTES})")
            }
            PkgIndexError::TruncatedHeader { got } => {
                write!(f, "BZIX01 package index truncated header (got {got} bytes, need {HEADER_BYTES})")
            }
            PkgIndexError::InvalidMagic => f.write_str("BZIX01 package index has invalid magic header"),
            PkgIndexError::UnsupportedVersion { got } => {
                write!(f, "BZIX01 package index has unsupported version {got} (expected {VERSION})")
            }
            PkgIndexError::TooManyEntries { count } => {
                write!(f, "BZIX01 package index has {count} entries (max {MAX_INDEX_ENTRIES})")
            }
            PkgIndexError::OffsetOverflow => f.write_str("BZIX01 package index offset overflow"),
            PkgIndexError::LengthMismatch { expected, got } => {
                write!(f, "BZIX01 package index length mismatch (expected {expected} bytes, got {got})")
            }
            PkgIndexError::InvalidUtf8Pool => {
                f.write_str("BZIX01 package index string pool is not valid UTF-8")
            }
            PkgIndexError::NonZeroFlags { index, flags } => {
                write!(f, "BZIX01 package index entry {index} has non-zero reserved flags {flags:#x}")
            }
            PkgIndexError::EntryOutOfBounds { index } => {
                write!(f, "BZIX01 package index entry {index} points outside the UTF-8 pool")
            }
            PkgIndexError::EmptyTarget { index } => {
                write!(f, "BZIX01 package index entry {index} has an empty target")
            }
            PkgIndexError::FieldTooLong { index, len } => {
                write!(f, "BZIX01 package index encode entry {index} field too long ({len} bytes)")
            }
            PkgIndexError::PoolTooLarge { bytes } => {
                write!(f, "BZIX01 package index encode pool too large ({bytes} bytes)")
            }
            PkgIndexError::Alloc(err) => write!(f, "BZIX01 package index allocation failed: {err:?}"),
        }
    }
}

/// Verified, zero-copy view over a `BZIX01` byte slice (Rule 74: verified once in [`Self::open`]).
#[derive(Clone, Copy)]
pub struct PkgIndexView<'a> {
    table: &'a [u8],
    pool: &'a str,
    count: usize,
}

impl<'a> PkgIndexView<'a> {
    /// Verifies `bytes` once against the `BZIX01` specification and returns a zero-copy view.
    pub fn open(bytes: &'a [u8]) -> Result<Self, PkgIndexError> {
        if bytes.len() > MAX_INDEX_BYTES {
            return Err(PkgIndexError::TooLarge { bytes: bytes.len() });
        }
        if bytes.len() < HEADER_BYTES {
            return Err(PkgIndexError::TruncatedHeader { got: bytes.len() });
        }
        if bytes.get(0..6) != Some(MAGIC.as_slice()) {
            return Err(PkgIndexError::InvalidMagic);
        }
        let version = read_u16_le(bytes, 6).ok_or(PkgIndexError::TruncatedHeader { got: bytes.len() })?;
        if version != VERSION {
            return Err(PkgIndexError::UnsupportedVersion { got: version });
        }
        let count_u32 = read_u32_le(bytes, 8).ok_or(PkgIndexError::TruncatedHeader { got: bytes.len() })?;
        if count_u32 > MAX_INDEX_ENTRIES {
            return Err(PkgIndexError::TooManyEntries { count: count_u32 });
        }
        let pool_len_u32 = read_u32_le(bytes, 12).ok_or(PkgIndexError::TruncatedHeader { got: bytes.len() })?;
        let count = usize::try_from(count_u32).map_err(offset_overflow)?;
        let pool_len = usize::try_from(pool_len_u32).map_err(offset_overflow)?;

        let table_bytes = count.checked_mul(ENTRY_BYTES).ok_or(PkgIndexError::OffsetOverflow)?;
        let pool_start = HEADER_BYTES.checked_add(table_bytes).ok_or(PkgIndexError::OffsetOverflow)?;
        let expected_total = pool_start.checked_add(pool_len).ok_or(PkgIndexError::OffsetOverflow)?;
        if expected_total != bytes.len() {
            return Err(PkgIndexError::LengthMismatch { expected: expected_total, got: bytes.len() });
        }

        let table = bytes.get(HEADER_BYTES..pool_start).ok_or(PkgIndexError::OffsetOverflow)?;
        let pool_bytes = bytes.get(pool_start..expected_total).ok_or(PkgIndexError::OffsetOverflow)?;
        // The public refusal identifies the pool as a whole, not a row. A
        // malformed byte may be shared by several rows or referenced by none.
        let Ok(pool) = core::str::from_utf8(pool_bytes) else {
            return Err(PkgIndexError::InvalidUtf8Pool);
        };

        let view = Self { table, pool, count };
        for (idx, row) in table.chunks_exact(ENTRY_BYTES).enumerate() {
            let index = u32::try_from(idx).map_err(offset_overflow)?;
            let flags = read_u16_le(row, 18).ok_or(PkgIndexError::EntryOutOfBounds { index })?;
            if flags != 0 {
                return Err(PkgIndexError::NonZeroFlags { index, flags });
            }
            if read_u16_le(row, 6) == Some(0) {
                return Err(PkgIndexError::EmptyTarget { index });
            }
            view.get(idx).ok_or(PkgIndexError::EntryOutOfBounds { index })?;
        }
        Ok(view)
    }

    /// Number of entries in this index.
    #[inline]
    #[must_use]
    pub const fn len(self) -> usize {
        self.count
    }

    /// Whether this index contains zero entries.
    #[inline]
    #[must_use]
    pub const fn is_empty(self) -> bool {
        self.count == 0
    }

    /// Returns entry `index` in O(1) with zero allocation and zero UTF-8 re-validation.
    #[must_use]
    pub fn get(self, index: usize) -> Option<PkgEntry<'a>> {
        if index >= self.count {
            return None;
        }
        let base = index.checked_mul(ENTRY_BYTES)?;
        let row = self.table.get(base..base + ENTRY_BYTES)?;
        let alias_off = read_u32_le(row, 0)?;
        let alias_len = read_u16_le(row, 4)?;
        let target_len = read_u16_le(row, 6)?;
        let target_off = read_u32_le(row, 8)?;
        let summary_off = read_u32_le(row, 12)?;
        let summary_len = read_u16_le(row, 16)?;
        let stars = read_u32_le(row, 20)?;

        Some(PkgEntry {
            alias: slice_pool(self.pool, alias_off, alias_len)?,
            target: slice_pool(self.pool, target_off, target_len)?,
            stars,
            summary: slice_pool(self.pool, summary_off, summary_len)?,
        })
    }

    /// Returns `true` if any entry in this index has the same `target` (ASCII case-insensitive).
    #[must_use]
    pub fn contains_target(self, target: &str) -> bool {
        self.entries().any(|entry| entry.target.eq_ignore_ascii_case(target))
    }

    fn entries(self) -> impl Iterator<Item = PkgEntry<'a>> + 'a {
        (0..self.count).filter_map(move |i| self.get(i))
    }
}

/// Encodes `entries` into a verified `BZIX01` binary buffer in `alloc`.
pub fn encode_pkg_index_in<A: Allocator + Copy>(
    entries: &[PkgEntry<'_>],
    alloc: A,
) -> Result<OwnVec<u8, A>, PkgIndexError> {
    // The public count field is u32. Saturation still exceeds MAX_INDEX_ENTRIES.
    let count_u32 = u32::try_from(entries.len()).unwrap_or(u32::MAX);
    if count_u32 > MAX_INDEX_ENTRIES {
        return Err(PkgIndexError::TooManyEntries { count: count_u32 });
    }

    // Compute exact pool size and validate field bounds before allocating.
    let mut pool_bytes: usize = 0;
    for (idx, entry) in entries.iter().enumerate() {
        if entry.target.is_empty() {
            return Err(PkgIndexError::EmptyTarget { index: u32::try_from(idx).unwrap_or(u32::MAX) });
        }
        for field in [entry.alias, entry.target, entry.summary] {
            if field.len() > MAX_FIELD_BYTES {
                return Err(PkgIndexError::FieldTooLong { index: idx, len: field.len() });
            }
            pool_bytes = pool_bytes
                .checked_add(field.len())
                .ok_or(PkgIndexError::PoolTooLarge { bytes: usize::MAX })?;
        }
    }
    let Ok(pool_len_u32) = u32::try_from(pool_bytes) else {
        return Err(PkgIndexError::PoolTooLarge { bytes: pool_bytes });
    };
    let table_bytes = entries
        .len()
        .checked_mul(ENTRY_BYTES)
        .ok_or(PkgIndexError::OffsetOverflow)?;
    let total_bytes = HEADER_BYTES
        .checked_add(table_bytes)
        .and_then(|n| n.checked_add(pool_bytes))
        .ok_or(PkgIndexError::OffsetOverflow)?;
    if total_bytes > MAX_INDEX_BYTES {
        return Err(PkgIndexError::PoolTooLarge { bytes: total_bytes });
    }

    let mut out = OwnVec::new_in(alloc);
    out.try_reserve_exact(total_bytes).map_err(PkgIndexError::Alloc)?;

    // Header (16 bytes).
    out.extend_from_slice(MAGIC);
    out.extend_from_slice(&VERSION.to_le_bytes());
    out.extend_from_slice(&count_u32.to_le_bytes());
    out.extend_from_slice(&pool_len_u32.to_le_bytes());

    // Entry table (24 bytes each).
    let mut cursor: u32 = 0;
    for entry in entries {
        let alias_off = cursor;
        let alias_len = u16::try_from(entry.alias.len()).unwrap_or(0);
        cursor = cursor.saturating_add(u32::from(alias_len));

        let target_off = cursor;
        let target_len = u16::try_from(entry.target.len()).unwrap_or(0);
        cursor = cursor.saturating_add(u32::from(target_len));

        let summary_off = cursor;
        let summary_len = u16::try_from(entry.summary.len()).unwrap_or(0);
        cursor = cursor.saturating_add(u32::from(summary_len));

        out.extend_from_slice(&alias_off.to_le_bytes());
        out.extend_from_slice(&alias_len.to_le_bytes());
        out.extend_from_slice(&target_len.to_le_bytes());
        out.extend_from_slice(&target_off.to_le_bytes());
        out.extend_from_slice(&summary_off.to_le_bytes());
        out.extend_from_slice(&summary_len.to_le_bytes());
        out.extend_from_slice(&0u16.to_le_bytes());
        out.extend_from_slice(&entry.stars.to_le_bytes());
    }

    // Flat UTF-8 pool.
    for entry in entries {
        out.extend_from_slice(entry.alias.as_bytes());
        out.extend_from_slice(entry.target.as_bytes());
        out.extend_from_slice(entry.summary.as_bytes());
    }

    Ok(out)
}

// ---------------------------------------------------------------------------
// Zero-allocation prefix/alias search
// ---------------------------------------------------------------------------

/// Strips optional leading `github:` (ASCII case-insensitive) or `~` and outer ASCII whitespace.
#[must_use]
pub fn normalize_query(raw: &str) -> &str {
    let trimmed = raw.trim();
    if let Some(rest) = strip_prefix_ascii_ci(trimmed, "github:") {
        rest.trim()
    } else if let Some(rest) = trimmed.strip_prefix('~') {
        rest.trim()
    } else {
        trimmed
    }
}

/// Scores how well `entry` matches normalized query `q` (`0` = no match, higher = better).
#[must_use]
pub fn score_entry(entry: PkgEntry<'_>, q: &str) -> u8 {
    if q.is_empty() {
        return 1;
    }
    let slug = entry.target_slug();
    let (owner, repo) = entry.owner_repo();

    // Tier 10: exact match on binary alias, repo name, or full `owner/repo` slug.
    if (!entry.alias.is_empty() && entry.alias.eq_ignore_ascii_case(q))
        || repo.eq_ignore_ascii_case(q)
        || slug.eq_ignore_ascii_case(q)
    {
        return 10;
    }
    // Tier 8: binary alias prefix.
    if !entry.alias.is_empty() && starts_with_ascii_ci(entry.alias, q) {
        return 8;
    }
    // Tier 7: repo / crate name prefix.
    if starts_with_ascii_ci(repo, q) {
        return 7;
    }
    // Tier 6: `owner/repo` slug prefix (e.g. `sharkdp/f` or `BurntSushi/`).
    if starts_with_ascii_ci(slug, q) {
        return 6;
    }
    // Tier 4: owner prefix (e.g. `astral` -> `astral-sh/uv`, `astral-sh/ruff`).
    if !owner.is_empty() && starts_with_ascii_ci(owner, q) {
        return 4;
    }
    // Tier 3: substring inside repo name (when query has >= 2 bytes, e.g. `grep` -> `ripgrep`).
    if q.len() >= 2 && contains_ascii_ci(repo, q) {
        return 3;
    }
    // Tier 2: substring inside summary (when query has >= 3 bytes, e.g. `regex`).
    if q.len() >= 3 && contains_ascii_ci(entry.summary, q) {
        return 2;
    }
    0
}

/// Searches the built-in curated seed (`BUILTIN_SEED`) with zero heap allocation, writing up to
/// `out.len()` ranked matches into `out` and returning the number of matches written.
#[must_use]
pub fn search_builtin(raw_query: &str, out: &mut [PkgMatch<'static>]) -> usize {
    search_with_overlay(None, raw_query, out)
}

/// Searches a single verified `BZIX01` [`PkgIndexView`] with zero heap allocation.
#[must_use]
pub fn search_view<'a>(view: PkgIndexView<'a>, raw_query: &str, out: &mut [PkgMatch<'a>]) -> usize {
    if out.is_empty() {
        return 0;
    }
    let q = normalize_query(raw_query);
    let mut len = 0;
    // When the output can hold the whole index, use it as scratch. Group by
    // target with the best match first, then rank only the distinct targets.
    if out.len() >= view.len() {
        let matches = view.entries().filter_map(|entry| {
            let score = score_entry(entry, q);
            (score > 0).then_some(PkgMatch { entry, score })
        });
        for (slot, item) in out.iter_mut().zip(matches) {
            *slot = item;
            len += 1;
        }
        let Some(hits) = out.get_mut(..len) else { return 0 };
        hits.sort_unstable_by(|a, b| {
            let folded = |byte: u8| byte.to_ascii_lowercase();
            a.entry.target.bytes().map(folded)
                .cmp(b.entry.target.bytes().map(folded))
                .then_with(|| rank_cmp(*a, *b))
        });
        let mut unique = 0usize;
        let mut previous: Option<&str> = None;
        for i in 0..len {
            let Some(&item) = hits.get(i) else { return 0 };
            if !previous.is_some_and(|target| target.eq_ignore_ascii_case(item.entry.target)) {
                let Some(slot) = hits.get_mut(unique) else { return 0 };
                *slot = item;
                previous = Some(item.entry.target);
                unique += 1;
            }
        }
        let Some(ranked) = hits.get_mut(..unique) else { return 0 };
        ranked.sort_unstable_by(|a, b| rank_cmp(*a, *b));
        return ranked.len();
    }
    for entry in view.entries() {
        let score = score_entry(entry, q);
        if score > 0 {
            insert_ranked(out, &mut len, PkgMatch { entry, score });
        }
    }
    len
}

/// Searches an optional live `~/.blaze/pkg-index.bzix` overlay merged over [`BUILTIN_SEED`]
/// with zero heap allocation. Any target present in `overlay` overrides the matching seed row.
#[must_use]
pub fn search_with_overlay<'a>(
    overlay: Option<PkgIndexView<'a>>,
    raw_query: &str,
    out: &mut [PkgMatch<'a>],
) -> usize {
    let q = normalize_query(raw_query);
    let mut len = overlay.map_or(0, |view| search_view(view, raw_query, out));
    for &entry in BUILTIN_SEED {
        let score = score_entry(entry, q);
        if score == 0 {
            continue;
        }
        if overlay.is_some_and(|view| view.contains_target(entry.target)) {
            continue;
        }
        insert_ranked(out, &mut len, PkgMatch { entry, score });
    }

    len
}

// ---------------------------------------------------------------------------
// Shared compact star & description formatters (Rule 30: one home)
// ---------------------------------------------------------------------------

/// Formats a GitHub star count compactly (e.g. `52_000` -> `"52k★"`, `6_500` -> `"6.5k★"`,
/// `420` -> `"420★"`).
pub fn write_stars<W: fmt::Write>(stars: u32, out: &mut W) -> fmt::Result {
    if stars >= 10_000 {
        write!(out, "{}k★", stars / 1_000)
    } else if stars >= 1_000 {
        let k = stars / 1_000;
        let tenth = (stars % 1_000) / 100;
        if tenth == 0 {
            write!(out, "{k}k★")
        } else {
            write!(out, "{k}.{tenth}k★")
        }
    } else {
        write!(out, "{stars}★")
    }
}

/// Writes the canonical `<Tab>` completion description for `entry`:
/// `52k★ fast regex search (rg)` (omits `(<alias>)` when `alias` equals the repo name).
pub fn write_completion_description<W: fmt::Write>(entry: PkgEntry<'_>, out: &mut W) -> fmt::Result {
    write_stars(entry.stars, out)?;
    if !entry.summary.is_empty() {
        out.write_char(' ')?;
        out.write_str(entry.summary)?;
    }
    let (_, repo) = entry.owner_repo();
    if !entry.alias.is_empty() && !entry.alias.eq_ignore_ascii_case(repo) {
        write!(out, " ({})", entry.alias)?;
    }
    Ok(())
}

// ---------------------------------------------------------------------------
// Curated seed of 68 verified real popular Rust CLI packages
// ---------------------------------------------------------------------------

/// Built-in curated seed of 68 verified popular Rust CLIs (served in 0 ms offline and merged
/// beneath any `~/.blaze/pkg-index.bzix` index refreshed from `cdn.pkg.ix.dev`).
pub const BUILTIN_SEED: &[PkgEntry<'static>] = &[
    PkgEntry::new("rg", "github:BurntSushi/ripgrep", 52_000, "fast regex search"),
    PkgEntry::new("fd", "github:sharkdp/fd", 36_000, "fast find alternative"),
    PkgEntry::new("bat", "github:sharkdp/bat", 52_000, "cat clone with syntax highlighting"),
    PkgEntry::new("hyperfine", "github:sharkdp/hyperfine", 24_000, "command-line benchmarking tool"),
    PkgEntry::new("tokei", "github:XAMPPRocky/tokei", 13_000, "fast code statistics counter"),
    PkgEntry::new("eza", "github:eza-community/eza", 15_000, "modern ls replacement"),
    PkgEntry::new("delta", "github:dandavison/delta", 26_000, "syntax-highlighting pager for git"),
    PkgEntry::new("just", "github:casey/just", 25_000, "command runner"),
    PkgEntry::new("sd", "github:chmln/sd", 6_500, "intuitive find & replace CLI"),
    PkgEntry::new("zellij", "github:zellij-org/zellij", 24_000, "terminal workspace and multiplexer"),
    PkgEntry::new("starship", "github:starship/starship", 48_000, "cross-shell customizable prompt"),
    PkgEntry::new("atuin", "github:atuinsh/atuin", 24_000, "magical shell history sync & search"),
    PkgEntry::new("alacritty", "github:alacritty/alacritty", 58_000, "GPU-accelerated terminal emulator"),
    PkgEntry::new("nu", "github:nushell/nushell", 35_000, "structured data shell"),
    PkgEntry::new("btm", "github:ClementTsang/bottom", 11_000, "cross-platform graphical system monitor"),
    PkgEntry::new("procs", "github:dalance/procs", 5_500, "modern replacement for ps"),
    PkgEntry::new("dust", "github:bootandy/dust", 10_000, "more intuitive version of du"),
    PkgEntry::new("broot", "github:Canop/broot", 12_000, "interactive directory tree navigator"),
    PkgEntry::new("zoxide", "github:ajeetdsouza/zoxide", 26_000, "smarter cd command"),
    PkgEntry::new("lsd", "github:lsd-rs/lsd", 14_000, "next-gen ls with icons and colors"),
    PkgEntry::new("xh", "github:ducaale/xh", 6_500, "friendly and fast HTTP request tool"),
    PkgEntry::new("oha", "github:hatoo/oha", 8_000, "HTTP load generator with TUI"),
    PkgEntry::new("bacon", "github:Canop/bacon", 3_500, "background Rust code checker"),
    PkgEntry::new("watchexec", "github:watchexec/watchexec", 6_500, "executes commands on file changes"),
    PkgEntry::new("sccache", "github:mozilla/sccache", 13_000, "shared compilation cache"),
    PkgEntry::new("typos", "github:crate-ci/typos", 3_500, "source code spell checker"),
    PkgEntry::new("taplo", "github:tamasfe/taplo", 2_500, "TOML toolkit, formatter and LSP"),
    PkgEntry::new("mise", "github:jdx/mise", 15_000, "polyglot dev tools & env manager"),
    PkgEntry::new("typst", "github:typst/typst", 40_000, "modern markup-based typesetting system"),
    PkgEntry::new("hx", "github:helix-editor/helix", 36_000, "post-modern modal text editor"),
    PkgEntry::new("gitui", "github:gitui-org/gitui", 19_000, "blazing fast terminal UI for git"),
    PkgEntry::new("gix", "github:Byron/gitoxide", 10_000, "pure-Rust git implementation"),
    PkgEntry::new("jaq", "github:01mf02/jaq", 2_500, "fast jq clone in Rust"),
    PkgEntry::new("qsv", "github:dathere/qsv", 3_000, "blazing-fast CSV data-wrangling toolkit"),
    PkgEntry::new("bandwhich", "github:imsnif/bandwhich", 11_000, "terminal bandwidth utilization tool"),
    PkgEntry::new("gping", "github:orf/gping", 11_000, "ping with a live graph"),
    PkgEntry::new("trip", "github:fujiapple852/trippy", 5_500, "network diagnostic traceroute & ping"),
    PkgEntry::new("ouch", "github:ouch-org/ouch", 3_500, "painless compression and decompression"),
    PkgEntry::new("sk", "github:lotabout/skim", 5_500, "fuzzy finder in Rust"),
    PkgEntry::new("mdbook", "github:rust-lang/mdBook", 17_000, "create books from markdown files"),
    PkgEntry::new("zola", "github:getzola/zola", 15_000, "fast single-binary static site generator"),
    PkgEntry::new("uv", "github:astral-sh/uv", 48_000, "extremely fast Python package manager"),
    PkgEntry::new("ruff", "github:astral-sh/ruff", 37_000, "extremely fast Python linter & formatter"),
    PkgEntry::new("deno", "github:denoland/deno", 102_000, "modern runtime for JS and TypeScript"),
    PkgEntry::new("reth", "github:paradigmxyz/reth", 4_500, "modular contributor-friendly Ethereum node"),
    PkgEntry::new("blaze", "github:indexable-inc/blaze", 2_000, "instant JIT-first Rust compiler & runtime"),
    PkgEntry::new("nextest", "github:nextest-rs/nextest", 4_000, "next-generation test runner for Rust"),
    PkgEntry::new("binstall", "github:cargo-bins/cargo-binstall", 3_500, "binary installation for Rust crates"),
    PkgEntry::new("presenterm", "github:mfontanini/presenterm", 6_000, "markdown terminal slideshow tool"),
    PkgEntry::new("wezterm", "github:wezterm/wezterm", 20_000, "GPU-accelerated cross-platform terminal"),
    PkgEntry::new("neovide", "github:neovide/neovide", 14_000, "no-nonsense Neovim GUI"),
    PkgEntry::new("vector", "github:vectordotdev/vector", 19_000, "high-performance observability pipeline"),
    PkgEntry::new("jj", "github:jj-vcs/jj", 15_000, "Git-compatible VCS (Jujutsu)"),
    PkgEntry::new("yazi", "github:sxyazi/yazi", 24_000, "blazing fast terminal file manager"),
    PkgEntry::new("fnm", "github:Schniz/fnm", 20_000, "fast and simple Node.js version manager"),
    PkgEntry::new("sg", "github:ast-grep/ast-grep", 9_000, "structural code search, lint and rewrite"),
    PkgEntry::new("difft", "github:Wilfred/difftastic", 22_000, "structural diff that understands syntax"),
    PkgEntry::new("xsv", "github:BurntSushi/xsv", 9_500, "fast CSV command-line toolkit"),
    PkgEntry::new("hexyl", "github:sharkdp/hexyl", 9_500, "command-line hex viewer"),
    PkgEntry::new("pastel", "github:sharkdp/pastel", 6_500, "CLI tool to generate & convert colors"),
    PkgEntry::new("choose", "github:theryangeary/choose", 4_000, "human-friendly fast cut/awk alternative"),
    PkgEntry::new("tldr", "github:tealdeer-rs/tealdeer", 6_000, "very fast tldr client"),
    PkgEntry::new("dysk", "github:Canop/dysk", 2_500, "filesystem usage overview CLI"),
    PkgEntry::new("miniserve", "github:svenstaro/miniserve", 6_500, "CLI tool to serve files over HTTP"),
    PkgEntry::new("bore", "github:ekzhang/bore", 9_500, "modern simple TCP tunnel in Rust"),
    PkgEntry::new("mprocs", "github:pvolok/mprocs", 4_500, "run multiple commands in parallel TUI"),
    PkgEntry::new("pueue", "github:Nukesor/pueue", 5_500, "manage long-running shell commands"),
    PkgEntry::new("kondo", "github:tbillington/kondo", 3_500, "clean build artifacts across projects"),
];

// ---------------------------------------------------------------------------
// Internal helpers
// ---------------------------------------------------------------------------

#[inline]
fn read_u16_le(bytes: &[u8], off: usize) -> Option<u16> {
    let &[a, b, ..] = bytes.get(off..)? else { return None };
    Some(u16::from_le_bytes([a, b]))
}

#[inline]
fn read_u32_le(bytes: &[u8], off: usize) -> Option<u32> {
    let &[a, b, c, d, ..] = bytes.get(off..)? else { return None };
    Some(u32::from_le_bytes([a, b, c, d]))
}

#[inline]
fn slice_pool(pool: &str, off: u32, len: u16) -> Option<&str> {
    let start = usize::try_from(off).ok()?;
    let end = start.checked_add(usize::from(len))?;
    pool.get(start..end)
}

#[inline]
fn strip_prefix_ascii_ci<'a>(haystack: &'a str, prefix: &str) -> Option<&'a str> {
    if starts_with_ascii_ci(haystack, prefix) {
        haystack.get(prefix.len()..)
    } else {
        None
    }
}

#[inline]
pub(crate) fn starts_with_ascii_ci(haystack: &str, prefix: &str) -> bool {
    haystack.get(..prefix.len()).is_some_and(|head| head.eq_ignore_ascii_case(prefix))
}

fn contains_ascii_ci(haystack: &str, needle: &str) -> bool {
    let hb = haystack.as_bytes();
    let nb = needle.as_bytes();
    if nb.is_empty() {
        return true;
    }
    if nb.len() > hb.len() {
        return false;
    }
    let last = hb.len() - nb.len();
    for start in 0..=last {
        if hb.get(start..start + nb.len()).is_some_and(|window| window.eq_ignore_ascii_case(nb)) {
            return true;
        }
    }
    false
}

/// Ranking comparator: higher `score` first, then higher `stars`, then lexicographically smaller `target`.
fn rank_cmp(a: PkgMatch<'_>, b: PkgMatch<'_>) -> Ordering {
    b.score
        .cmp(&a.score)
        .then_with(|| b.entry.stars.cmp(&a.entry.stars))
        .then_with(|| a.entry.target.cmp(b.entry.target))
        .then_with(|| a.entry.alias.cmp(b.entry.alias))
        .then_with(|| a.entry.summary.cmp(b.entry.summary))
}

/// Inserts `item` into top-K sorted slice `out[..*len]` with zero heap allocation.
fn insert_ranked<'a>(out: &mut [PkgMatch<'a>], len: &mut usize, item: PkgMatch<'a>) {
    let Some(&last) = out.last() else { return };
    if *len == out.len() && rank_cmp(item, last) != Ordering::Less {
        return;
    }
    // A later alias may match more strongly. Move it up in place, shifting
    // only the entries between its new rank and the previous match.
    let Some(ranked) = out.get(..*len) else { return };
    let duplicate = ranked.iter().enumerate()
        .find(|(_, m)| m.entry.target.eq_ignore_ascii_case(item.entry.target));
    let end = if let Some((i, &existing)) = duplicate {
        if rank_cmp(item, existing) != Ordering::Less {
            return;
        }
        i
    } else {
        (*len).min(out.len() - 1)
    };
    let Some(prefix) = ranked.get(..end) else { return };
    let pos = prefix.partition_point(|m| rank_cmp(*m, item) != Ordering::Greater);
    let Some(window) = out.get_mut(pos..=end) else { return };
    // The inclusive window always contains at least the insertion slot.
    window.rotate_right(1);
    let Some(first) = window.first_mut() else { return };
    *first = item;
    *len = (*len).max(end + 1);
}

#[cfg(test)]
mod tests {
    use blaze_own::{String as OwnString, testing::heap};

    use super::{
        BUILTIN_SEED, ENTRY_BYTES, HEADER_BYTES, MAGIC, PkgEntry, PkgIndexError, PkgIndexView,
        PkgMatch, VERSION, encode_pkg_index_in, search_builtin, search_view, search_with_overlay,
        write_completion_description, write_stars,
    };

    #[test]
    fn bzix01_encode_decode_roundtrip_full_seed() {
        let h = heap();
        assert!(BUILTIN_SEED.len() >= 60, "curated seed must contain >= 60 real Rust CLIs");

        let encoded = encode_pkg_index_in(BUILTIN_SEED, h.alloc()).expect("encode seed");
        let view = PkgIndexView::open(encoded.as_slice()).expect("open verified BZIX01");
        assert_eq!(view.len(), BUILTIN_SEED.len());

        for (i, &expected) in BUILTIN_SEED.iter().enumerate() {
            let got = view.get(i).expect("entry in bounds");
            assert_eq!(got, expected);
        }
        assert_eq!(view.get(BUILTIN_SEED.len()), None);

        // Empty index roundtrip.
        let empty = encode_pkg_index_in(&[], h.alloc()).expect("encode empty");
        assert_eq!(empty.len(), HEADER_BYTES);
        let empty_view = PkgIndexView::open(empty.as_slice()).expect("open empty");
        assert!(empty_view.is_empty());
        assert_eq!(empty_view.get(0), None);
    }

    #[test]
    fn bzix01_rejects_malformed_inputs_loudly() {
        let h = heap();
        let valid = encode_pkg_index_in(
            &[PkgEntry::new("rg", "github:BurntSushi/ripgrep", 52_000, "fast regex search")],
            h.alloc(),
        )
        .expect("encode");

        // 1. Truncated header.
        assert_eq!(
            PkgIndexView::open(&valid.as_slice()[..10]).err(),
            Some(PkgIndexError::TruncatedHeader { got: 10 })
        );

        // 2. Bad magic.
        let mut bad_magic = valid.as_slice().to_vec();
        bad_magic[0] = b'X';
        assert_eq!(PkgIndexView::open(&bad_magic).err(), Some(PkgIndexError::InvalidMagic));

        // 3. Unsupported version.
        let mut bad_ver = valid.as_slice().to_vec();
        bad_ver[6..8].copy_from_slice(&(VERSION + 1).to_le_bytes());
        assert_eq!(
            PkgIndexView::open(&bad_ver).err(),
            Some(PkgIndexError::UnsupportedVersion { got: VERSION + 1 })
        );

        // 4. Non-zero reserved flags.
        let mut bad_flags = valid.as_slice().to_vec();
        bad_flags[HEADER_BYTES + 18..HEADER_BYTES + 20].copy_from_slice(&1u16.to_le_bytes());
        assert_eq!(
            PkgIndexView::open(&bad_flags).err(),
            Some(PkgIndexError::NonZeroFlags { index: 0, flags: 1 })
        );

        // 5. Length mismatch (extra trailing byte).
        let mut extra = valid.as_slice().to_vec();
        extra.push(0);
        assert!(matches!(
            PkgIndexView::open(&extra).err(),
            Some(PkgIndexError::LengthMismatch { .. })
        ));

        // 6. Out-of-bounds entry offset into pool.
        let mut bad_off = valid.as_slice().to_vec();
        bad_off[HEADER_BYTES + 8..HEADER_BYTES + 12].copy_from_slice(&999u32.to_le_bytes());
        assert_eq!(
            PkgIndexView::open(&bad_off).err(),
            Some(PkgIndexError::EntryOutOfBounds { index: 0 })
        );

        // 7. Invalid UTF-8 in pool.
        let mut bad_utf8 = valid.as_slice().to_vec();
        let last = bad_utf8.len() - 1;
        bad_utf8[last] = 0xFF;
        assert_eq!(PkgIndexView::open(&bad_utf8).err(), Some(PkgIndexError::InvalidUtf8Pool));

        // 8. Mid-UTF-8 char boundary slice (2-byte UTF-8 char '★' = 3 bytes E2 98 85).
        let utf8_entry = encode_pkg_index_in(
            &[PkgEntry::new("x", "github:a/b", 10, "★")],
            h.alloc(),
        )
        .expect("encode utf8");
        let mut split_char = utf8_entry.as_slice().to_vec();
        // Summary len is 3 bytes ("★"); set summary_len = 1 so it splits mid-codepoint.
        split_char[HEADER_BYTES + 16..HEADER_BYTES + 18].copy_from_slice(&1u16.to_le_bytes());
        assert_eq!(
            PkgIndexView::open(&split_char).err(),
            Some(PkgIndexError::EntryOutOfBounds { index: 0 })
        );

        // 9. Empty target rejected both on encode and on decode.
        assert_eq!(
            encode_pkg_index_in(&[PkgEntry::new("x", "", 1, "bad")], h.alloc()).err(),
            Some(PkgIndexError::EmptyTarget { index: 0 })
        );
        let mut zero_target = valid.as_slice().to_vec();
        zero_target[HEADER_BYTES + 6..HEADER_BYTES + 8].copy_from_slice(&0u16.to_le_bytes());
        assert_eq!(
            PkgIndexView::open(&zero_target).err(),
            Some(PkgIndexError::EmptyTarget { index: 0 })
        );

        // 10. Excessive count rejected before multiplying/indexing.
        let mut huge_count = [0u8; HEADER_BYTES];
        huge_count[0..6].copy_from_slice(MAGIC);
        huge_count[6..8].copy_from_slice(&VERSION.to_le_bytes());
        huge_count[8..12].copy_from_slice(&100_000u32.to_le_bytes());
        assert_eq!(
            PkgIndexView::open(&huge_count).err(),
            Some(PkgIndexError::TooManyEntries { count: 100_000 })
        );
        assert_eq!(ENTRY_BYTES, 24);
    }

    #[test]
    fn prefix_and_alias_ranking_matches_expected_targets() {
        let mut out = [PkgMatch::EMPTY; 8];

        // Exact alias: `rg` -> BurntSushi/ripgrep #1.
        let n = search_builtin("rg", &mut out);
        assert!(n >= 1);
        assert_eq!(out[0].entry.target, "github:BurntSushi/ripgrep");
        assert_eq!(out[0].score, 10);

        // Repo prefix: `ripg` -> BurntSushi/ripgrep #1.
        let n = search_builtin("ripg", &mut out);
        assert!(n >= 1);
        assert_eq!(out[0].entry.target, "github:BurntSushi/ripgrep");

        // Optional `github:` prefix: `github:ripg` -> BurntSushi/ripgrep #1.
        let n = search_builtin("github:ripg", &mut out);
        assert!(n >= 1);
        assert_eq!(out[0].entry.target, "github:BurntSushi/ripgrep");

        // Optional `~` prefix: `~fd` -> sharkdp/fd #1.
        let n = search_builtin("~fd", &mut out);
        assert!(n >= 1);
        assert_eq!(out[0].entry.target, "github:sharkdp/fd");
        assert_eq!(out[0].score, 10);

        // Other classic binary aliases: `hx`, `nu`, `btm`, `gix`, `sk`, `trip`.
        for (query, expected_target) in [
            ("hx", "github:helix-editor/helix"),
            ("helix", "github:helix-editor/helix"),
            ("nu", "github:nushell/nushell"),
            ("nushell", "github:nushell/nushell"),
            ("btm", "github:ClementTsang/bottom"),
            ("gix", "github:Byron/gitoxide"),
            ("sk", "github:lotabout/skim"),
            ("trip", "github:fujiapple852/trippy"),
            ("sharkdp/f", "github:sharkdp/fd"),
        ] {
            let k = search_builtin(query, &mut out);
            assert!(k >= 1, "expected match for `{query}`");
            assert_eq!(out[0].entry.target, expected_target, "wrong top match for `{query}`");
        }

        // Empty query returns top-K sorted by stars descending.
        let k = search_builtin("", &mut out);
        assert_eq!(k, out.len());
        assert_eq!(out[0].entry.target, "github:denoland/deno");
        for w in out[..k].windows(2) {
            assert!(w[0].entry.stars >= w[1].entry.stars);
        }
    }

    #[test]
    fn best_alias_for_each_target_is_independent_of_output_capacity() {
        let entries = [
            PkgEntry::new("toolbox", "github:user/a", 10, ""),
            PkgEntry::new("tools", "github:user/b", 20, ""),
            PkgEntry::new("tool", "github:USER/A", 1, ""),
            PkgEntry::new("toolkit", "github:user/c", 5, ""),
        ];
        let encoded = encode_pkg_index_in(&entries, heap().alloc()).expect("encode aliases");
        let view = PkgIndexView::open(encoded.as_slice()).expect("open aliases");
        let mut full = [PkgMatch::EMPTY; 4];
        assert_eq!(search_view(view, "tool", &mut full), 3);
        assert_eq!(full[0].entry, entries[2]);
        assert_eq!(full[1].entry, entries[1]);
        assert_eq!(full[2].entry, entries[3]);
        for cap in 0..4 {
            let mut small = [PkgMatch::EMPTY; 4];
            assert_eq!(search_view(view, "tool", &mut small[..cap]), cap);
            assert_eq!(&small[..cap], &full[..cap]);
        }
    }

    #[test]
    fn overlay_merges_and_overrides_builtin_seed() {
        let h = heap();
        let overlay_entries = [
            // Override ripgrep with higher star count & custom summary.
            PkgEntry::new("rg", "github:BurntSushi/ripgrep", 99_000, "live cdn ripgrep"),
            // Brand-new package not in built-in seed.
            PkgEntry::new("mycli", "github:acme/mycli", 7_700, "custom live tool"),
        ];
        let buf = encode_pkg_index_in(&overlay_entries, h.alloc()).expect("encode overlay");
        let view = PkgIndexView::open(buf.as_slice()).expect("open overlay");

        let mut out = [PkgMatch::EMPTY; 8];
        let n = search_view(view, "mycli", &mut out);
        assert_eq!(n, 1);
        assert_eq!(out[0].entry.target, "github:acme/mycli");

        // Merged search returns updated ripgrep ONCE (no duplicate from built-in seed).
        let n = search_with_overlay(Some(view), "rg", &mut out);
        assert!(n >= 1);
        assert_eq!(out[0].entry.target, "github:BurntSushi/ripgrep");
        assert_eq!(out[0].entry.stars, 99_000);
        assert_eq!(out[0].entry.summary, "live cdn ripgrep");
        let rg_count = out[..n]
            .iter()
            .filter(|m| m.entry.target == "github:BurntSushi/ripgrep")
            .count();
        assert_eq!(rg_count, 1, "overlay must override seed without duplicates");

        // Built-in seed entries not in overlay remain searchable.
        let n = search_with_overlay(Some(view), "fd", &mut out);
        assert!(n >= 1);
        assert_eq!(out[0].entry.target, "github:sharkdp/fd");
    }

    #[test]
    fn star_and_description_formatting() {
        let h = heap();
        let mut s = OwnString::new_in(h.alloc());
        write_stars(52_000, &mut s).expect("fmt");
        assert_eq!(s.as_str(), "52k★");

        s.clear();
        write_stars(6_500, &mut s).expect("fmt");
        assert_eq!(s.as_str(), "6.5k★");

        s.clear();
        write_stars(420, &mut s).expect("fmt");
        assert_eq!(s.as_str(), "420★");

        s.clear();
        write_completion_description(
            PkgEntry::new("rg", "github:BurntSushi/ripgrep", 52_000, "fast regex search"),
            &mut s,
        )
        .expect("desc");
        assert_eq!(s.as_str(), "52k★ fast regex search (rg)");

        s.clear();
        write_completion_description(
            PkgEntry::new("fd", "github:sharkdp/fd", 36_000, "fast find alternative"),
            &mut s,
        )
        .expect("desc");
        assert_eq!(s.as_str(), "36k★ fast find alternative");
    }
}

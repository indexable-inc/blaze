//! The lexer's stage 1 (simdjson's): byte classes 64 at a time, as bitmaps.
//!
//! [`CLASS`] gives every byte six classes: an ASCII identifier byte (`[A-Za-z0-9_]`), ASCII
//! whitespace (`\t\n\x0B\x0C\r `), `\n`, `"` or `\`, `/` or `*`, and a special first byte (one
//! whose token needs more than its run: a digit, `"#'/\` and `` ` ``, a control byte that is not
//! whitespace, DEL, and every byte of 0x80 or more). A kernel turns 64 bytes into the six
//! bitmaps ([`Raw`]), and [`finish`] into a [`Block`]: where a token may start (the first byte
//! of an identifier or whitespace run and every other byte), which of those starts are special,
//! and the `\n`, quote and `/`-or-`*` bitmaps the comments and strings are found by.
//!
//! One kernel is compiled in, chosen by `target_feature` when the crate is built: AVX-512 VBMI
//! (the 128-entry class table in two registers, one `vpermi2b` and six `vptestmb` per 64 bytes),
//! AVX2 (simdjson's nibble tables, four `pshufb` per 32 bytes), SSE2 (compares, for x86-64
//! built without AVX2), NEON (the 128-entry table, two `tbx` lookups), and for other targets the
//! table a byte at a time. Every kernel gives the bitmaps the table gives: the tests run each
//! one the CPU has against [`raw_scalar`] on every length and alignment.
//!
//! The crate's unsafe module for the lexer (compiler/src/rust/unsafe.md): the vector loads
//! and the calls of `target_feature` functions. The safe reference is [`raw_scalar`].

/// A [`Block`]'s words.
pub(super) const START: usize = 0;
pub(super) const SPECIAL: usize = 1;
pub(super) const NEWLINE: usize = 2;
pub(super) const QUOTE: usize = 3;
pub(super) const SLASH_STAR: usize = 4;

/// The classes of 64 bytes, a bit per byte: [`START`], [`SPECIAL`] (a subset of it),
/// [`NEWLINE`], [`QUOTE`] (`"` or `\`) and [`SLASH_STAR`]. Interleaved, so a step of the lexer
/// reads what it needs of a block from one or two cache lines.
pub(super) type Block = [u64; 5];

const _: () = assert!(size_of::<Block>() == 40, "40 bytes of classes per 64 of text");

/// A kernel's bitmaps of 64 bytes: word `k` has bit `i` set when byte `i` has [`CLASS`] bit
/// `1 << k`.
pub(super) type Raw = [u64; 6];

const IDENT_BIT: u8 = 1 << 0;
const SPACE_BIT: u8 = 1 << 1;
const NEWLINE_BIT: u8 = 1 << 2;
const QUOTE_BIT: u8 = 1 << 3;
const SLASH_STAR_BIT: u8 = 1 << 4;
const SPECIAL_BIT: u8 = 1 << 5;

const R_IDENT: usize = 0;
const R_SPACE: usize = 1;
const R_NEWLINE: usize = 2;
const R_QUOTE: usize = 3;
const R_SLASH_STAR: usize = 4;
const R_SPECIAL: usize = 5;

/// The one-byte tokens `rustc_lexer` lexes from their byte alone: all its punctuation but `#`
/// (`#"` and `##`) and `/` (comments).
pub(super) const SIMPLE_PUNCT: &[u8; 25] = b";,.(){}[]@~?:$=!<>-&|+*^%";

/// The classes of each byte, bit `1 << k` for [`Raw`] word `k`.
pub(super) const CLASS: [u8; 256] = {
    let mut table = [0u8; 256];
    let mut b = 0usize;
    while b < 256 {
        let c = b.to_le_bytes()[0];
        let ident = c.is_ascii_alphanumeric() || c == b'_';
        let space = matches!(c, b'\t' | b'\n' | 0x0B | 0x0C | b'\r' | b' ');
        let mut punct = false;
        let mut i = 0;
        while i < SIMPLE_PUNCT.len() {
            punct |= SIMPLE_PUNCT[i] == c;
            i += 1;
        }
        let simple_first = c.is_ascii_alphabetic() || c == b'_' || space || punct;
        if ident {
            table[b] |= IDENT_BIT;
        }
        if space {
            table[b] |= SPACE_BIT;
        }
        if c == b'\n' {
            table[b] |= NEWLINE_BIT;
        }
        if c == b'"' || c == b'\\' {
            table[b] |= QUOTE_BIT;
        }
        if c == b'/' || c == b'*' {
            table[b] |= SLASH_STAR_BIT;
        }
        if !simple_first {
            table[b] |= SPECIAL_BIT;
        }
        b += 1;
    }
    table
};

/// [`CLASS`] as simdjson's nibble tables, for kernels whose table lookup is 16 entries wide
/// (`pshufb`): each class is a union of rectangles, a set of low nibbles times a set of high
/// nibbles, and each rectangle a bit of table A or B. A byte's bits in a table are its low
/// nibble's entry and its high nibble's. Fifteen rectangles: (low nibbles, high nibbles, table,
/// bit).
const RECTANGLES: [(u16, u16, usize, u8); 15] = [
    (0x03FF, 1 << 3, 0, 0),                              // 0-9
    (0xFFFE, 1 << 4 | 1 << 6, 0, 1),                     // A-O, a-o
    (0x07FF, 1 << 5 | 1 << 7, 0, 2),                     // P-Z, p-z
    (1 << 0xF, 1 << 5, 0, 3),                            // _
    (0x3E00, 1 << 0, 0, 4),                              // \t \n \x0B \x0C \r
    (1 << 0, 1 << 2, 0, 5),                              // space
    (1 << 0xA, 1 << 0, 0, 6),                            // \n
    (1 << 2, 1 << 2, 0, 7),                              // "
    (1 << 0xC, 1 << 5, 1, 0),                            // \
    (1 << 0xA | 1 << 0xF, 1 << 2, 1, 1),                 // * /
    (0xC1FF, 1 << 0, 1, 2),                              // 0x00-0x08, 0x0E, 0x0F
    (0xFFFF, 0xFF02, 1, 3),                              // 0x10-0x1F, 0x80-0xFF
    (1 << 2 | 1 << 3 | 1 << 7 | 1 << 0xF, 1 << 2, 1, 4), // " # ' /
    (1 << 0, 1 << 6, 1, 5),                              // `
    (1 << 0xF, 1 << 7, 1, 6),                            // DEL
];

/// The tables: A by low nibble, A by high nibble, B by low nibble, B by high nibble.
const NIBBLES: [[u8; 16]; 4] = {
    let mut tables = [[0u8; 16]; 4];
    let mut r = 0;
    while r < RECTANGLES.len() {
        let (low, high, table, bit) = RECTANGLES[r];
        let mut n = 0;
        while n < 16 {
            if (low >> n) & 1 != 0 {
                tables[2 * table][n] |= 1 << bit;
            }
            if (high >> n) & 1 != 0 {
                tables[2 * table + 1][n] |= 1 << bit;
            }
            n += 1;
        }
        r += 1;
    }
    tables
};

/// The bits of tables A and B that make each class, in [`Raw`] order.
const NIBBLE_CLASSES: [(u8, u8); 6] =
    [(0x0F, 0), (0x30, 0), (0x40, 0), (0x80, 0x01), (0, 0x02), (0x01, 0x7D)];

const _: () = {
    let mut b = 0usize;
    while b < 256 {
        let a = NIBBLES[0][b & 15] & NIBBLES[1][b >> 4];
        let other = NIBBLES[2][b & 15] & NIBBLES[3][b >> 4];
        let mut k = 0;
        while k < 6 {
            let (in_a, in_b) = NIBBLE_CLASSES[k];
            let has = (a & in_a) | (other & in_b) != 0;
            assert!(has == ((CLASS[b] >> k) & 1 != 0), "the nibble tables give the class table");
            k += 1;
        }
        b += 1;
    }
};

/// Whether a token starting with `b` is lexed by its run alone (an identifier, whitespace or
/// one-byte punctuation), not by [`super::scan::special`].
#[inline]
pub(super) fn is_simple_first(b: u8) -> bool {
    CLASS[usize::from(b)] & SPECIAL_BIT == 0
}

/// The classes of 64 bytes or fewer, one byte at a time: the reference every kernel matches.
pub(super) fn raw_scalar(bytes: &[u8]) -> Raw {
    debug_assert!(bytes.len() <= 64);
    let mut out = [0u64; 6];
    for (i, &b) in bytes.iter().enumerate() {
        let class = u64::from(CLASS[usize::from(b)]);
        for (k, word) in out.iter_mut().enumerate() {
            *word |= ((class >> k) & 1) << i;
        }
    }
    out
}

/// The number of 64-byte input blocks held in the L1-resident streaming ring: 4 × 64 B = 256 B
/// of source text classified per batch, amortizing SIMD lookup table loads 4× with zero heap
/// allocation and zero L2/DRAM round-trip.
pub(super) const RING_BLOCKS: usize = 4;

/// A [`Block`] from a kernel's bitmaps. `carry` is the last byte of the block before in an
/// identifier run and in a whitespace run, and becomes this block's.
#[inline(always)]
fn finish(raw: Raw, carry: &mut (u64, u64)) -> Block {
    let (ident, space) = (raw[R_IDENT], raw[R_SPACE]);
    let runs = (ident & !(ident << 1 | carry.0)) | (space & !(space << 1 | carry.1));
    let start = runs | !(ident | space);
    *carry = (ident >> 63, space >> 63);
    [start, start & raw[R_SPECIAL], raw[R_NEWLINE], raw[R_QUOTE], raw[R_SLASH_STAR]]
}

/// The tail block for the remaining `rest.len() < 64` bytes at the end of the text: bits past
/// the text's end are set in every search word so every scan stops at the end.
#[inline]
fn finish_tail(rest: &[u8], carry: &mut (u64, u64)) -> Block {
    let mut tail = raw_scalar(rest);
    // `rest` is shorter than 64 bytes, so the shift is in range.
    let past = !0u64 << rest.len();
    tail[R_IDENT] &= !past;
    tail[R_SPACE] &= !past;
    for class in [R_NEWLINE, R_QUOTE, R_SLASH_STAR, R_SPECIAL] {
        tail[class] |= past;
    }
    finish(tail, carry)
}

/// Classifies 4 consecutive full 64-byte blocks (256 B) into `out`, hoisting SIMD table loads
/// across the whole batch.
#[cfg(all(target_arch = "aarch64", target_feature = "neon"))]
#[inline(always)]
fn fill_batch4(batch: &[u8; 256], carry: &mut (u64, u64), out: &mut [Block; RING_BLOCKS]) {
    // SAFETY: the crate is built for NEON, the `cfg` above.
    unsafe { arm::fill_batch4_neon(batch, carry, out) }
}

#[cfg(all(target_arch = "x86_64", target_feature = "avx512bw", target_feature = "avx512vbmi"))]
#[inline(always)]
fn fill_batch4(batch: &[u8; 256], carry: &mut (u64, u64), out: &mut [Block; RING_BLOCKS]) {
    // SAFETY: the crate is built for AVX-512BW and VBMI, the `cfg` above.
    unsafe { x86::fill_batch4_avx512(batch, carry, out) }
}

#[cfg(all(
    target_arch = "x86_64",
    target_feature = "avx2",
    not(all(target_feature = "avx512bw", target_feature = "avx512vbmi"))
))]
#[inline(always)]
fn fill_batch4(batch: &[u8; 256], carry: &mut (u64, u64), out: &mut [Block; RING_BLOCKS]) {
    // SAFETY: the crate is built for AVX2, the `cfg` above.
    unsafe { x86::fill_batch4_avx2(batch, carry, out) }
}

#[cfg(not(any(
    all(target_arch = "aarch64", target_feature = "neon"),
    all(target_arch = "x86_64", target_feature = "avx2"),
    all(target_arch = "x86_64", target_feature = "avx512bw", target_feature = "avx512vbmi"),
)))]
#[inline(always)]
fn fill_batch4(batch: &[u8; 256], carry: &mut (u64, u64), out: &mut [Block; RING_BLOCKS]) {
    for (slot, chunk) in out.iter_mut().zip(batch.chunks_exact(64).map_while(crate::byte_prefix::<64>)) {
        *slot = finish(raw_block(chunk), carry);
    }
}

/// The kernel this build has, by name, for the benchmark's bound.
#[cfg(all(target_arch = "x86_64", target_feature = "avx512bw", target_feature = "avx512vbmi"))]
pub(super) const KERNEL: &str = "avx512vbmi";
#[cfg(all(
    target_arch = "x86_64",
    target_feature = "avx2",
    not(all(target_feature = "avx512bw", target_feature = "avx512vbmi"))
))]
pub(super) const KERNEL: &str = "avx2";
#[cfg(all(target_arch = "x86_64", target_feature = "sse2", not(target_feature = "avx2")))]
pub(super) const KERNEL: &str = "sse2";
#[cfg(all(target_arch = "aarch64", target_feature = "neon"))]
pub(super) const KERNEL: &str = "neon";
#[cfg(not(any(
    all(target_arch = "x86_64", target_feature = "sse2"),
    all(target_arch = "aarch64", target_feature = "neon"),
)))]
pub(super) const KERNEL: &str = "scalar";

/// The kernel this build has (see [`KERNEL`]).
#[cfg(all(target_arch = "x86_64", target_feature = "avx512bw", target_feature = "avx512vbmi"))]
#[inline(always)]
fn raw_block(chunk: &[u8; 64]) -> Raw {
    // SAFETY: the crate is built for AVX-512BW and VBMI, the `cfg` above.
    unsafe { x86::raw_avx512(chunk) }
}
#[cfg(all(
    target_arch = "x86_64",
    target_feature = "avx2",
    not(all(target_feature = "avx512bw", target_feature = "avx512vbmi"))
))]
#[inline(always)]
fn raw_block(chunk: &[u8; 64]) -> Raw {
    // SAFETY: the crate is built for AVX2, the `cfg` above.
    unsafe { x86::raw_avx2(chunk) }
}
#[cfg(all(target_arch = "x86_64", target_feature = "sse2", not(target_feature = "avx2")))]
#[inline(always)]
fn raw_block(chunk: &[u8; 64]) -> Raw {
    // SAFETY: this target explicitly enables SSE2, including OS support for XMM state.
    unsafe { x86::raw_sse2(chunk) }
}
#[cfg(all(target_arch = "aarch64", target_feature = "neon"))]
#[inline(always)]
fn raw_block(chunk: &[u8; 64]) -> Raw {
    // SAFETY: the crate is built for NEON, the `cfg` above.
    unsafe { arm::raw_neon(chunk) }
}
#[cfg(not(any(
    all(target_arch = "x86_64", target_feature = "sse2"),
    all(target_arch = "aarch64", target_feature = "neon"),
)))]
#[inline(always)]
fn raw_block(chunk: &[u8; 64]) -> Raw {
    raw_scalar(chunk)
}

/// Every kernel this CPU can run, the scalar one first, for the differential tests.
#[cfg(test)]
pub(super) fn kernels() -> Vec<(&'static str, fn(&[u8; 64]) -> Raw)> {
    let mut out: Vec<(&'static str, fn(&[u8; 64]) -> Raw)> = vec![("scalar", |c| raw_scalar(c))];
    #[cfg(target_arch = "x86_64")]
    {
        if is_x86_feature_detected!("sse2") {
            // SAFETY: listed only after SSE2 was detected.
            out.push(("sse2", |c| unsafe { x86::raw_sse2(c) }));
        }
        if is_x86_feature_detected!("avx2") {
            // SAFETY: listed only after `avx2` was detected.
            out.push(("avx2", |c| unsafe { x86::raw_avx2(c) }));
        }
        if is_x86_feature_detected!("avx512bw") && is_x86_feature_detected!("avx512vbmi") {
            // SAFETY: listed only after `avx512bw` and `avx512vbmi` were detected.
            out.push(("avx512vbmi", |c| unsafe { x86::raw_avx512(c) }));
        }
    }
    #[cfg(target_arch = "aarch64")]
    if std::arch::is_aarch64_feature_detected!("neon") {
        // SAFETY: listed only after `neon` was detected.
        out.push(("neon", |c| unsafe { arm::raw_neon(c) }));
    }
    out
}

/// Streaming stage-1 byte classifier backed by an L1-resident 4-block ring (4 × 64 B = 256 B of
/// input text per batch).
///
/// Instead of writing a whole-file `Block` array (`40 B / 64 B`) to heap before stage-2 scanning
/// begins, blocks are classified on demand into a stack-resident `[Block; 4]` ring. Bits past the
/// text's end are set in every search word of the tail block, so every search stops at the end.
/// Backward seeks (such as a refused outline body) refill in O(1) from the single carry byte
/// `bytes[block * 64 - 1]`.
#[repr(C, align(64))]
pub(super) struct Classes<'a> {
    ring: [Block; RING_BLOCKS],
    bytes: &'a [u8],
    /// Block index currently stored in `ring[0]`.
    base: usize,
    /// Number of valid consecutive blocks in `ring[0..len]` (`0..=RING_BLOCKS`).
    len: usize,
    /// Custom kernel override used only by differential tests.
    #[cfg(test)]
    kernel: Option<fn(&[u8; 64]) -> Raw>,
    /// Whether the text may hold a CR, asked once per text by the lexer ([`Classes::bare_cr`]):
    /// nearly no file does, and then no string or comment token asks.
    pub(super) cr: bool,
}

impl<'a> Classes<'a> {
    /// A streaming classifier over `bytes` with zero heap allocation.
    #[inline]
    pub(super) fn new(bytes: &'a [u8], cr: bool) -> Classes<'a> {
        Classes {
            ring: [[0; 5]; RING_BLOCKS],
            bytes,
            base: 0,
            len: 0,
            #[cfg(test)]
            kernel: None,
            cr,
        }
    }

    #[cfg(test)]
    pub(super) fn with(bytes: &'a [u8], kernel: fn(&[u8; 64]) -> Raw, cr: bool) -> Classes<'a> {
        Classes { ring: [[0; 5]; RING_BLOCKS], bytes, base: 0, len: 0, kernel: Some(kernel), cr }
    }

    /// Returns the classified [`Block`] for `block`, serving hits directly out of the L1 ring and
    /// refilling up to 4 consecutive blocks (256 B) on a miss.
    #[inline(always)]
    pub(super) fn block(&mut self, block: usize) -> &Block {
        let idx = block.wrapping_sub(self.base);
        if idx < self.len {
            return &self.ring[idx];
        }
        self.refill(block);
        &self.ring[0]
    }

    /// Refills the ring starting at `block` with up to [`RING_BLOCKS`] consecutive blocks.
    #[inline(never)]
    fn refill(&mut self, block: usize) {
        let mut carry = if block == 0 {
            (0u64, 0u64)
        } else {
            let prev = CLASS[usize::from(self.bytes[block * 64 - 1])];
            (u64::from(prev & IDENT_BIT), u64::from((prev & SPACE_BIT) >> 1))
        };
        let full_chunks = self.bytes.len() / 64;
        let total_blocks = full_chunks + 1;
        let count = (total_blocks - block).min(RING_BLOCKS);
        self.base = block;
        self.len = count;

        let remaining = &self.bytes[block * 64..];
        #[cfg(test)]
        if let Some(kernel) = self.kernel {
            self.fill_blocks(remaining, carry, kernel);
            return;
        }

        if let Some(batch) = crate::byte_prefix::<256>(remaining) {
            fill_batch4(batch, &mut carry, &mut self.ring);
            return;
        }
        self.fill_blocks(remaining, carry, raw_block);
    }

    #[inline(always)]
    fn fill_blocks(
        &mut self,
        remaining: &[u8],
        mut carry: (u64, u64),
        kernel: impl Fn(&[u8; 64]) -> Raw,
    ) {
        let chunks = remaining.chunks_exact(64);
        let count = chunks.len();
        let rest = chunks.remainder();
        for (slot, chunk) in self.ring.iter_mut().zip(chunks.map_while(crate::byte_prefix::<64>)) {
            *slot = finish(kernel(chunk), &mut carry);
        }
        if count < RING_BLOCKS {
            self.ring[count] = finish_tail(rest, &mut carry);
        }
    }

    /// Whether `bytes[range]` holds a bare CR ([`crate::line_break::has_bare_cr`]): `false` at
    /// once for a text with no CR, the one scan for it made when the classes were.
    #[inline]
    pub(super) fn bare_cr(&self, bytes: &[u8], range: core::ops::Range<usize>) -> bool {
        self.cr && crate::line_break::has_bare_cr(bytes, range)
    }

    /// The first offset at or after `at` (at most the text's length) with a bit in `class`;
    /// the text's length at the latest.
    #[inline]
    pub(super) fn next_bit(&mut self, class: usize, at: usize) -> usize {
        let mut block = at / 64;
        let found = self.block(block)[class] >> (at % 64);
        if found != 0 {
            return at + crate::wide(found.trailing_zeros());
        }
        loop {
            block += 1;
            let found = self.block(block)[class];
            if found != 0 {
                return block * 64 + crate::wide(found.trailing_zeros());
            }
        }
    }

    /// The first offset after `at` (below the text's length) where a token may start: the end
    /// of the identifier or whitespace run `at` is in, or `at + 1` after any other byte.
    #[inline]
    pub(super) fn next_start(&mut self, at: usize) -> usize {
        self.next_bit(START, at + 1)
    }
}

/// Build only the selected kernel in production and all raw kernels for differential tests.
#[cfg(all(target_arch = "x86_64", any(test, target_feature = "sse2")))]
mod x86 {
    #[cfg(any(test, all(target_feature = "sse2", not(target_feature = "avx2"))))]
    use core::arch::x86_64::{
        __m128i, _mm_andnot_si128, _mm_cmpeq_epi8, _mm_min_epu8, _mm_movemask_epi8,
        _mm_or_si128, _mm_set1_epi8, _mm_sub_epi8,
    };
    #[cfg(any(test, not(all(
        target_feature = "avx2", target_feature = "avx512bw", target_feature = "avx512vbmi"
    ))))]
    use core::arch::x86_64::_mm_loadu_si128;
    #[cfg(any(test, all(target_feature = "avx2", not(all(target_feature = "avx512bw", target_feature = "avx512vbmi")))))]
    use core::arch::x86_64::{
        __m256i, _mm256_and_si256, _mm256_broadcastsi128_si256, _mm256_cmpeq_epi8,
        _mm256_loadu_si256, _mm256_movemask_epi8, _mm256_or_si256, _mm256_set1_epi8,
        _mm256_setzero_si256, _mm256_shuffle_epi8, _mm256_srli_epi16,
    };
    #[cfg(any(test, all(target_feature = "avx512bw", target_feature = "avx512vbmi")))]
    use core::arch::x86_64::{
        __m512i, _mm512_loadu_si512, _mm512_mask_mov_epi8, _mm512_movepi8_mask,
        _mm512_permutex2var_epi8, _mm512_set1_epi8, _mm512_test_epi8_mask,
    };

    use super::Raw;
    #[cfg(target_feature = "avx2")]
    use super::{Block, RING_BLOCKS, finish};
    #[cfg(any(test, all(target_feature = "avx2", not(all(target_feature = "avx512bw", target_feature = "avx512vbmi")))))]
    use super::{NIBBLE_CLASSES, NIBBLES};
    #[cfg(any(test, all(target_feature = "avx512bw", target_feature = "avx512vbmi")))]
    use super::{CLASS, R_IDENT, R_NEWLINE, R_QUOTE, R_SLASH_STAR, R_SPACE, R_SPECIAL, SPECIAL_BIT};

    /// `x <= k` per unsigned byte, as 0xFF or 0.
    #[cfg(any(test, all(target_feature = "sse2", not(target_feature = "avx2"))))]
    #[target_feature(enable = "sse2")]
    #[inline]
    fn le_sse2(x: __m128i, k: u8) -> __m128i {
        _mm_cmpeq_epi8(_mm_min_epu8(x, _mm_set1_epi8(i8::from_ne_bytes([k]))), x)
    }

    #[cfg(any(test, all(target_feature = "sse2", not(target_feature = "avx2"))))]
    #[target_feature(enable = "sse2")]
    #[inline]
    fn eq_sse2(x: __m128i, k: u8) -> __m128i {
        _mm_cmpeq_epi8(x, _mm_set1_epi8(i8::from_ne_bytes([k])))
    }

    /// The six classes of 16 bytes, a bit per byte.
    #[cfg(any(test, all(target_feature = "sse2", not(target_feature = "avx2"))))]
    #[target_feature(enable = "sse2")]
    #[inline]
    fn quarter_sse2(v: __m128i) -> [u32; 6] {
        let alpha = le_sse2(
            _mm_sub_epi8(_mm_or_si128(v, _mm_set1_epi8(0x20)), _mm_set1_epi8(i8::from_ne_bytes([b'a']))),
            25,
        );
        let digit = le_sse2(_mm_sub_epi8(v, _mm_set1_epi8(i8::from_ne_bytes([b'0']))), 9);
        let ident = _mm_or_si128(_mm_or_si128(alpha, digit), eq_sse2(v, b'_'));
        let blank =
            _mm_or_si128(le_sse2(_mm_sub_epi8(v, _mm_set1_epi8(i8::from_ne_bytes([b'\t']))), 4), eq_sse2(v, b' '));
        let (dquote, backslash, slash) = (eq_sse2(v, b'"'), eq_sse2(v, b'\\'), eq_sse2(v, b'/'));
        let quote = _mm_or_si128(dquote, backslash);
        let slash_star = _mm_or_si128(slash, eq_sse2(v, b'*'));
        let control = _mm_andnot_si128(blank, _mm_or_si128(le_sse2(v, 0x1F), eq_sse2(v, 0x7F)));
        let marks = _mm_or_si128(
            _mm_or_si128(eq_sse2(v, b'#'), eq_sse2(v, b'\'')),
            _mm_or_si128(eq_sse2(v, b'`'), _mm_or_si128(quote, slash)),
        );
        let special = _mm_or_si128(_mm_or_si128(digit, control), marks);
        [
            u32::from_ne_bytes(_mm_movemask_epi8(ident).to_ne_bytes()),
            u32::from_ne_bytes(_mm_movemask_epi8(blank).to_ne_bytes()),
            u32::from_ne_bytes(_mm_movemask_epi8(eq_sse2(v, b'\n')).to_ne_bytes()),
            u32::from_ne_bytes(_mm_movemask_epi8(quote).to_ne_bytes()),
            u32::from_ne_bytes(_mm_movemask_epi8(slash_star).to_ne_bytes()),
            // A byte of 0x80 or more has its top bit set: `movemask` of the byte itself.
            u32::from_ne_bytes((_mm_movemask_epi8(special) | _mm_movemask_epi8(v)).to_ne_bytes()),
        ]
    }

    /// [`super::raw_scalar`] on SSE2, 16 bytes per compare.
    #[cfg(any(test, all(target_feature = "sse2", not(target_feature = "avx2"))))]
    #[target_feature(enable = "sse2")]
    pub(super) fn raw_sse2(chunk: &[u8; 64]) -> Raw {
        let mut out = [0u64; 6];
        for (q, quarter) in chunk.chunks_exact(16).enumerate() {
            // SAFETY: `quarter` is 16 readable bytes, the load's width, and `loadu` has no
            // alignment requirement.
            let v = unsafe { _mm_loadu_si128(quarter.as_ptr().cast()) };
            for (word, bits) in out.iter_mut().zip(quarter_sse2(v)) {
                *word |= u64::from(bits) << (16 * q);
            }
        }
        out
    }

    /// A nibble table in both 128-bit lanes, as `pshufb` looks up within a lane.
    #[cfg(any(test, all(target_feature = "avx2", not(all(target_feature = "avx512bw", target_feature = "avx512vbmi")))))]
    #[target_feature(enable = "avx2")]
    #[inline]
    fn table_avx2(table: &[u8; 16]) -> __m256i {
        // SAFETY: `table` is 16 readable bytes, the load's width, and `loadu` has no alignment
        // requirement.
        _mm256_broadcastsi128_si256(unsafe { _mm_loadu_si128(table.as_ptr().cast()) })
    }

    /// The bytes with a bit of `in_a` in `a` or of `in_b` in `b`, a bit per byte.
    #[cfg(any(test, all(target_feature = "avx2", not(all(target_feature = "avx512bw", target_feature = "avx512vbmi")))))]
    #[target_feature(enable = "avx2")]
    #[inline]
    fn any_avx2(a: __m256i, b: __m256i, (in_a, in_b): (u8, u8)) -> u32 {
        let hits = _mm256_or_si256(
            _mm256_and_si256(a, _mm256_set1_epi8(i8::from_ne_bytes([in_a]))),
            _mm256_and_si256(b, _mm256_set1_epi8(i8::from_ne_bytes([in_b]))),
        );
        let mask = _mm256_movemask_epi8(_mm256_cmpeq_epi8(hits, _mm256_setzero_si256()));
        !u32::from_ne_bytes(mask.to_ne_bytes())
    }

    /// The six classes of 32 bytes, a bit per byte: tables A and B by each byte's two nibbles.
    #[cfg(any(test, all(target_feature = "avx2", not(all(target_feature = "avx512bw", target_feature = "avx512vbmi")))))]
    #[target_feature(enable = "avx2")]
    #[inline]
    fn half_avx2(v: __m256i, tables: &[__m256i; 4]) -> [u32; 6] {
        let nibble = _mm256_set1_epi8(0x0F);
        let low = _mm256_and_si256(v, nibble);
        let high = _mm256_and_si256(_mm256_srli_epi16::<4>(v), nibble);
        let a = _mm256_and_si256(
            _mm256_shuffle_epi8(tables[0], low),
            _mm256_shuffle_epi8(tables[1], high),
        );
        let b = _mm256_and_si256(
            _mm256_shuffle_epi8(tables[2], low),
            _mm256_shuffle_epi8(tables[3], high),
        );
        let mut out = [0u32; 6];
        for (word, &class) in out.iter_mut().zip(&NIBBLE_CLASSES) {
            *word = any_avx2(a, b, class);
        }
        out
    }

    /// [`super::raw_scalar`] on AVX2 by [`NIBBLES`], 32 bytes per lookup.
    #[cfg(any(test, all(target_feature = "avx2", not(all(target_feature = "avx512bw", target_feature = "avx512vbmi")))))]
    #[target_feature(enable = "avx2")]
    pub(super) fn raw_avx2(chunk: &[u8; 64]) -> Raw {
        let tables = [
            table_avx2(&NIBBLES[0]),
            table_avx2(&NIBBLES[1]),
            table_avx2(&NIBBLES[2]),
            table_avx2(&NIBBLES[3]),
        ];
        let halves = chunk.split_at(32);
        // SAFETY: `halves.0` and `halves.1` are 32 readable bytes each, the load's width, and
        // `loadu` has no alignment requirement.
        let (low, high) = unsafe {
            (
                _mm256_loadu_si256(halves.0.as_ptr().cast()),
                _mm256_loadu_si256(halves.1.as_ptr().cast()),
            )
        };
        let (lo, hi) = (half_avx2(low, &tables), half_avx2(high, &tables));
        core::array::from_fn(|k| u64::from(lo[k]) | u64::from(hi[k]) << 32)
    }

    /// [`raw_avx2`] over 4 consecutive 64-byte blocks (256 B), loading the nibble tables once.
    #[cfg(all(target_feature = "avx2", not(all(target_feature = "avx512bw", target_feature = "avx512vbmi"))))]
    #[target_feature(enable = "avx2")]
    pub(super) fn fill_batch4_avx2(
        batch: &[u8; 256],
        carry: &mut (u64, u64),
        out: &mut [Block; RING_BLOCKS],
    ) {
        let tables = [
            table_avx2(&NIBBLES[0]),
            table_avx2(&NIBBLES[1]),
            table_avx2(&NIBBLES[2]),
            table_avx2(&NIBBLES[3]),
        ];
        for (slot, chunk) in out.iter_mut().zip(batch.chunks_exact(64).map_while(crate::byte_prefix::<64>)) {
            let halves = chunk.split_at(32);
            // SAFETY: `halves.0` and `halves.1` are 32 readable bytes each, the load's width,
            // and `loadu` has no alignment requirement.
            let (low, high) = unsafe {
                (
                    _mm256_loadu_si256(halves.0.as_ptr().cast()),
                    _mm256_loadu_si256(halves.1.as_ptr().cast()),
                )
            };
            let (lo, hi) = (half_avx2(low, &tables), half_avx2(high, &tables));
            let raw = core::array::from_fn(|k| u64::from(lo[k]) | u64::from(hi[k]) << 32);
            *slot = finish(raw, carry);
        }
    }

    /// [`super::raw_scalar`] on AVX-512 VBMI: [`CLASS`]'s first 128 entries are two registers,
    /// and one two-table permute looks up all 64 bytes; a byte of 0x80 or more is
    /// [`SPECIAL_BIT`] alone, as in the table. Each class is then one `vptestmb`.
    #[cfg(any(test, all(target_feature = "avx512bw", target_feature = "avx512vbmi")))]
    #[target_feature(enable = "avx512bw,avx512vbmi")]
    pub(super) fn raw_avx512(chunk: &[u8; 64]) -> Raw {
        let table = CLASS.split_at(64);
        // SAFETY: Each slice provides at least 64 readable bytes for its load.
        // `loadu` has no alignment requirement.
        let (low, high) = unsafe {
            (
                _mm512_loadu_si512(table.0.as_ptr().cast()),
                _mm512_loadu_si512(table.1.as_ptr().cast()),
            )
        };
        // SAFETY: `chunk` is 64 readable bytes, as above.
        let v = unsafe { _mm512_loadu_si512(chunk.as_ptr().cast()) };
        let class = _mm512_permutex2var_epi8(low, v, high);
        let class = _mm512_mask_mov_epi8(
            class,
            _mm512_movepi8_mask(v),
            _mm512_set1_epi8(i8::from_ne_bytes([SPECIAL_BIT])),
        );
        [
            test_avx512(class, R_IDENT),
            test_avx512(class, R_SPACE),
            test_avx512(class, R_NEWLINE),
            test_avx512(class, R_QUOTE),
            test_avx512(class, R_SLASH_STAR),
            test_avx512(class, R_SPECIAL),
        ]
    }

    /// [`raw_avx512`] over 4 consecutive 64-byte blocks (256 B), loading the class tables once.
    #[cfg(all(target_feature = "avx512bw", target_feature = "avx512vbmi"))]
    #[target_feature(enable = "avx512bw,avx512vbmi")]
    pub(super) fn fill_batch4_avx512(
        batch: &[u8; 256],
        carry: &mut (u64, u64),
        out: &mut [Block; RING_BLOCKS],
    ) {
        let table = CLASS.split_at(64);
        // SAFETY: Each slice provides at least 64 readable bytes for its load.
        // `loadu` has no alignment requirement.
        let (low, high) = unsafe {
            (
                _mm512_loadu_si512(table.0.as_ptr().cast()),
                _mm512_loadu_si512(table.1.as_ptr().cast()),
            )
        };
        let special = _mm512_set1_epi8(i8::from_ne_bytes([SPECIAL_BIT]));
        for (slot, chunk) in out.iter_mut().zip(batch.chunks_exact(64).map_while(crate::byte_prefix::<64>)) {
            // SAFETY: `chunk` is 64 readable bytes, as above.
            let v = unsafe { _mm512_loadu_si512(chunk.as_ptr().cast()) };
            let class = _mm512_permutex2var_epi8(low, v, high);
            let class = _mm512_mask_mov_epi8(class, _mm512_movepi8_mask(v), special);
            let raw = [
                test_avx512(class, R_IDENT),
                test_avx512(class, R_SPACE),
                test_avx512(class, R_NEWLINE),
                test_avx512(class, R_QUOTE),
                test_avx512(class, R_SLASH_STAR),
                test_avx512(class, R_SPECIAL),
            ];
            *slot = finish(raw, carry);
        }
    }

    /// The bytes of `class` with bit `1 << k`.
    #[cfg(any(test, all(target_feature = "avx512bw", target_feature = "avx512vbmi")))]
    #[target_feature(enable = "avx512bw")]
    #[inline]
    fn test_avx512(class: __m512i, k: usize) -> u64 {
        _mm512_test_epi8_mask(class, _mm512_set1_epi8(i8::from_ne_bytes([1u8 << k])))
    }
}

#[cfg(all(target_arch = "aarch64", any(test, target_feature = "neon")))]
mod arm {
    use core::arch::aarch64::{
        int8x16_t, uint8x16_t, uint8x16x4_t, vandq_u8, vdupq_n_s8, vdupq_n_u8, vgetq_lane_u64,
        vld1q_s8, vld1q_u8, vld1q_u8_x4, vpaddq_u8, vqtbx4q_u8, vreinterpretq_u64_u8,
        vshlq_n_u8, vshlq_u8, vsriq_n_u8, vsubq_s8, vsubq_u8, vuzp1q_u8, vuzp2q_u8,
    };

    #[cfg(target_feature = "neon")]
    use super::{Block, RING_BLOCKS, finish};
    use super::{CLASS, Raw, SPECIAL_BIT};

    // Pair classes four bits apart so one shift positions both bits in separate nibbles.
    // The non-ASCII default goes through the same permutation as the two ASCII tables.
    const fn paired(bits: u8) -> u8 {
        (bits & 7) | ((bits & 0x38) << 1)
    }

    const TABLE: [u8; 128] = {
        let mut table = [0; 128];
        let mut i = 0;
        while i < table.len() {
            table[i] = paired(CLASS[i]);
            i += 1;
        }
        table
    };

    const WEIGHTS: [u8; 16] = [
        0x11, 0x22, 0x44, 0x88, 0x11, 0x22, 0x44, 0x88,
        0x11, 0x22, 0x44, 0x88, 0x11, 0x22, 0x44, 0x88,
    ];
    const SHIFTS: [i8; 16] = [0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3];

    /// For pair k, lane i shifts by (i % 4) - k. After masking, the four lanes
    /// of each group have disjoint bits, so ADDP cannot carry between nibbles.
    /// In quarter q, lane i reaches quad 4*q + i/4, then byte 2*q + i/8
    /// of each half. On little-endian AArch64 its bit is 16*q + i.
    #[target_feature(enable = "neon")]
    #[inline]
    fn movemask_pair(
        class: &[uint8x16_t; 4],
        shifts: int8x16_t,
        weights: uint8x16_t,
    ) -> (u64, u64) {
        let pairs01 = vpaddq_u8(
            vandq_u8(vshlq_u8(class[0], shifts), weights),
            vandq_u8(vshlq_u8(class[1], shifts), weights),
        );
        let pairs23 = vpaddq_u8(
            vandq_u8(vshlq_u8(class[2], shifts), weights),
            vandq_u8(vshlq_u8(class[3], shifts), weights),
        );
        let quads = vpaddq_u8(pairs01, pairs23);
        // Put A and B in the high nibble of the low and high halves respectively.
        // Odd quads supply bits 4..7 of each output byte, even quads bits 0..3.
        let a = vshlq_n_u8::<4>(quads);
        let even = vuzp1q_u8(a, quads);
        let odd = vuzp2q_u8(a, quads);
        let both = vreinterpretq_u64_u8(vsriq_n_u8::<4>(odd, even));
        (vgetq_lane_u64::<0>(both), vgetq_lane_u64::<1>(both))
    }

    struct Tables {
        low: uint8x16x4_t,
        high: uint8x16x4_t,
        weights: uint8x16_t,
        shifts: [int8x16_t; 3],
    }

    impl Tables {
        #[target_feature(enable = "neon")]
        #[inline]
        fn load() -> Self {
            let table = TABLE.split_at(64);
            // SAFETY: the two halves each hold 64 bytes, and the weights and shifts
            // each hold 16. NEON loads accept unaligned pointers.
            unsafe {
                let s = vld1q_s8(SHIFTS.as_ptr());
                Self {
                    low: vld1q_u8_x4(table.0.as_ptr()),
                    high: vld1q_u8_x4(table.1.as_ptr()),
                    weights: vld1q_u8(WEIGHTS.as_ptr()),
                    shifts: [s, vsubq_s8(s, vdupq_n_s8(1)), vsubq_s8(s, vdupq_n_s8(2))],
                }
            }
        }

        #[target_feature(enable = "neon")]
        #[inline]
        fn quarter(&self, v: uint8x16_t) -> uint8x16_t {
            // Both TBX lookups retain the default for bytes >= 128.
            let low = vqtbx4q_u8(vdupq_n_u8(paired(SPECIAL_BIT)), self.low, v);
            vqtbx4q_u8(low, self.high, vsubq_u8(v, vdupq_n_u8(64)))
        }

        #[target_feature(enable = "neon")]
        #[inline]
        fn raw(&self, chunk: &[u8; 64]) -> Raw {
            // SAFETY: the four unaligned loads cover exactly the 64-byte argument.
            let q = unsafe { vld1q_u8_x4(chunk.as_ptr()) };
            let class = [
                self.quarter(q.0),
                self.quarter(q.1),
                self.quarter(q.2),
                self.quarter(q.3),
            ];
            let (ident, quote) = movemask_pair(&class, self.shifts[0], self.weights);
            let (space, slash_star) = movemask_pair(&class, self.shifts[1], self.weights);
            let (newline, special) = movemask_pair(&class, self.shifts[2], self.weights);
            [ident, space, newline, quote, slash_star, special]
        }
    }

    #[target_feature(enable = "neon")]
    pub(super) fn raw_neon(chunk: &[u8; 64]) -> Raw {
        Tables::load().raw(chunk)
    }

    #[cfg(target_feature = "neon")]
    #[target_feature(enable = "neon")]
    pub(super) fn fill_batch4_neon(
        batch: &[u8; 256],
        carry: &mut (u64, u64),
        out: &mut [Block; RING_BLOCKS],
    ) {
        let tables = Tables::load();
        for (slot, chunk) in out.iter_mut().zip(batch.chunks_exact(64).map_while(crate::byte_prefix::<64>)) {
            *slot = finish(tables.raw(chunk), carry);
        }
    }

    #[cfg(all(test, target_feature = "neon"))]
    #[test]
    fn movemask_pair_matches_scalar_bits() {
        // Exercise all six planes independently, together and with every byte position
        // distinguished. This includes combinations not present in the ASCII table.
        for lane in 0..64 {
            for bits in (0..64u8).chain([0xff]) {
                let mut bytes = [paired(!bits); 64];
                // Also exercise an unmodified comparison result (all bits set).
                bytes[lane] = if bits == 0xff { bits } else { paired(bits) };
                // SAFETY: NEON is enabled and each quarter has exactly 16 readable bytes.
                unsafe {
                    let tables = Tables::load();
                    let q = vld1q_u8_x4(bytes.as_ptr());
                    let class = [q.0, q.1, q.2, q.3];
                    for k in 0..3 {
                        let mask = |bit: usize| {
                            let one = 1u64 << lane;
                            if bits & (1u8 << bit) != 0 { one } else { !one }
                        };
                        assert_eq!(
                            movemask_pair(&class, tables.shifts[k], tables.weights),
                            (mask(k), mask(k + 3)),
                            "lane {lane}, bits {bits}, pair {k}",
                        );
                    }
                }
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use blaze_ids::rng::SplitMix64;

    use super::{
        CLASS, Classes, NEWLINE, QUOTE, SIMPLE_PUNCT, SLASH_STAR, SPECIAL, START, kernels,
        raw_scalar,
    };

    fn texts() -> Vec<Vec<u8>> {
        let mut rng = SplitMix64::new(7);
        let mut texts: Vec<Vec<u8>> = (0..300)
            .map(|len| {
                (0..len).map(|_| {
                    let Ok(byte) = u8::try_from(rng.index(256)) else {
                        panic!("index outside 0..256");
                    };
                    byte
                }).collect()
            })
            .collect();
        // Every byte value at every position of a block.
        texts.push((0..=255u8).cycle().take(64 * 257).collect());
        texts.extend(
            super::super::differential::parser_files().into_iter().take(50).map(String::into_bytes),
        );
        texts
    }

    /// The table says what its doc says, byte by byte.
    #[test]
    fn the_class_table_is_its_definition() {
        for b in 0..=255u8 {
            let class = CLASS[usize::from(b)];
            let space = matches!(b, b'\t' | b'\n' | 0x0B | 0x0C | b'\r' | b' ');
            assert_eq!(class & 1 != 0, b.is_ascii_alphanumeric() || b == b'_', "{b:#x}");
            assert_eq!(class & 2 != 0, space, "{b:#x}");
            assert_eq!(class & 4 != 0, b == b'\n', "{b:#x}");
            assert_eq!(class & 8 != 0, b == b'"' || b == b'\\', "{b:#x}");
            assert_eq!(class & 16 != 0, b == b'/' || b == b'*', "{b:#x}");
            let simple = b.is_ascii_alphabetic() || b == b'_' || space || SIMPLE_PUNCT.contains(&b);
            assert_eq!(class & 32 == 0, simple, "{b:#x}");
        }
    }

    /// Every kernel gives the scalar one's bitmaps for every 64 bytes.
    #[test]
    fn every_kernel_classifies_as_the_scalar_one() {
        for text in &texts() {
            for chunk in text.chunks_exact(64).map_while(crate::byte_prefix::<64>) {
                let expected = raw_scalar(chunk);
                for (name, kernel) in kernels() {
                    assert_eq!(kernel(chunk), expected, "{name} on {chunk:?}");
                }
            }
        }
    }

    /// The classes of a text are the same from every kernel, for every length and alignment,
    /// and say what they mean: the next start after any offset is where its run ends, and the
    /// searches find the next `\n`, quote and `/` or `*`, or stop at the end.
    #[test]
    fn the_classes_mean_what_they_say() {
        let ident = |b: u8| b.is_ascii_alphanumeric() || b == b'_';
        let space = |b: u8| matches!(b, b'\t' | b'\n' | 0x0B | 0x0C | b'\r' | b' ');
        fn find(text: &[u8], at: usize, hit: impl Fn(u8) -> bool) -> usize {
            at + text[at..].iter().take_while(|&&b| !hit(b)).count()
        }
        for text in &texts() {
            for skip in [0, 1, 31, 63] {
                let text = &text[skip.min(text.len())..];
                let total_blocks = text.len() / 64 + 1;
                let mut scalar_classes = Classes::with(text, |c| raw_scalar(c), true);
                let scalar: Vec<super::Block> =
                    (0..total_blocks).map(|b| *scalar_classes.block(b)).collect();
                for (name, kernel) in kernels() {
                    let mut classes = Classes::with(text, kernel, true);
                    let got: Vec<super::Block> =
                        (0..total_blocks).map(|b| *classes.block(b)).collect();
                    assert_eq!(got, scalar, "{name} on {} bytes", text.len());
                }
                // Also verify default batch-4 target kernel (forward AND backward random seeks).
                let mut classes = Classes::new(text, crate::line_break::has_cr(text));
                let got_default: Vec<super::Block> =
                    (0..total_blocks).map(|b| *classes.block(b)).collect();
                assert_eq!(got_default, scalar, "default batch4 on {} bytes", text.len());
                // Backward walk through ring to exercise O(1) carry-byte refills.
                for b in (0..total_blocks).rev() {
                    assert_eq!(*classes.block(b), scalar[b], "backward seek block {b}");
                }
                for at in 0..text.len() {
                    let b = text[at];
                    let end = if ident(b) {
                        find(text, at, |b| !ident(b))
                    } else if space(b) {
                        find(text, at, |b| !space(b))
                    } else {
                        at + 1
                    };
                    assert_eq!(classes.next_start(at), end, "start after {at} of {}", text.len());
                    let first_of_run = at == 0
                        || !(ident(b) && ident(text[at - 1]) || space(b) && space(text[at - 1]));
                    let bit = |class: usize| scalar[at / 64][class] >> (at % 64) & 1 != 0;
                    assert_eq!(bit(START), first_of_run, "a start at {at}");
                    assert_eq!(
                        bit(SPECIAL),
                        first_of_run && CLASS[usize::from(b)] & 32 != 0,
                        "special at {at}"
                    );
                    assert_eq!(classes.next_bit(NEWLINE, at), find(text, at, |b| b == b'\n'));
                    assert_eq!(
                        classes.next_bit(QUOTE, at),
                        find(text, at, |b| b == b'"' || b == b'\\')
                    );
                    assert_eq!(
                        classes.next_bit(SLASH_STAR, at),
                        find(text, at, |b| b == b'/' || b == b'*')
                    );
                }
                let end = text.len();
                for class in [START, SPECIAL, NEWLINE, QUOTE, SLASH_STAR] {
                    assert_eq!(classes.next_bit(class, end), end, "the end stops class {class}");
                }
            }
        }
    }
}

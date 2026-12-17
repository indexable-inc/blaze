//! The two checksums the framings carry: Adler-32 (RFC 1950 section 8, zlib's trailer) and
//! CRC-32 (ISO-HDLC, the reflected polynomial 0xEDB88320: gzip's trailer, RFC 1952 section 8,
//! and PNG's). Each is a running state fed in pieces; a piece's split never changes the sum.
//!
//! Neither is a check of trust: both catch a corrupted transfer, never a forged one. What a
//! fetched byte is trusted by is its digest (blaze-sha256, blaze-blake3).

#![blaze::sans_io]

/// Adler-32's modulus: the largest prime below 2^16.
const ADLER_MOD: u32 = 65_521;

/// The most bytes summed before the two sums are reduced: the largest `n` with
/// `255 n (n + 1) / 2 + (n + 1) (MOD - 1) <= 2^32 - 1` (zlib's NMAX), so `b` never overflows.
const ADLER_RUN: usize = 5_552;

/// A running Adler-32.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Adler32 {
    a: u32,
    b: u32,
}

impl Adler32 {
    /// The sum of nothing: 1.
    pub const fn new() -> Adler32 {
        Adler32 { a: 1, b: 0 }
    }

    /// `bytes` added.
    pub fn update(&mut self, bytes: &[u8]) {
        let (mut a, mut b) = (self.a, self.b);
        for run in bytes.chunks(ADLER_RUN) {
            (a, b) = crate::simd::adler_run(a, b, run);
            a %= ADLER_MOD;
            b %= ADLER_MOD;
        }
        self.a = a;
        self.b = b;
    }

    /// The sum of every byte added.
    pub const fn finish(&self) -> u32 {
        (self.b << 16) | self.a
    }
}

/// The Adler-32 of `bytes`.
pub fn adler32(bytes: &[u8]) -> u32 {
    let mut sum = Adler32::new();
    sum.update(bytes);
    sum.finish()
}

/// CRC-32's tables for slicing by eight: `TABLES[k][n]` is the CRC of the byte `n` followed by
/// `k` zero bytes, made as the crate compiles.
const TABLES: [[u32; 256]; 8] = crc_tables();

const fn crc_entry(mut c: u32, zeros: u32) -> u32 {
    let mut bits = 8 * (zeros + 1);
    while bits > 0 {
        c = if c & 1 != 0 { 0xEDB8_8320 ^ (c >> 1) } else { c >> 1 };
        bits -= 1;
    }
    c
}

const fn crc_tables() -> [[u32; 256]; 8] {
    let mut tables = [[0u32; 256]; 8];
    let mut rows: &mut [[u32; 256]] = &mut tables;
    let mut zeros = 0;
    while let [row, tail @ ..] = rows {
        let mut slots: &mut [u32] = row;
        let mut byte = 0;
        while let [slot, rest @ ..] = slots {
            *slot = crc_entry(byte, zeros);
            byte += 1;
            slots = rest;
        }
        zeros += 1;
        rows = tail;
    }
    tables
}

#[inline]
fn crc_lookup(row: &[u32; 256], byte: u8, zeros: u32) -> u32 {
    // A u8 spans exactly a row. The polynomial defines the value for every byte.
    row.get(usize::from(byte)).copied().unwrap_or_else(|| crc_entry(u32::from(byte), zeros))
}

/// A running CRC-32.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Crc32 {
    /// The register, inverted as the algorithm keeps it.
    state: u32,
}

impl Crc32 {
    /// The CRC of nothing: 0.
    pub const fn new() -> Crc32 {
        Crc32 { state: 0xFFFF_FFFF }
    }

    /// `bytes` added, eight at a time.
    pub fn update(&mut self, bytes: &[u8]) {
        let [t0, t1, t2, t3, t4, t5, t6, t7] = &TABLES;
        let mut c = self.state;
        let mut tail = bytes;
        while let &[a, b, d, e, f, g, h, i, ref rest @ ..] = tail {
            let [a, b, d, e] = (u32::from_le_bytes([a, b, d, e]) ^ c).to_le_bytes();
            c = crc_lookup(t7, a, 7)
                ^ crc_lookup(t6, b, 6)
                ^ crc_lookup(t5, d, 5)
                ^ crc_lookup(t4, e, 4)
                ^ crc_lookup(t3, f, 3)
                ^ crc_lookup(t2, g, 2)
                ^ crc_lookup(t1, h, 1)
                ^ crc_lookup(t0, i, 0);
            tail = rest;
        }
        for &byte in tail {
            let [low, ..] = c.to_le_bytes();
            c = (c >> 8) ^ crc_lookup(t0, low ^ byte, 0);
        }
        self.state = c;
    }

    /// The CRC of every byte added.
    pub const fn finish(&self) -> u32 {
        !self.state
    }
}

/// The CRC-32 of `bytes`.
pub fn crc32(bytes: &[u8]) -> u32 {
    let mut crc = Crc32::new();
    crc.update(bytes);
    crc.finish()
}

//! bzip2's CRC-32: CRC-32/BZIP2 of the CRC catalogue, the polynomial 0x04C11DB7 taken MSB
//! first (not reflected), the register started at all ones and inverted at the end. It is NOT
//! the CRC-32 of zlib, gzip and PNG (blaze-deflate's `Crc32`, the reflected 0xEDB88320): the same
//! polynomial read the other way round, so the two give different sums for the same bytes. Its
//! check value, the sum of `123456789`, is 0xFC891918.
//!
//! A block's CRC is this sum of the block's original bytes (after the initial run-length code is
//! undone); a stream's CRC combines its blocks' ([`combine`]). Neither is a check of trust: a
//! fetched archive is trusted by its digest, checked before a byte of it is decoded.

#![blaze::sans_io]

/// `TABLE[n]` is the CRC register's change for the byte `n` at its top: the register shifted
/// left by eight bits with the polynomial folded in, made as the crate compiles.
const TABLE: [u32; 256] = table();

const fn table() -> [u32; 256] {
    let mut table = [0u32; 256];
    let mut slots: &mut [u32] = &mut table;
    let mut byte = 0u32;
    while let [slot, rest @ ..] = slots {
        *slot = contribution(byte);
        slots = rest;
        byte += 1;
    }
    table
}

const fn contribution(byte: u32) -> u32 {
    let mut c = byte << 24;
    let mut k = 0;
    while k < 8 {
        c = if c & 0x8000_0000 != 0 { (c << 1) ^ 0x04C1_1DB7 } else { c << 1 };
        k += 1;
    }
    c
}

/// A running CRC-32/BZIP2.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Crc32Msb {
    /// The register, inverted as the algorithm keeps it.
    state: u32,
}

impl Crc32Msb {
    /// The CRC of nothing: 0 once finished.
    pub const fn new() -> Crc32Msb {
        Crc32Msb { state: 0xFFFF_FFFF }
    }

    /// One byte added.
    #[inline]
    pub fn byte(&mut self, byte: u8) {
        let [top, ..] = self.state.to_be_bytes();
        let key = top ^ byte;
        // All 256 contributions are cached, so the direct calculation folds away.
        let change = TABLE.get(usize::from(key)).copied().unwrap_or_else(|| contribution(u32::from(key)));
        self.state = (self.state << 8) ^ change;
    }

    /// `bytes` added, one at a time.
    pub fn update(&mut self, bytes: &[u8]) {
        for &byte in bytes {
            self.byte(byte);
        }
    }

    /// The CRC of every byte added.
    pub const fn finish(&self) -> u32 {
        !self.state
    }
}

impl Default for Crc32Msb {
    fn default() -> Crc32Msb {
        Crc32Msb::new()
    }
}

/// The CRC-32/BZIP2 of `bytes`.
pub fn crc32_msb(bytes: &[u8]) -> u32 {
    let mut crc = Crc32Msb::new();
    crc.update(bytes);
    crc.finish()
}

/// A stream's combined CRC after one more block whose CRC is `block`: the running value rotated
/// left by one bit, then xored with the block's (bzip2's `combinedCRC`).
pub const fn combine(stream: u32, block: u32) -> u32 {
    stream.rotate_left(1) ^ block
}

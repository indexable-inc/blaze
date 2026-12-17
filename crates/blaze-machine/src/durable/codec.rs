//! Fixed-buffer serialization, canonical CBOR primitives and SHA-256.

use super::{DurableCodec, DurableError};

/// Require the owned codec to reproduce the bytes before committing or using them.
pub(super) fn decode_canonical<A: DurableCodec, const P: usize>(bytes: &[u8]) -> Result<A, DurableError> {
    let value = A::decode_durable(bytes)?;
    let mut buf = [0; P];
    let len = value.encode_durable(&mut buf)?;
    if encoded(&buf, len)? != bytes {
        return Err(DurableError::CodecDecode { why: "noncanonical durable payload" });
    }
    Ok(value)
}

pub(super) fn encoded(buf: &[u8], len: usize) -> Result<&[u8], DurableError> {
    buf.get(..len).ok_or(DurableError::PayloadTooLarge { actual: len, cap: buf.len() })
}

// ---------------------------------------------------------------------------
// Self-contained `#![no_std]` canonical RFC 8949 CBOR writer & strict reader
// ---------------------------------------------------------------------------

pub(super) struct CborWriter<'a> {
    pub(super) buf: &'a mut [u8],
    pub(super) pos: usize,
}

impl<'a> CborWriter<'a> {
    pub(super) fn new(buf: &'a mut [u8]) -> Self {
        Self { buf, pos: 0 }
    }

    fn push_byte(&mut self, b: u8) -> Result<(), DurableError> {
        let Some(slot) = self.buf.get_mut(self.pos) else {
            return Err(DurableError::BufferTooSmall {
                needed: self.pos + 1,
                available: self.buf.len(),
            });
        };
        *slot = b;
        self.pos += 1;
        Ok(())
    }

    fn push_slice(&mut self, s: &[u8]) -> Result<(), DurableError> {
        let end = self.pos.saturating_add(s.len());
        let Some(dst) = self.buf.get_mut(self.pos..end) else {
            return Err(DurableError::BufferTooSmall { needed: end, available: self.buf.len() });
        };
        dst.copy_from_slice(s);
        self.pos = end;
        Ok(())
    }

    /// Writes a canonical shortest-form RFC 8949 major-type head.
    fn write_head(&mut self, major: u8, n: u64) -> Result<(), DurableError> {
        let hi = major << 5;
        if let Ok(byte) = u8::try_from(n) {
            if byte <= 23 {
                return self.push_byte(hi | byte);
            }
            self.push_byte(hi | 24)?;
            self.push_byte(byte)
        } else if let Ok(short) = u16::try_from(n) {
            self.push_byte(hi | 25)?;
            self.push_slice(&short.to_be_bytes())
        } else if let Ok(word) = u32::try_from(n) {
            self.push_byte(hi | 26)?;
            self.push_slice(&word.to_be_bytes())
        } else {
            self.push_byte(hi | 27)?;
            self.push_slice(&n.to_be_bytes())
        }
    }

    pub(super) fn write_uint(&mut self, n: u64) -> Result<(), DurableError> {
        self.write_head(0, n)
    }

    pub(super) fn write_bytes(&mut self, b: &[u8]) -> Result<(), DurableError> {
        let Ok(len) = u64::try_from(b.len()) else {
            return Err(DurableError::Cbor { at: self.pos, why: "byte string length too large" });
        };
        self.write_head(2, len)?;
        self.push_slice(b)
    }

    pub(super) fn write_array(&mut self, len: u64) -> Result<(), DurableError> {
        self.write_head(4, len)
    }
}

pub(super) struct CborReader<'a> {
    buf: &'a [u8],
    pub(super) pos: usize,
}

impl<'a> CborReader<'a> {
    pub(super) fn new(buf: &'a [u8]) -> Self {
        Self { buf, pos: 0 }
    }

    fn take_byte(&mut self) -> Result<u8, DurableError> {
        let Some(&b) = self.buf.get(self.pos) else {
            return Err(DurableError::Cbor { at: self.pos, why: "unexpected end of CBOR input" });
        };
        self.pos += 1;
        Ok(b)
    }

    fn take_slice(&mut self, len: usize) -> Result<&'a [u8], DurableError> {
        let Some(end) = self.pos.checked_add(len) else {
            return Err(DurableError::Cbor { at: self.pos, why: "length overflow" });
        };
        let Some(s) = self.buf.get(self.pos..end) else {
            return Err(DurableError::Cbor { at: self.pos, why: "byte slice past end of input" });
        };
        self.pos = end;
        Ok(s)
    }

    fn take_integer<const N: usize>(&mut self) -> Result<[u8; N], DurableError> {
        let start = self.pos;
        self.take_slice(N)?.first_chunk::<N>().copied()
            .ok_or(DurableError::Cbor { at: start, why: "invalid integer length" })
    }

    /// Reads a strictly canonical shortest-form RFC 8949 head for `expected_major`.
    fn read_head(&mut self, expected_major: u8) -> Result<u64, DurableError> {
        let start = self.pos;
        let b = self.take_byte()?;
        let major = b >> 5;
        let info = b & 0x1f;
        if major != expected_major {
            return Err(DurableError::Cbor { at: start, why: "unexpected CBOR major type" });
        }
        match info {
            0..=23 => Ok(u64::from(info)),
            24 => {
                let v = u64::from(self.take_byte()?);
                if v < 24 {
                    return Err(DurableError::Cbor { at: start, why: "non-canonical 1-byte integer" });
                }
                Ok(v)
            }
            25 => {
                let v = u64::from(u16::from_be_bytes(self.take_integer()?));
                if v <= u64::from(u8::MAX) {
                    return Err(DurableError::Cbor { at: start, why: "non-canonical 2-byte integer" });
                }
                Ok(v)
            }
            26 => {
                let v = u64::from(u32::from_be_bytes(self.take_integer()?));
                if v <= u64::from(u16::MAX) {
                    return Err(DurableError::Cbor { at: start, why: "non-canonical 4-byte integer" });
                }
                Ok(v)
            }
            27 => {
                let v = u64::from_be_bytes(self.take_integer()?);
                if v <= u64::from(u32::MAX) {
                    return Err(DurableError::Cbor { at: start, why: "non-canonical 8-byte integer" });
                }
                Ok(v)
            }
            _ => Err(DurableError::Cbor { at: start, why: "indefinite or reserved CBOR head" }),
        }
    }

    pub(super) fn read_uint(&mut self) -> Result<u64, DurableError> {
        self.read_head(0)
    }

    pub(super) fn read_bytes(&mut self) -> Result<&'a [u8], DurableError> {
        let len_u64 = self.read_head(2)?;
        let Ok(len) = usize::try_from(len_u64) else {
            return Err(DurableError::Cbor { at: self.pos, why: "byte string length too large" });
        };
        self.take_slice(len)
    }

    pub(super) fn read_array(&mut self) -> Result<u64, DurableError> {
        self.read_head(4)
    }
}

// ---------------------------------------------------------------------------
// Self-contained `#![no_std]` `#![forbid(unsafe_code)]` SHA-256 (FIPS 180-4)
// ---------------------------------------------------------------------------

const SHA256_K: [u32; 64] = [
    0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
    0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
    0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
    0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
    0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
    0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
    0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
    0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2,
];

fn sha256_compress(state: &mut [u32; 8], block: &[u8; 64]) {
    let mut w = [0u32; 64];
    let (words, _) = block.as_chunks::<4>();
    for (word, &bytes) in w.iter_mut().zip(words) {
        *word = u32::from_be_bytes(bytes);
    }
    // Slide one word at a time. The next word depends on offsets 0, 1, 9 and 14.
    let mut window = w.as_mut_slice();
    while let Some((w0, tail)) = window.split_first_mut() {
        let [w1, _, _, _, _, _, _, _, w9, _, _, _, _, w14, _, next, ..] = tail else {
            break;
        };
        let s0 = w1.rotate_right(7) ^ w1.rotate_right(18) ^ (*w1 >> 3);
        let s1 = w14.rotate_right(17) ^ w14.rotate_right(19) ^ (*w14 >> 10);
        *next = w0.wrapping_add(s0).wrapping_add(*w9).wrapping_add(s1);
        window = tail;
    }
    let [mut a, mut b, mut c, mut d, mut e, mut f, mut g, mut h] = *state;
    for (k, word) in SHA256_K.into_iter().zip(w) {
        let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
        let ch = (e & f) ^ ((!e) & g);
        let t1 = h.wrapping_add(s1).wrapping_add(ch).wrapping_add(k).wrapping_add(word);
        let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
        let maj = (a & b) ^ (a & c) ^ (b & c);
        let t2 = s0.wrapping_add(maj);

        h = g;
        g = f;
        f = e;
        e = d.wrapping_add(t1);
        d = c;
        c = b;
        b = a;
        a = t1.wrapping_add(t2);
    }
    for (slot, word) in state.iter_mut().zip([a, b, c, d, e, f, g, h]) {
        *slot = slot.wrapping_add(word);
    }
}

pub(super) fn sha256_one_shot(data: &[u8]) -> [u8; 32] {
    let mut state: [u32; 8] = [
        0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab,
        0x5be0cd19,
    ];
    let (blocks, rem) = data.as_chunks::<64>();
    for block in blocks {
        sha256_compress(&mut state, block);
    }
    let mut pad = [0u8; 64];
    for (dst, byte) in pad.iter_mut().zip(rem.iter().copied().chain([0x80])) {
        *dst = byte;
    }
    if rem.len() >= 56 {
        sha256_compress(&mut state, &pad);
        pad = [0; 64];
    }
    // Encode the low 64 bits of the bit length, big endian on every target.
    let mut len = [0u8; 8];
    for (dst, byte) in len.iter_mut().zip(data.len().to_le_bytes()) {
        *dst = byte;
    }
    let total_bits = u64::from_le_bytes(len).wrapping_mul(8);
    for (dst, byte) in pad.iter_mut().rev().zip(total_bits.to_le_bytes()) {
        *dst = byte;
    }
    sha256_compress(&mut state, &pad);
    let mut out = [0u8; 32];
    for (bytes, word) in out.chunks_exact_mut(4).zip(state) {
        for (dst, src) in bytes.iter_mut().zip(word.to_be_bytes()) {
            *dst = src;
        }
    }
    out
}

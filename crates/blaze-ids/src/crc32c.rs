//! CRC-32C (Castagnoli) in the CPU's CRC instructions: SSE4.2 `crc32q` on x86-64, ARMv8
//! `crc32cx` on aarch64, each run as three independent streams so the instruction's
//! three-cycle latency is hidden (about 8 bytes a cycle, the speed of Intel's `crc_pcl` without
//! its carry-less folding), and slicing-by-8 tables where the CPU has neither. Every path
//! computes the same function, checked against each other in the tests: which one runs is
//! dispatch, not a fallback. The image's page groups, the store's records and index tables
//! are checked with it.

/// The Castagnoli polynomial, reflected.
const POLY: u32 = 0x82F6_3B78;

/// `TABLES[0]` is the byte-at-a-time table; `TABLES[k][b]` is byte `b` followed by `k` zero bytes.
const TABLES: [[u32; 256]; 8] = tables();

/// Every possible byte is in bounds. This lookup also runs in const table
/// generation, where Stage-0 has no const slice::get.
#[inline]
const fn lookup(row: &[u32; 256], byte: u8) -> u32 {
    row[blaze_int::Cast::<u8, usize>::widen(byte)]
}

const fn tables() -> [[u32; 256]; 8] {
    let mut out = [[0; 256]; 8];
    let mut byte = 0u32;
    while byte < 256 {
        let mut crc = byte;
        let mut bit = 0;
        while bit < 8 {
            crc = if crc & 1 == 1 { (crc >> 1) ^ POLY } else { crc >> 1 };
            bit += 1;
        }
        out[0][blaze_int::idx(byte)] = crc;
        byte += 1;
    }
    let mut k = 1;
    while k < 8 {
        let mut byte = 0;
        while byte < 256 {
            let previous = out[k - 1][byte];
            let [low, ..] = previous.to_le_bytes();
            out[k][byte] = (previous >> 8) ^ lookup(&out[0], low);
            byte += 1;
        }
        k += 1;
    }
    out
}

/// CRC-32C (reflected polynomial 0x82F63B78, initial !0, final xor !0) of `bytes`.
#[inline]
pub fn crc32c(bytes: &[u8]) -> u32 {
    extend(0, bytes)
}

/// The CRC-32C of `a` followed by `bytes`, given `crc == crc32c(a)`.
pub fn extend(crc: u32, bytes: &[u8]) -> u32 {
    #[cfg(target_arch = "x86_64")]
    if blaze_blake3::cpu::has(blaze_blake3::cpu::Feature::Sse42) {
        // SAFETY: the CPU has SSE4.2, checked just above.
        return !unsafe { x86::raw(!crc, bytes) };
    }
    #[cfg(target_arch = "aarch64")]
    if blaze_blake3::cpu::has(blaze_blake3::cpu::Feature::Crc) {
        // SAFETY: the CPU has the CRC instructions, checked just above.
        return !unsafe { arm::raw(!crc, bytes) };
    }
    !portable(!crc, bytes)
}

/// The register (no initial or final inversion) after `bytes`, starting from `state`: table
/// lookups only, on every record and page group the store checks (`#[blaze::noalloc]`).
#[blaze::noalloc]
fn portable(mut state: u32, bytes: &[u8]) -> u32 {
    let [t0, t1, t2, t3, t4, t5, t6, t7] = &TABLES;
    let mut rem = bytes;
    while let Some((word, rest)) = crate::split_prefix::<8>(rem) {
        rem = rest;
        let v = u64::from_le_bytes(*word) ^ u64::from(state);
        let [a, b, c, d, e, f, g, h] = v.to_le_bytes();
        state = lookup(t7, a)
            ^ lookup(t6, b)
            ^ lookup(t5, c)
            ^ lookup(t4, d)
            ^ lookup(t3, e)
            ^ lookup(t2, f)
            ^ lookup(t1, g)
            ^ lookup(t0, h);
    }
    for &byte in rem {
        let [low, ..] = state.to_le_bytes();
        state = (state >> 8) ^ lookup(t0, low ^ byte);
    }
    state
}

/// Bytes per stream in one round of the three-stream loops: a power of two, so [`SHIFT`] is
/// built by squaring. A 64 KiB group is five rounds and a 4 KiB tail, which takes two rounds of
/// [`SMALL`] and 1 KiB on one stream.
#[cfg(any(target_arch = "x86_64", target_arch = "aarch64"))]
const STREAM: usize = 4096;

/// Bytes per stream of the rounds after the [`STREAM`] ones, so that at most `3 * SMALL` bytes
/// run on one stream at the instruction's latency, not its throughput.
#[cfg(any(target_arch = "x86_64", target_arch = "aarch64"))]
const SMALL: usize = 512;

#[cfg(any(target_arch = "x86_64", target_arch = "aarch64"))]
const _: () = assert!(STREAM.is_power_of_two() && SMALL.is_power_of_two() && SMALL % 8 == 0);

/// What [`STREAM`] zero bytes do to a register: a linear map over GF(2) (multiplication by
/// x^(8·STREAM) mod the polynomial), split by input byte, so applying it is four lookups.
#[cfg(any(target_arch = "x86_64", target_arch = "aarch64"))]
const SHIFT: Shift = shift_table(STREAM);

/// [`SHIFT`] for [`SMALL`] zero bytes.
#[cfg(any(target_arch = "x86_64", target_arch = "aarch64"))]
const SHIFT_SMALL: Shift = shift_table(SMALL);

/// Each round's stream length with what that many zero bytes do, longest first.
#[cfg(any(target_arch = "x86_64", target_arch = "aarch64"))]
const ROUNDS: [(usize, &Shift); 2] = [(STREAM, &SHIFT), (SMALL, &SHIFT_SMALL)];

#[cfg(any(target_arch = "x86_64", target_arch = "aarch64"))]
type Shift = [[u32; 256]; 4];

/// The image of `v` under the linear map whose image of bit `i` is `columns[i]`.
#[cfg(any(target_arch = "x86_64", target_arch = "aarch64"))]
const fn apply(columns: &[u32; 32], v: u32) -> u32 {
    let mut out = 0;
    let mut bit = 0;
    while bit < 32 {
        if (v >> bit) & 1 == 1 {
            out ^= columns[bit];
        }
        bit += 1;
    }
    out
}

/// What `stream` zero bytes do to a register, `stream` a power of two.
#[cfg(any(target_arch = "x86_64", target_arch = "aarch64"))]
const fn shift_table(stream: usize) -> Shift {
    let mut columns = [0; 32];
    let mut bit = 0;
    while bit < 32 {
        let state = 1u32 << bit;
        let [low, ..] = state.to_le_bytes();
        columns[bit] = (state >> 8) ^ lookup(&TABLES[0], low);
        bit += 1;
    }
    let mut bytes = 1;
    while bytes < stream {
        let mut squared = [0; 32];
        let mut bit = 0;
        while bit < 32 {
            squared[bit] = apply(&columns, columns[bit]);
            bit += 1;
        }
        columns = squared;
        bytes *= 2;
    }
    let mut out = [[0; 256]; 4];
    let mut k = 0;
    while k < 4 {
        let mut byte = 0u32;
        while byte < 256 {
            out[k][blaze_int::idx(byte)] = apply(&columns, byte << (8 * k));
            byte += 1;
        }
        k += 1;
    }
    out
}

/// The register after the zero bytes `table` is of, starting from `state`.
#[cfg(any(target_arch = "x86_64", target_arch = "aarch64"))]
fn shift(table: &Shift, state: u32) -> u32 {
    let [t0, t1, t2, t3] = table;
    let [a, b, c, d] = state.to_le_bytes();
    lookup(t0, a) ^ lookup(t1, b) ^ lookup(t2, c) ^ lookup(t3, d)
}

/// The register after three consecutive blocks of the length `table` is of, from the registers
/// of each run alone: `a` from the real starting state, `b` and `c` from 0. A register is linear
/// in its start and its bytes, so a block's run from 0 adds onto the shifted register before it.
#[cfg(any(target_arch = "x86_64", target_arch = "aarch64"))]
fn combine(table: &Shift, a: u32, b: u32, c: u32) -> u32 {
    shift(table, shift(table, a) ^ b) ^ c
}

/// Each stream is a whole number of little-endian words.
#[cfg(any(target_arch = "x86_64", target_arch = "aarch64"))]
#[inline(always)]
fn words(mut bytes: &[u8]) -> impl Iterator<Item = u64> + '_ {
    core::iter::from_fn(move || {
        let (word, rest) = crate::split_prefix::<8>(bytes)?;
        bytes = rest;
        Some(u64::from_le_bytes(*word))
    })
}

#[cfg(target_arch = "x86_64")]
mod x86 {
    use core::arch::x86_64::{_mm_crc32_u8, _mm_crc32_u64};

    use super::{ROUNDS, combine};

    /// CRC32Q zero-extends its 32-bit result to the destination register.
    #[inline]
    fn register(value: u64) -> u32 {
        let [a, b, c, d, ..] = value.to_le_bytes();
        u32::from_le_bytes([a, b, c, d])
    }

    /// The register after `bytes`, starting from `state`.
    #[target_feature(enable = "sse4.2")]
    pub(super) fn raw(mut state: u32, mut bytes: &[u8]) -> u32 {
        for (stream, table) in ROUNDS {
            while bytes.len() >= 3 * stream {
                let (a, rest) = bytes.split_at(stream);
                let (b, rest) = rest.split_at(stream);
                let (c, rest) = rest.split_at(stream);
                let (mut x, mut y, mut z) = (u64::from(state), 0, 0);
                for ((a, b), c) in super::words(a).zip(super::words(b)).zip(super::words(c)) {
                    x = _mm_crc32_u64(x, a);
                    y = _mm_crc32_u64(y, b);
                    z = _mm_crc32_u64(z, c);
                }
                state = combine(table, register(x), register(y), register(z));
                bytes = rest;
            }
        }
        let mut rem = bytes;
        let mut wide = u64::from(state);
        while let Some((word, rest)) = crate::split_prefix::<8>(rem) {
            rem = rest;
            wide = _mm_crc32_u64(wide, u64::from_le_bytes(*word));
        }
        let mut state = register(wide);
        for &byte in rem {
            state = _mm_crc32_u8(state, byte);
        }
        state
    }
}

#[cfg(target_arch = "aarch64")]
mod arm {
    use core::arch::aarch64::{__crc32cb, __crc32cd, __crc32ch, __crc32cw};

    use super::{ROUNDS, combine};

    /// The register after `bytes`, starting from `state`.
    #[target_feature(enable = "crc")]
    pub(super) fn raw(mut state: u32, mut bytes: &[u8]) -> u32 {
        for (stream, table) in ROUNDS {
            while bytes.len() >= 3 * stream {
                let (a, rest) = bytes.split_at(stream);
                let (b, rest) = rest.split_at(stream);
                let (c, rest) = rest.split_at(stream);
                let (mut x, mut y, mut z) = (state, 0, 0);
                for ((a, b), c) in super::words(a).zip(super::words(b)).zip(super::words(c)) {
                    x = __crc32cd(x, a);
                    y = __crc32cd(y, b);
                    z = __crc32cd(z, c);
                }
                state = combine(table, x, y, z);
                bytes = rest;
            }
        }
        let mut rem = bytes;
        while let Some((word, rest)) = crate::split_prefix::<8>(rem) {
            rem = rest;
            state = __crc32cd(state, u64::from_le_bytes(*word));
        }
        if let Some((w, rest)) = crate::split_prefix::<4>(rem) {
            state = __crc32cw(state, u32::from_le_bytes(*w));
            rem = rest;
        }
        if let Some((h, rest)) = crate::split_prefix::<2>(rem) {
            state = __crc32ch(state, u16::from_le_bytes(*h));
            rem = rest;
        }
        if let Some((&byte, _)) = rem.split_first() {
            state = __crc32cb(state, byte);
        }
        state
    }
}

#[cfg(test)]
mod tests {
    use blaze_sim::Config;

    use super::*;
    use crate::rng::SplitMix64;

    /// The reference every path is checked against: the bitwise definition, one bit a step.
    fn bitwise(bytes: &[u8]) -> u32 {
        let mut crc = !0u32;
        for &byte in bytes {
            crc ^= u32::from(byte);
            for _ in 0..8 {
                crc = if crc & 1 == 1 { (crc >> 1) ^ POLY } else { crc >> 1 };
            }
        }
        !crc
    }

    fn extend_portable(crc: u32, bytes: &[u8]) -> u32 {
        !portable(!crc, bytes)
    }

    #[cfg(target_arch = "x86_64")]
    fn extend_sse42(crc: u32, bytes: &[u8]) -> u32 {
        assert!(std::arch::is_x86_feature_detected!("sse4.2"));
        // SAFETY: the CPU has SSE4.2, asserted just above.
        !unsafe { x86::raw(!crc, bytes) }
    }

    #[cfg(target_arch = "aarch64")]
    fn extend_crc(crc: u32, bytes: &[u8]) -> u32 {
        assert!(std::arch::is_aarch64_feature_detected!("crc"));
        // SAFETY: the CPU has the CRC instructions, asserted just above.
        !unsafe { arm::raw(!crc, bytes) }
    }

    /// Every path this CPU can run, the portable one first, for the differential tests.
    fn paths() -> Vec<(&'static str, fn(u32, &[u8]) -> u32)> {
        let mut out: Vec<(&'static str, fn(u32, &[u8]) -> u32)> =
            vec![("portable", extend_portable)];
        #[cfg(target_arch = "x86_64")]
        if std::arch::is_x86_feature_detected!("sse4.2") {
            out.push(("sse4.2", extend_sse42));
        }
        #[cfg(target_arch = "aarch64")]
        if std::arch::is_aarch64_feature_detected!("crc") {
            out.push(("crc", extend_crc));
        }
        out
    }

    fn noise(len: usize, seed: u64) -> Vec<u8> {
        let mut out = vec![0; len];
        SplitMix64::new(seed).fill(&mut out);
        out
    }

    #[test]
    fn known_vectors() {
        assert_eq!(crc32c(b"123456789"), 0xE306_9283);
        assert_eq!(crc32c(b""), 0);
        assert_eq!(crc32c(b"a"), 0xC1D0_4330);
        assert_eq!(crc32c(&[0; 32]), 0x8A91_36AA);
        assert_eq!(crc32c(&[0xff; 32]), 0x62A8_AB43);
        for (name, path) in paths() {
            assert_eq!(path(0, b"123456789"), 0xE306_9283, "{name}");
            assert_eq!(path(0, b""), 0, "{name}");
            assert_eq!(path(0, b"a"), 0xC1D0_4330, "{name}");
            assert_eq!(path(0, &[0; 32]), 0x8A91_36AA, "{name}");
            assert_eq!(path(0, &[0xff; 32]), 0x62A8_AB43, "{name}");
        }
    }

    #[test]
    fn castagnoli_key_lengths_and_unaligned_slices() {
        let buf = noise(1024 + 16, 42);
        for &len in &[0usize, 1, 2, 3, 4, 5, 6, 7, 8, 55, 64, 1024] {
            for &offset in &[0usize, 1, 3, 5, 7] {
                let slice = &buf[offset..offset + len];
                let want = bitwise(slice);
                assert_eq!(crc32c(slice), want, "crc32c offset={offset} len={len}");
                for (name, path) in paths() {
                    assert_eq!(path(0, slice), want, "{name}: offset={offset} len={len}");
                }
            }
        }
    }

    #[test]
    fn every_path_is_the_bitwise_definition() {
        // Under Miri, enough lengths to cross whole words and every remainder.
        let (offsets, most) = if cfg!(miri) { (4, 40) } else { (16, 300) };
        let buffer = noise(most + 16, 1);
        let mut rng = SplitMix64::new(2);
        for offset in 0..offsets {
            for len in 0..=most {
                let bytes = &buffer[offset..offset + len];
                let want = bitwise(bytes);
                let start = rng.next_u32();
                assert_eq!(crc32c(bytes), want, "{offset}+{len}");
                for (name, path) in paths() {
                    assert_eq!(path(0, bytes), want, "{name}: {offset}+{len}");
                    assert_eq!(
                        path(start, bytes),
                        extend_portable(start, bytes),
                        "{name}: {offset}+{len} from {start:#x}"
                    );
                }
            }
        }
    }

    /// Lengths around both sizes of three-stream rounds, whole groups of every size the image
    /// uses, and the lengths of the store's longer records.
    #[test]
    fn every_path_agrees_on_groups() {
        let lens = [
            1535,
            1536,
            1537,
            3072 + 9,
            4096,
            10_000,
            12_287,
            12_288,
            12_289,
            12_288 + 1536,
            16_384,
            24_576 + 5,
            40_000,
            65_536,
            65_536 + 3,
            100_001,
            1 << 20,
        ];
        // Under Miri, each side of one `SMALL` and one `STREAM` round and a round of each.
        let miri_lens = [1535, 1536, 1537, 3072 + 9, 12_287, 12_288, 12_289, 12_288 + 1536];
        let (lens, offsets): (&[usize], &[usize]) =
            if cfg!(miri) { (&miri_lens, &[0, 1, 7]) } else { (&lens, &[0, 1, 3, 7, 8, 15]) };
        let longest = lens.iter().copied().max().expect("lengths");
        let buffer = noise(longest.max(65_536) + 16, 3);
        let mut rng = SplitMix64::new(4);
        for &offset in offsets {
            for &len in lens {
                let bytes = &buffer[offset..offset + len];
                let start = rng.next_u32();
                let want = extend_portable(start, bytes);
                for (name, path) in paths() {
                    assert_eq!(path(0, bytes), extend_portable(0, bytes), "{name}: {offset}+{len}");
                    assert_eq!(path(start, bytes), want, "{name}: {offset}+{len} from {start:#x}");
                }
            }
        }
        let checked = if cfg!(miri) { 4096 } else { 65_536 };
        assert_eq!(crc32c(&buffer[..checked]), bitwise(&buffer[..checked]));
    }

    #[test]
    fn extend_continues_a_crc() {
        let (len, splits) = if cfg!(miri) { (13_000, 6) } else { (50_000, 200) };
        let bytes = noise(len, 5);
        let mut rng = SplitMix64::new(6);
        let whole = crc32c(&bytes);
        for _ in 0..splits {
            let at = rng.index(bytes.len() + 1);
            let (a, b) = bytes.split_at(at);
            assert_eq!(extend(crc32c(a), b), whole, "split at {at}");
            for (name, path) in paths() {
                assert_eq!(path(path(0, a), b), whole, "{name}: split at {at}");
            }
        }
        for at in 0..=64 {
            let (a, b) = bytes[..64].split_at(at);
            assert_eq!(extend(crc32c(a), b), crc32c(&bytes[..64]), "split at {at}");
        }
    }

    #[cfg(any(target_arch = "x86_64", target_arch = "aarch64"))]
    #[test]
    fn shift_is_stream_zero_bytes() {
        let mut rng = SplitMix64::new(7);
        for (stream, table) in ROUNDS {
            let zeros = vec![0u8; stream];
            let random = if cfg!(miri) { 2 } else { 100 };
            for state in
                [0, 1, !0, 0x8000_0000].into_iter().chain((0..random).map(|_| rng.next_u32()))
            {
                assert_eq!(shift(table, state), portable(state, &zeros), "{stream}: {state:#x}");
            }
        }
    }

    /// Any one flipped bit of a group changes its CRC: what makes every corruption of one bit
    /// a corruption the image and the store name.
    #[test]
    fn one_flipped_bit_changes_the_crc() {
        let len = if cfg!(miri) { 256 } else { 4096 };
        let mut bytes = noise(len, 8);
        let whole = crc32c(&bytes);
        for bit in (0..len * 8).step_by(13) {
            bytes[bit / 8] ^= 1 << (bit % 8);
            assert_ne!(crc32c(&bytes), whole, "bit {bit}");
            bytes[bit / 8] ^= 1 << (bit % 8);
        }
    }

    #[test]
    fn a_crc_allocates_nothing() {
        let bytes = noise(if cfg!(miri) { 13_000 } else { 70_000 }, 9);
        let crc = blaze_alloc_count::assert_at_most(0, "crc32c", || crc32c(&bytes));
        assert_eq!(crc, extend_portable(0, &bytes));
    }

    #[test]
    fn matches_the_bitwise_definition() {
        blaze_sim::check(Config::cases(if cfg!(miri) { 16 } else { 256 }), |tape| {
            // Under Miri, short inputs: every_path_agrees_on_groups takes the long rounds.
            let bytes: Vec<u8> = tape.bytes(0..=if cfg!(miri) { 2_000 } else { 39_999 }, "bytes");
            let at: usize = tape.int_in(0..=bytes.len(), "at");
            let want = bitwise(&bytes);
            assert_eq!(crc32c(&bytes), want);
            let (a, b) = bytes.split_at(at);
            assert_eq!(extend(crc32c(a), b), want);
            for (name, path) in paths() {
                assert_eq!(path(0, &bytes), want, "{}", name);
            }
        });
    }
}

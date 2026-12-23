//! foldhash's fast hasher under its fixed seed (foldhash 0.2.0, `foldhash::fast::FixedState`,
//! by Orson Peters, Zlib licensed), written here so this crate depends on no crate from outside
//! the workspace (docs/plan/design/bottom.md, "Also decided on 2026-11-15"). Bit for bit
//! foldhash's on every 64-bit target with a widening multiply (all of blaze's hosts): the same
//! constants, the same sponge for integers, the same short and long byte paths, so a table's
//! layout and every hash a test pinned is unchanged. `tests::fold_is_foldhash` holds it to the
//! crate it replaces.
//!
//! The one change is the loads: eight bytes are read with `from_ne_bytes` on a checked slice,
//! not an unchecked unaligned read, so the file has no unsafe code. The bytes and their order
//! are the same.

/// Constants of high entropy: hexadecimal digits of pi, as foldhash takes them.
const ARBITRARY3: u64 = 0x082e_fa98_ec4e_6c89;
const ARBITRARY6: u64 = 0xc0ac_29b7_c97c_50dd;
const ARBITRARY7: u64 = 0x3f84_d5b5_b547_0917;
pub(crate) const ARBITRARY8: u64 = 0x9216_d5d9_8979_fb1b;
const ARBITRARY9: u64 = 0xd131_0ba6_98df_b5ac;
const ARBITRARY10: u64 = 0x2ffd_72db_d01a_dfb7;
const ARBITRARY11: u64 = 0xb8e1_afed_6a26_7e96;

/// foldhash's fixed shared seed (`SharedSeed::global_fixed`).
const SEEDS: [u64; 6] = [ARBITRARY6, ARBITRARY7, ARBITRARY8, ARBITRARY9, ARBITRARY10, ARBITRARY11];

/// foldhash's `fast::FoldHasher` on [`SEEDS`].
#[derive(Clone)]
pub(crate) struct Fold {
    accumulator: u64,
    sponge: u128,
    sponge_len: u8,
}

impl Fold {
    /// `foldhash::fast::FixedState::with_seed(seed).build_hasher()`: `seed` 0 is the default.
    #[inline(always)]
    pub(crate) const fn with_seed(seed: u64) -> Fold {
        Fold { accumulator: seed ^ ARBITRARY3, sponge: 0, sponge_len: 0 }
    }

    /// An integer of `bits` bits into the 128-bit sponge, folded into the accumulator first
    /// when it would overflow.
    #[inline(always)]
    fn write_num(&mut self, x: u128, bits: u8) {
        if u32::from(self.sponge_len) + u32::from(bits) > 128 {
            self.accumulator = self.fold_word(self.sponge);
            self.sponge = x;
            self.sponge_len = bits;
        } else {
            self.sponge |= x << self.sponge_len;
            self.sponge_len += bits;
        }
    }

    #[inline(always)]
    fn fold_word(&self, word: u128) -> u64 {
        let (lo, hi) = halves(word);
        folded_multiply(lo ^ self.accumulator, hi ^ ARBITRARY6)
    }
}

impl core::hash::Hasher for crate::FixedHasher {
    #[inline(always)]
    fn write(&mut self, bytes: &[u8]) {
        // A length-dependent rotation of the accumulator, which defeats length extension
        // through the overlapping reads below.
        let len = bytes.len();
        let [low, ..] = len.to_le_bytes();
        self.0.accumulator = self.0.accumulator.rotate_right(u32::from(low & 63));
        self.0.accumulator = if len <= 16 {
            hash_bytes_short(bytes, self.0.accumulator)
        } else {
            hash_bytes_long(bytes, self.0.accumulator)
        };
    }

    #[inline(always)]
    fn write_u8(&mut self, it: u8) {
        self.0.write_num(u128::from(it), 8);
    }

    #[inline(always)]
    fn write_u16(&mut self, it: u16) {
        self.0.write_num(u128::from(it), 16);
    }

    #[inline(always)]
    fn write_u32(&mut self, it: u32) {
        self.0.write_num(u128::from(it), 32);
    }

    #[inline(always)]
    fn write_u64(&mut self, it: u64) {
        self.0.write_num(u128::from(it), 64);
    }

    #[inline(always)]
    fn write_u128(&mut self, it: u128) {
        self.0.accumulator = self.0.fold_word(it);
    }

    #[inline(always)]
    fn write_usize(&mut self, it: usize) {
        #[cfg(target_pointer_width = "32")]
        self.0.write_num(u128::from(u32::from_ne_bytes(it.to_ne_bytes())), 32);
        #[cfg(target_pointer_width = "64")]
        self.0.write_num(u128::from(u64::from_ne_bytes(it.to_ne_bytes())), 64);
    }

    #[inline(always)]
    fn finish(&self) -> u64 {
        if self.0.sponge_len > 0 {
            self.0.fold_word(self.0.sponge)
        } else {
            self.0.accumulator
        }
    }
}

/// Low and high words in numeric order, independent of the host's byte order.
#[inline(always)]
pub(crate) const fn halves(word: u128) -> (u64, u64) {
    let [a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p] = word.to_le_bytes();
    (u64::from_le_bytes([a, b, c, d, e, f, g, h]), u64::from_le_bytes([i, j, k, l, m, n, o, p]))
}

/// The full 64 by 64 to 128-bit product, its halves XORed: the middle bits of a product move
/// most with its inputs, and they are the top of the low half and the bottom of the high.
#[inline(always)]
pub(crate) const fn folded_multiply(x: u64, y: u64) -> u64 {
    const fn widen(value: u64) -> u128 {
        let [a, b, c, d, e, f, g, h] = value.to_le_bytes();
        u128::from_le_bytes([a, b, c, d, e, f, g, h, 0, 0, 0, 0, 0, 0, 0, 0])
    }
    let full = widen(x).wrapping_mul(widen(y));
    let (lo, hi) = halves(full);
    lo ^ hi
}

/// Read one fixed-width block and leave the remaining bytes for the next round.
#[inline(always)]
pub(crate) fn take_block<const N: usize>(bytes: &[u8]) -> Option<([u8; N], &[u8])> {
    let head = bytes.get(..N)?;
    let mut block = [0; N];
    block.copy_from_slice(head);
    Some((block, bytes.get(N..)?))
}

#[inline(always)]
fn ends<const N: usize>(bytes: &[u8]) -> Option<([u8; N], [u8; N])> {
    let (first, _) = take_block::<N>(bytes)?;
    let (last, _) = take_block::<N>(bytes.get(bytes.len().checked_sub(N)?..)?)?;
    Some((first, last))
}

/// At most 16 bytes.
#[inline(always)]
fn hash_bytes_short(bytes: &[u8], accumulator: u64) -> u64 {
    let mut s0 = accumulator;
    let mut s1 = ARBITRARY7;
    if let Some((lo, hi)) = ends::<8>(bytes) {
        s0 ^= u64::from_ne_bytes(lo);
        s1 ^= u64::from_ne_bytes(hi);
    } else if let Some((lo, hi)) = ends::<4>(bytes) {
        s0 ^= u64::from(u32::from_ne_bytes(lo));
        s1 ^= u64::from(u32::from_ne_bytes(hi));
    } else if let (Some(&lo), Some(&mid), Some(&hi)) =
        (bytes.first(), bytes.get(bytes.len() / 2), bytes.last())
    {
        s0 ^= u64::from(lo);
        s1 ^= (u64::from(hi) << 8) | u64::from(mid);
    }
    folded_multiply(s0, s1)
}

/// Fold a pair of equal-sized blocks, one native word per lane.
#[inline(always)]
fn fold_lanes(lanes: &mut [u64], mut a: &[u8], mut b: &[u8]) {
    debug_assert_eq!(lanes.len() * 8, a.len());
    debug_assert_eq!(a.len(), b.len());
    for lane in lanes {
        if let (Some((x, xs)), Some((y, ys))) = (take_block::<8>(a), take_block::<8>(b)) {
            *lane =
                folded_multiply(u64::from_ne_bytes(x) ^ *lane, u64::from_ne_bytes(y) ^ ARBITRARY6);
            a = xs;
            b = ys;
        }
    }
}

/// More than 16 bytes: six lanes past 256, four past 128, then up to eight words from each end.
#[cold]
#[inline(never)]
fn hash_bytes_long(mut v: &[u8], accumulator: u64) -> u64 {
    let mut lanes = SEEDS.map(|seed| accumulator.wrapping_add(seed));
    let [first, ..] = &mut lanes;
    *first = accumulator;
    let wide = v.len() > 256;
    while v.len() > 256 {
        let (block, tail) = v.split_at(96);
        let (left, right) = block.split_at(48);
        fold_lanes(&mut lanes, left, right);
        v = tail;
    }
    let [a, b, c, d, e, f] = lanes;
    let mut four = if wide { [a ^ e, b ^ f, c, d] } else { [a, b, c, d] };
    let medium = v.len() > 128;
    while v.len() > 128 {
        let (block, tail) = v.split_at(64);
        let (left, right) = block.split_at(32);
        fold_lanes(&mut four, left, right);
        v = tail;
    }
    let [a, b, c, d] = four;
    let mut pair = if medium { [a ^ c, b ^ d] } else { [a, b] };

    // The first and last pairs may overlap. Only 32, 64 and 96 add another pair.
    let mut front = v;
    let mut back = v;
    for threshold in [16, 32, 64, 96] {
        if v.len() < threshold {
            break;
        }
        // Each threshold guarantees at least one more block at both ends.
        let (a, rest) = front.split_at(16);
        let (prefix, b) = back.split_at(back.len() - 16);
        fold_lanes(&mut pair, a, b);
        front = rest;
        back = prefix;
    }
    let [a, b] = pair;
    a ^ b
}

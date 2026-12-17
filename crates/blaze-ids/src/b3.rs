//! BLAKE3 IDs use the workspace engine's framing, IV and message permutation.
//! Full native batches specialize its compression on transposed words.

#[cfg(all(test, not(blaze_check)))]
mod tests;

pub use blaze_blake3::{BLOCK_LEN, CHUNK_LEN, OUT_LEN};
use blaze_blake3::{
    CHUNK_END, CHUNK_START, PARENT, ROOT, broadcast, bytes_of,
    lanes::{block_words, columns, rows_of},
};

/// What [`context_key`] makes of a key-derivation context, the key every input under that
/// context is hashed with.
pub type ContextKey = [u8; 32];

/// The BLAKE3 blaze is built with.
pub const BACKEND: &str = "blaze-blake3";

/// A message's hash, in BLAKE3's own mode, its key the IV.
#[inline]
#[blaze::pure(
    trusted = "CPU dispatch selects equivalent compression widths. The cached feature bits cannot change the digest."
)]
pub fn hash(bytes: &[u8]) -> [u8; 32] {
    match tree(None, &[], bytes) {
        Some(digest) => digest,
        None => blaze_blake3::hash(bytes),
    }
}

/// `context`'s key for [`derive_key_with`] and [`Hasher::new_from_context_key`]: official
/// BLAKE3's `hazmat::hash_derive_key_context`.
#[inline]
#[blaze::pure(
    trusted = "CPU dispatch selects equivalent compression widths. The cached feature bits cannot change the digest."
)]
pub fn context_key(context: &str) -> ContextKey {
    blaze_blake3::context_key(context)
}

/// `material`'s derived key under the context whose [`context_key`] is `key`: what a
/// [`Hasher::new_from_context_key`] fed `material` finalizes to, with no hasher.
#[inline]
#[blaze::pure(
    trusted = "CPU dispatch selects equivalent compression widths. The cached feature bits cannot change the digest."
)]
pub fn derive_key_with(key: &ContextKey, material: &[u8]) -> [u8; 32] {
    match tree(Some(key), &[], material) {
        Some(digest) => digest,
        None => blaze_blake3::derive_key_with(key, material),
    }
}

/// Four scalar lanes on AArch64. AVX-512 short-input dispatch overrides the x86 width.
pub(crate) const LANES: usize = if cfg!(target_arch = "aarch64") { 4 } else { 8 };

pub(crate) const BLOCK_LEN_U32: u32 = {
    assert!(BLOCK_LEN <= u32::MAX as usize);
    BLOCK_LEN as u32
};

type Cv = [u32; 8];

/// A full vector of chunks or more. The optional extent header occupies part of
/// block zero. No concatenation or scratch buffer proportional to the input.
#[inline]
pub(crate) fn tree(context: Option<&ContextKey>, prefix: &[u8], bytes: &[u8]) -> Option<[u8; 32]> {
    let len = prefix.len().checked_add(bytes.len())?;
    // Only AVX2 benefits from this transposed tree. Decode the key only on that path.
    if !cfg!(all(not(mblaze), target_arch = "x86_64"))
        || prefix.len() > BLOCK_LEN
        || len < LANES * CHUNK_LEN
        || !blaze_blake3::cpu::has(blaze_blake3::cpu::Feature::Avx2)
    {
        return None;
    }
    let (key, flags) = match context {
        Some(key) => (blaze_blake3::words_of(key), blaze_blake3::DERIVE_KEY_MATERIAL),
        None => (blaze_blake3::IV, 0),
    };
    let root = subtree::<LANES>(&key, flags, prefix, bytes, 0, ROOT)?;
    Some(bytes_of(&root))
}

/// Split just before the last (possibly incomplete) power-of-two subtree.
/// Only the top compression takes ROOT. Recursion is bounded by the bit width
/// of the chunk count, and only the rightmost tail can need the stream engine.
pub(crate) fn subtree<const N: usize>(
    key: &Cv, flags: u32, prefix: &[u8], bytes: &[u8], counter: u64, root: u32,
) -> Option<Cv> {
    let len = prefix.len().checked_add(bytes.len())?;
    if len == N * CHUNK_LEN || len == 2 * N * CHUNK_LEN {
        return stripe::<N>(key, flags, prefix, bytes, counter, root);
    }
    if len < N * CHUNK_LEN {
        if root != 0 {
            return None;
        }
        let mut tail = SubtreeHasher::new(key, flags, counter);
        return Some(tail.update(prefix).update(bytes).finalize_non_root());
    }
    let split = 1usize << (len - 1).ilog2();
    let offset = split.checked_sub(prefix.len())?;
    let a = subtree::<N>(key, flags, prefix, bytes.get(..offset)?, counter, 0)?;
    let next = counter.checked_add((split / CHUNK_LEN) as u64)?;
    let b = subtree::<N>(key, flags, &[], bytes.get(offset..)?, next, 0)?;
    Some(parent(key, flags | root, a, b))
}

fn parent(key: &Cv, flags: u32, left: Cv, right: Cv) -> Cv {
    let block = parent_words(left, right);
    let [a, b, c, d, e, f, g, h, ..] =
        blaze_blake3::compress(key, &block, 0, BLOCK_LEN_U32, flags | PARENT);
    [a, b, c, d, e, f, g, h]
}

fn parent_words<T>(left: [T; 8], right: [T; 8]) -> [T; 16] {
    let [a, b, c, d, e, f, g, h] = left;
    let [i, j, k, l, m, n, o, p] = right;
    [a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p]
}

/// With two vectors, lane i of the first holds chunk 2i and lane i of the
/// second holds chunk 2i+1. Their columns are already in parent message order.
fn stripe<const N: usize>(
    key: &Cv, flags: u32, prefix: &[u8], bytes: &[u8], counter: u64, root: u32,
) -> Option<Cv> {
    let step = (prefix.len() + bytes.len()) / (N * CHUNK_LEN);
    let initial = broadcast::<N>(key);
    let chunks = |odd: usize| {
        // Gather the first blocks once. Only chunk zero can straddle the header.
        let mut rows = [[0u32; 16]; N];
        const TRAILING: usize = CHUNK_LEN / BLOCK_LEN - 1;
        let mut tails = [[&[0u8; BLOCK_LEN]; N]; TRAILING];
        let mut lo = [0u32; N];
        let mut hi = [0u32; N];
        for (lane, ((row, low), high)) in rows.iter_mut().zip(&mut lo).zip(&mut hi).enumerate() {
            let chunk = step * lane + odd;
            let number = counter.checked_add(chunk as u64)?;
            let [a, b, c, d, e, f, g, h] = number.to_le_bytes();
            *low = u32::from_le_bytes([a, b, c, d]);
            *high = u32::from_le_bytes([e, f, g, h]);
            let end = ((chunk + 1) * CHUNK_LEN).checked_sub(prefix.len())?;
            let begin = end.saturating_sub(CHUNK_LEN);
            let data = bytes.get(begin..end)?;
            let trailing = if chunk == 0 && !prefix.is_empty() {
                let take = BLOCK_LEN.checked_sub(prefix.len())?;
                let head = data.get(..take)?;
                let mut first = [0u8; BLOCK_LEN];
                for (dst, src) in first.iter_mut().zip(prefix.iter().chain(head)) {
                    *dst = *src;
                }
                *row = block_words(&first);
                data.get(take..)?
            } else {
                let (head, rest) = crate::split_prefix::<BLOCK_LEN>(data)?;
                *row = block_words(head);
                rest
            };
            let mut remaining = trailing;
            for batch in &mut tails {
                let (block, rest) = crate::split_prefix::<BLOCK_LEN>(remaining)?;
                *batch.get_mut(lane)? = block;
                remaining = rest;
            }
        }
        let full = [BLOCK_LEN_U32; N];
        let mut cv = compress(&initial, &columns(&rows), lo, hi, full, flags | CHUNK_START);
        for (index, batch) in tails.iter().enumerate() {
            for (row, &block) in rows.iter_mut().zip(batch) {
                *row = block_words(block);
            }
            let end = if index + 1 == TRAILING { CHUNK_END } else { 0 };
            cv = compress(&cv, &columns(&rows), lo, hi, full, flags | end);
        }
        Some(cv)
    };
    let mut cv = chunks(0)?;
    if step == 2 {
        let right = chunks(1)?;
        let message = parent_words(cv, right);
        cv = compress(&initial, &message, [0; N], [0; N], [BLOCK_LEN_U32; N], flags | PARENT);
    }
    let mut nodes = rows_of(&cv);
    let mut count = N;
    while count > 2 {
        count /= 2;
        for i in 0..count {
            let &[left, right, ..] = nodes.get(2 * i..)? else { return None };
            *nodes.get_mut(i)? = parent(key, flags, left, right);
        }
    }
    let &[left, right, ..] = nodes.as_slice() else { return None };
    Some(parent(key, flags | root, left, right))
}

/// The first eight words of each compression. Only AVX2 uses a specialized kernel here.
#[inline(always)]
#[cfg_attr(
    all(not(mblaze), target_arch = "x86_64"),
    expect(unsafe_code, reason = "target-feature calls require detected AVX2")
)]
pub(crate) fn compress<const N: usize>(
    cv: &[[u32; N]; 8],
    message: &[[u32; N]; 16],
    low: [u32; N],
    high: [u32; N],
    len: [u32; N],
    flags: u32,
) -> [[u32; N]; 8] {
    #[cfg(all(not(mblaze), target_arch = "x86_64"))]
    if N == 8 && blaze_blake3::cpu::has(blaze_blake3::cpu::Feature::Avx2) {
        // SAFETY: has checks AVX2 and OS support for saving YMM registers.
        return unsafe { native::block(cv, message, low, high, len, flags) };
    }
    blaze_blake3::lanes::compress(cv, message, low, high, len, flags)
}

#[cfg(all(test, not(blaze_check)))]
#[test]
fn native_lanes_preserve_counter_carry_and_lengths() {
    fn compare<const N: usize>() {
        let mut cv = broadcast::<N>(&blaze_blake3::IV);
        let mut words = [[0; N]; 16];
        let mut counters = [0u64; N];
        let mut low = [0; N];
        let mut high = [0; N];
        let mut lengths = [0; N];
        for lane in 0..N {
            for row in &mut cv {
                row[lane] ^= lane as u32;
            }
            for word in 0..16 {
                words[word][lane] = ((word * N + lane) as u32).wrapping_mul(0x9e37_79b9);
            }
            counters[lane] = (1u64 << 32) - 2 + lane as u64;
            low[lane] = counters[lane] as u32;
            high[lane] = (counters[lane] >> 32) as u32;
            lengths[lane] = 64 - 3 * lane as u32;
        }
        let flags = blaze_blake3::CHUNK_END | blaze_blake3::DERIVE_KEY_MATERIAL;
        let result = compress(&cv, &words, low, high, lengths, flags);
        for lane in 0..N {
            let mut key = [0; 8];
            let mut block = [0; 16];
            for (dst, column) in key.iter_mut().zip(&cv) {
                *dst = column[lane];
            }
            for (dst, column) in block.iter_mut().zip(&words) {
                *dst = column[lane];
            }
            let reference = blaze_blake3::compress(&key, &block, counters[lane], lengths[lane], flags);
            for word in 0..8 {
                assert_eq!(result[word][lane], reference[word]);
            }
        }
    }
    compare::<4>();
    compare::<8>();
}

#[cfg(all(not(mblaze), target_arch = "x86_64"))]
mod native {
    use core::simd::Simd;

    use blaze_blake3::{IV, SCHEDULE};

    use core::arch::x86_64::{
        __m256i as Word, _mm256_add_epi32 as add, _mm256_broadcastsi128_si256, _mm256_or_si256,
        _mm256_shuffle_epi8, _mm256_slli_epi32, _mm256_srli_epi32, _mm256_xor_si256 as xor,
        _mm_setr_epi8,
    };

    const WIDTH: usize = 8;

    // VPSHUFB indexes within each 128-bit half. Byte zero is the low byte.
    macro_rules! rotate {
        ($x:expr, 16) => {{
            let mask = _mm_setr_epi8(2, 3, 0, 1, 6, 7, 4, 5, 10, 11, 8, 9, 14, 15, 12, 13);
            _mm256_shuffle_epi8($x, _mm256_broadcastsi128_si256(mask))
        }};
        ($x:expr, 8) => {{
            let mask = _mm_setr_epi8(1, 2, 3, 0, 5, 6, 7, 4, 9, 10, 11, 8, 13, 14, 15, 12);
            _mm256_shuffle_epi8($x, _mm256_broadcastsi128_si256(mask))
        }};
        ($x:expr, $r:literal) => {{
            let x = $x;
            _mm256_or_si256(_mm256_srli_epi32::<$r>(x), _mm256_slli_epi32::<{ 32 - $r }>(x))
        }};
    }

    #[inline]
    #[target_feature(enable = "avx2")]
    pub(super) fn block<const N: usize>(
        cv: &[[u32; N]; 8],
        message: &[[u32; N]; 16],
        low: [u32; N],
        high: [u32; N],
        len: [u32; N],
        flags: u32,
    ) -> [[u32; N]; 8] {
        // The dispatch above calls this only for N == WIDTH. Both resizes
        // are identity swizzles and need no runtime slice length checks.
        let load = |words: &[u32; N]| Word::from(Simd::<u32, N>::from_array(*words).resize::<WIDTH>(0));
        let splat = |word| Word::from(Simd::<u32, WIDTH>::splat(word));
        let m = message.map(|words| load(&words));
        let [a, b, c, d, e, f, g, h] = cv.map(|words| load(&words));
        let [i, j, k, l, ..] = IV;
        let [
            mut s0, mut s1, mut s2, mut s3, mut s4, mut s5, mut s6, mut s7,
            mut s8, mut s9, mut s10, mut s11, mut s12, mut s13, mut s14, mut s15,
        ] = [
            a, b, c, d, e, f, g, h,
            splat(i), splat(j), splat(k), splat(l),
            load(&low), load(&high), load(&len), splat(flags),
        ];
        macro_rules! g {
            ($a:ident, $b:ident, $c:ident, $d:ident, $x:expr, $y:expr) => {{
                $a = add(add($a, $b), $x);
                $d = rotate!(xor($d, $a), 16);
                $c = add($c, $d);
                $b = rotate!(xor($b, $c), 12);
                $a = add(add($a, $b), $y);
                $d = rotate!(xor($d, $a), 8);
                $c = add($c, $d);
                $b = rotate!(xor($b, $c), 7);
            }};
        }
        // Constant indices keep the permutation out of the register data path.
        macro_rules! round {
            ($order:expr) => {{
                const T: [usize; 16] = $order;
                g!(s0, s4, s8, s12, m[T[0]], m[T[1]]);
                g!(s1, s5, s9, s13, m[T[2]], m[T[3]]);
                g!(s2, s6, s10, s14, m[T[4]], m[T[5]]);
                g!(s3, s7, s11, s15, m[T[6]], m[T[7]]);
                g!(s0, s5, s10, s15, m[T[8]], m[T[9]]);
                g!(s1, s6, s11, s12, m[T[10]], m[T[11]]);
                g!(s2, s7, s8, s13, m[T[12]], m[T[13]]);
                g!(s3, s4, s9, s14, m[T[14]], m[T[15]]);
            }};
        }
        round!([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]);
        round!(SCHEDULE);
        round!(permutation(2));
        round!(permutation(3));
        round!(permutation(4));
        round!(permutation(5));
        round!(permutation(6));
        let mut out = [[0; N]; 8];
        let left = [s0, s1, s2, s3, s4, s5, s6, s7];
        let right = [s8, s9, s10, s11, s12, s13, s14, s15];
        for ((dst, left), right) in out.iter_mut().zip(left).zip(right) {
            *dst = Simd::<u32, WIDTH>::from(xor(left, right)).resize::<N>(0).to_array();
        }
        out
    }

    const fn permutation(mut round: usize) -> [usize; 16] {
        let mut order = SCHEDULE;
        while round > 1 {
            let prev = order;
            let mut i = 0;
            while i < 16 {
                order[i] = prev[SCHEDULE[i]];
                i += 1;
            }
            round -= 1;
        }
        order
    }
}

/// A message fed in pieces: `new` (the plain hash), `new_derive_key(context)` and
/// `new_from_context_key(key)`, then `update`s and `finalize`.
pub use blaze_blake3::Hasher;

/// Parallel BLAKE3 Merkle subtree primitives: hash aligned power-of-two stripes independently with
/// [`SubtreeHasher`] and fold their chaining values into the final 32-byte digest with
/// [`finalize_subtrees`] (and its keyed / context-key variants).
pub use blaze_blake3::{
    SubtreeHasher, finalize_subtrees, finalize_subtrees_from_context_key, finalize_subtrees_keyed,
    finalize_subtrees_on, finalize_subtrees_with,
};

/// [`crate::ContentId::of_many_in`]'s way through what [`crate::many`]'s last blocks don't
/// cover: every block of a one-chunk input before its last in [`crate::many::leading_lanes`],
/// a lane each, and an input longer than a chunk through [`derive_key_with`].
#[cfg(feature = "radix")]
pub(crate) struct Many;

#[cfg(feature = "radix")]
impl crate::many::Leading for Many {
    fn leading_blocks(
        key: &[u32; 8],
        inputs: &[&[u8]],
        members: &[u32],
        blocks: usize,
        cvs: &mut blaze_own::Vec<[u32; 8], impl core::alloc::Allocator>,
    ) {
        crate::many::leading_lanes(key, inputs, members, blocks, cvs);
    }

    fn long(key: &ContextKey, input: &[u8]) -> [u8; 32] {
        derive_key_with(key, input)
    }
}

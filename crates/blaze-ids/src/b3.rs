//! BLAKE3 IDs use the workspace engine's framing, IV and message permutation.
//! Full native batches specialize its compression on transposed words.

#[cfg(all(test, not(blaze_check)))]
mod tests;

pub use blaze_blake3::{BLOCK_LEN, CHUNK_LEN, OUT_LEN};
use blaze_blake3::{
    CHUNK_END, CHUNK_START, PARENT, ROOT,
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
    tree(&blaze_blake3::IV, 0, &[], bytes)
        .unwrap_or_else(|| blaze_blake3::hash(bytes))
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
    tree(&words_of(key), blaze_blake3::DERIVE_KEY_MATERIAL, &[], material)
        .unwrap_or_else(|| blaze_blake3::derive_key_with(key, material))
}

/// One vector on NEON and AVX2. AVX-512 short-input dispatch overrides this.
pub(crate) const LANES: usize = if cfg!(target_arch = "aarch64") { 4 } else { 8 };

/// `bytes`' eight little-endian words.
pub(crate) fn words_of(bytes: &[u8; 32]) -> [u32; 8] {
    core::array::from_fn(|word| {
        u32::from_le_bytes([
            bytes[4 * word],
            bytes[4 * word + 1],
            bytes[4 * word + 2],
            bytes[4 * word + 3],
        ])
    })
}

type Cv = [u32; 8];

/// A full vector of chunks or more. The optional extent header occupies part of
/// block zero. No concatenation or scratch buffer proportional to the input.
pub(crate) fn tree(key: &Cv, flags: u32, prefix: &[u8], bytes: &[u8]) -> Option<[u8; 32]> {
    let len = prefix.len() + bytes.len();
    if len < LANES * CHUNK_LEN || cfg!(mblaze) {
        return None;
    }
    let native = cfg!(all(target_arch = "aarch64", target_feature = "neon", target_endian = "little"))
        || (cfg!(target_arch = "x86_64")
            && blaze_blake3::cpu::has(blaze_blake3::cpu::Feature::Avx2));
    if !native {
        return None;
    }
    debug_assert!(prefix.len() <= BLOCK_LEN);
    let root = subtree::<LANES>(key, flags, prefix, bytes, 0, ROOT);
    Some(core::array::from_fn(|i| root[i / 4].to_le_bytes()[i % 4]))
}

/// Split just before the last (possibly incomplete) power-of-two subtree.
/// Only the top compression takes ROOT. Recursion is bounded by the bit width
/// of the chunk count, and only the rightmost tail can need the stream engine.
pub(crate) fn subtree<const N: usize>(
    key: &Cv, flags: u32, prefix: &[u8], bytes: &[u8], counter: u64, root: u32,
) -> Cv {
    let len = prefix.len() + bytes.len();
    if len == N * CHUNK_LEN || len == 2 * N * CHUNK_LEN {
        return stripe::<N>(key, flags, prefix, bytes, counter, root);
    }
    if len < N * CHUNK_LEN {
        debug_assert_eq!(root, 0);
        let mut tail = SubtreeHasher::new(key, flags, counter);
        return tail.update(prefix).update(bytes).finalize_non_root();
    }
    let split = 1usize << (len - 1).ilog2();
    let (left, right) = bytes.split_at(split - prefix.len());
    let a = subtree::<N>(key, flags, prefix, left, counter, 0);
    let b = subtree::<N>(key, flags, &[], right, counter + (split / CHUNK_LEN) as u64, 0);
    parent(key, flags | root, a, b)
}

fn parent(key: &Cv, flags: u32, left: Cv, right: Cv) -> Cv {
    let mut block = [0; 16];
    block[..8].copy_from_slice(&left);
    block[8..].copy_from_slice(&right);
    let output = blaze_blake3::compress(key, &block, 0, BLOCK_LEN as u32, flags | PARENT);
    *output.first_chunk().expect("eight chaining words")
}

/// With two vectors, lane i of the first holds chunk 2i and lane i of the
/// second holds chunk 2i+1. Their columns are already in parent message order.
fn stripe<const N: usize>(
    key: &Cv, flags: u32, prefix: &[u8], bytes: &[u8], counter: u64, root: u32,
) -> Cv {
    let step = (prefix.len() + bytes.len()) / (N * CHUNK_LEN);
    let chunks = |odd: usize| {
        let offsets: [usize; N] = core::array::from_fn(|i| step * i + odd);
        let counters = offsets.map(|i| counter + i as u64);
        let lo = counters.map(|c| c as u32);
        let hi = counters.map(|c| (c >> 32) as u32);
        let mut cv = key.map(|w| [w; N]);
        for block in 0..CHUNK_LEN / BLOCK_LEN {
            let rows = offsets.map(|i| {
                let at = i * CHUNK_LEN + block * BLOCK_LEN;
                if at == 0 && !prefix.is_empty() {
                    let mut first = [0; BLOCK_LEN];
                    first[..prefix.len()].copy_from_slice(prefix);
                    first[prefix.len()..].copy_from_slice(&bytes[..BLOCK_LEN - prefix.len()]);
                    return block_words(&first);
                }
                let at = at - prefix.len();
                block_words(bytes[at..].first_chunk().expect("whole block in a full stripe"))
            });
            let start = if block == 0 { CHUNK_START } else { 0 };
            let end = if block + 1 == CHUNK_LEN / BLOCK_LEN { CHUNK_END } else { 0 };
            cv = compress(&cv, &columns(&rows), lo, hi, [BLOCK_LEN as u32; N], flags | start | end);
        }
        cv
    };
    let mut cv = chunks(0);
    if step == 2 {
        let mut message = [[0; N]; 16];
        message[..8].copy_from_slice(&cv);
        message[8..].copy_from_slice(&chunks(1));
        cv = compress(&key.map(|w| [w; N]), &message, [0; N], [0; N], [64; N], flags | PARENT);
    }
    let mut nodes = rows_of(&cv);
    let mut count = N;
    while count > 2 {
        count /= 2;
        for i in 0..count {
            nodes[i] = parent(key, flags, nodes[2 * i], nodes[2 * i + 1]);
        }
    }
    parent(key, flags | root, nodes[0], nodes[1])
}

/// The first eight words of each compression. Other widths (including AVX-512)
/// retain the workspace engine's portable lanes.
#[inline(always)]
#[cfg_attr(
    all(not(mblaze), any(
        target_arch = "x86_64",
        all(target_arch = "aarch64", target_feature = "neon", target_endian = "little")
    )),
    expect(unsafe_code, reason = "target-feature calls require baseline NEON or detected AVX2")
)]
pub(crate) fn compress<const N: usize>(
    cv: &[[u32; N]; 8],
    message: &[[u32; N]; 16],
    low: [u32; N],
    high: [u32; N],
    len: [u32; N],
    flags: u32,
) -> [[u32; N]; 8] {
    #[cfg(all(not(mblaze), target_arch = "aarch64", target_feature = "neon", target_endian = "little"))]
    if N == 4 {
        // SAFETY: NEON is enabled for the entire compilation target above.
        return unsafe { native::block(cv, message, low, high, len, flags) };
    }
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
        let cv = blaze_blake3::IV.map(|x| core::array::from_fn(|i| x ^ i as u32));
        let words: [[u32; N]; 16] = core::array::from_fn(|j| {
            core::array::from_fn(|i| ((j * N + i) as u32).wrapping_mul(0x9e37_79b9))
        });
        let counters: [u64; N] =
            core::array::from_fn(|i| (1u64 << 32) - 2 + i as u64);
        let lengths: [u32; N] = core::array::from_fn(|i| 64 - 3 * i as u32);
        let flags = blaze_blake3::CHUNK_END | blaze_blake3::DERIVE_KEY_MATERIAL;
        let result = compress(
            &cv, &words, counters.map(|n| n as u32), counters.map(|n| (n >> 32) as u32),
            lengths, flags,
        );
        for lane in 0..N {
            let reference = blaze_blake3::compress(
                &cv.map(|word| word[lane]), &words.map(|word| word[lane]),
                counters[lane], lengths[lane], flags,
            );
            assert_eq!(result.map(|word| word[lane]).as_slice(), &reference[..8]);
        }
    }
    compare::<4>();
    compare::<8>();
}

#[cfg(all(
    not(mblaze),
    any(
        target_arch = "x86_64",
        all(target_arch = "aarch64", target_feature = "neon", target_endian = "little")
    )
))]
mod native {
    use core::simd::Simd;

    use blaze_blake3::{IV, SCHEDULE};

    #[cfg(target_arch = "aarch64")]
    use core::arch::aarch64::{
        uint32x4_t as Word, vaddq_u32 as add, veorq_u32 as xor, vreinterpretq_u16_u32,
        vreinterpretq_u32_u16, vrev32q_u16, vshrq_n_u32, vsliq_n_u32,
    };
    #[cfg(target_arch = "x86_64")]
    use core::arch::x86_64::{
        __m256i as Word, _mm256_add_epi32 as add, _mm256_broadcastsi128_si256, _mm256_or_si256,
        _mm256_shuffle_epi8, _mm256_slli_epi32, _mm256_srli_epi32, _mm256_xor_si256 as xor,
        _mm_setr_epi8,
    };

    #[cfg(target_arch = "aarch64")]
    const WIDTH: usize = 4;
    #[cfg(target_arch = "x86_64")]
    const WIDTH: usize = 8;

    // SLI retains the low 32-R bits of the shifted-down destination.
    #[cfg(target_arch = "aarch64")]
    macro_rules! rotate {
        ($x:expr, 16) => {
            vreinterpretq_u32_u16(vrev32q_u16(vreinterpretq_u16_u32($x)))
        };
        ($x:expr, $r:literal) => {{
            let x = $x;
            vsliq_n_u32::<{ 32 - $r }>(vshrq_n_u32::<$r>(x), x)
        }};
    }

    // VPSHUFB indexes within each 128-bit half. Byte zero is the low byte.
    #[cfg(target_arch = "x86_64")]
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
    #[cfg_attr(target_arch = "aarch64", target_feature(enable = "neon"))]
    #[cfg_attr(target_arch = "x86_64", target_feature(enable = "avx2"))]
    pub(super) fn block<const N: usize>(
        cv: &[[u32; N]; 8],
        message: &[[u32; N]; 16],
        low: [u32; N],
        high: [u32; N],
        len: [u32; N],
        flags: u32,
    ) -> [[u32; N]; 8] {
        assert_eq!(N, WIDTH);
        let load = |words: &[u32; N]| Word::from(Simd::<u32, WIDTH>::from_slice(words));
        let splat = |word| Word::from(Simd::<u32, WIDTH>::splat(word));
        let m: [Word; 16] = core::array::from_fn(|i| load(&message[i]));
        let mut s = [
            load(&cv[0]), load(&cv[1]), load(&cv[2]), load(&cv[3]),
            load(&cv[4]), load(&cv[5]), load(&cv[6]), load(&cv[7]),
            splat(IV[0]), splat(IV[1]), splat(IV[2]), splat(IV[3]),
            load(&low), load(&high), load(&len), splat(flags),
        ];
        macro_rules! g {
            ($a:literal, $b:literal, $c:literal, $d:literal, $x:expr, $y:expr) => {{
                s[$a] = add(add(s[$a], s[$b]), $x);
                s[$d] = rotate!(xor(s[$d], s[$a]), 16);
                s[$c] = add(s[$c], s[$d]);
                s[$b] = rotate!(xor(s[$b], s[$c]), 12);
                s[$a] = add(add(s[$a], s[$b]), $y);
                s[$d] = rotate!(xor(s[$d], s[$a]), 8);
                s[$c] = add(s[$c], s[$d]);
                s[$b] = rotate!(xor(s[$b], s[$c]), 7);
            }};
        }
        // Constant indices keep the permutation out of the register data path.
        macro_rules! round {
            ($order:expr) => {{
                const T: [usize; 16] = $order;
                g!(0, 4, 8, 12, m[T[0]], m[T[1]]);
                g!(1, 5, 9, 13, m[T[2]], m[T[3]]);
                g!(2, 6, 10, 14, m[T[4]], m[T[5]]);
                g!(3, 7, 11, 15, m[T[6]], m[T[7]]);
                g!(0, 5, 10, 15, m[T[8]], m[T[9]]);
                g!(1, 6, 11, 12, m[T[10]], m[T[11]]);
                g!(2, 7, 8, 13, m[T[12]], m[T[13]]);
                g!(3, 4, 9, 14, m[T[14]], m[T[15]]);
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
        for i in 0..8 {
            out[i].copy_from_slice(Simd::<u32, WIDTH>::from(xor(s[i], s[i + 8])).as_array());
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

//! BLAKE3, written here (the reference algorithm of the BLAKE3 paper and its reference
//! implementation, github.com/BLAKE3-team/BLAKE3, `reference_impl`): every mode blaze uses
//! (the plain hash, the keyed hash, key derivation by context string and by a context's key)
//! and the extended output, bit for bit the function official BLAKE3 1.x computes, since every
//! content ID, store key and record blaze has written is BLAKE3 of its content.
//!
//! No dependencies, so the bottom of the tree (`blaze-ids`, `blaze-id`) stands on nothing from
//! outside the workspace (docs/plan/design/bottom.md, "Also decided on 2026-11-15").
//!
//! How it is fast without assembly of its own:
//!
//! - Large inputs are split into power-of-two subtrees. Each level is reduced to two
//!   children so the final compression can carry ROOT. On AArch64 the batches use the
//!   scalar kernel, avoiding vector wrappers that survive bootstrap inlining.
//! - Independent short inputs share a batch in [`hash_many`], [`keyed_hash_many`] and
//!   [`derive_key_many`]. Each lane takes a new input when its last block finishes.
//! - A lone block (an input of at most a chunk, a partial last chunk, a lone parent, the root)
//!   is compressed where it lies by [`compress`], with no hasher and no copy.
//!
//! Which strategies run is one value, an [`Engine`] ([`engine`]): the lone-block form
//! ([`Single`]), the lanes ([`Degree`]) and the instructions ([`Isa`]), chosen by the caller and
//! passed to the `*_on` entries; the entries without one run [`Engine::detected`], this CPU's
//! defaults. Every engine computes the same bytes, held to the official test vectors, to the
//! `blake3` crate at every length to 4,097 bytes and every alignment, at every length to five
//! chunks and a byte under every engine one shot and streamed in drawn pieces, and lane by lane
//! to the scalar compression (`tests/`). The crate is `no_std` and allocates nothing.
//!
//! # Cost, and the floor (rule 67)
//!
//! `examples/cost.rs`, 2026-11-15, the owner's M5 Max (one P core at 4.25 GHz, measured by a
//! chain of dependent adds), best of seven runs, hot in cache, before the wide tree:
//!
//! | input | before | then | floor | then / floor |
//! |---|---|---|---|---|
//! | 64 B, one call | 63.2 ns | 46.6 ns | 46 ns | 1.01 |
//! | 1 KiB, one call | 1,010 ns | 784 ns | 738 ns | 1.06 |
//! | 16 MiB, one call | 756 MB/s | 2,958 MB/s | 3,760 MB/s | 1.27 |
//! | 64 B each, `hash_many` | 14.6 M/s | 41.6 M/s | 62.5 M/s | 1.50 |
//! | 1 KiB each, `hash_many` | 0.93 M/s | 3.10 M/s | 3.91 M/s | 1.26 |
//!
//! The floor of one input of a chunk or less is the latency of its chain of compressions: each
//! block's seven rounds are fourteen half-rounds of fourteen dependent one-cycle operations,
//! 196 cycles, 46 ns a block, and a chunk's blocks run one after another. Only independent
//! chunks or inputs (lanes) beat it. The floor of lanes is the compression alone at 8 lanes
//! with nothing around it, 16.0 ns a block a lane (blaze-int-1112-notes/nightly-probes/
//! blake3_lanes.rs), plus a parent block a chunk for a long input, those too at lanes' cost
//! now. Between one and sixteen chunks the old hasher ran every chunk but the batches of eight
//! alone (4 KiB at half the official crate's speed); the wide tree runs them all side by side.

#![no_std]
#![feature(portable_simd, register_tool, custom_inner_attributes)]
#![register_tool(blaze)]
// A core but for one site: [`cpu`]'s process-wide cache of the CPU's features (`FOUND`), which
// D170 moves to blaze-sys as a value the driver reads once and hands in; blaze-sys has no CPU
// call yet (wave-1124-sansio, W1 group a's report). The `*_on` entries take it handed in.
#![blaze::sans_io]
#![deny(blaze::sans_io_core, blaze::std_use, blaze::implicit_allocator, blaze::process_static)]
#![deny(unsafe_code)]
#![cfg_attr(
    not(any(target_arch = "x86_64", all(target_arch = "aarch64", target_os = "linux", not(miri)))),
    forbid(unsafe_code)
)]

// SCHEDULE consists of two disjoint cycles. Save one word per cycle so
// the loop backedge carries scalar values without a permutation table.
macro_rules! permute {
    ($m0:ident, $m1:ident, $m2:ident, $m3:ident, $m4:ident, $m5:ident, $m6:ident, $m7:ident,
     $m8:ident, $m9:ident, $m10:ident, $m11:ident, $m12:ident, $m13:ident, $m14:ident, $m15:ident) => {{
        let first = $m0;
        $m0 = $m2;
        $m2 = $m3;
        $m3 = $m10;
        $m10 = $m12;
        $m12 = $m9;
        $m9 = $m11;
        $m11 = $m5;
        $m5 = first;

        let second = $m1;
        $m1 = $m6;
        $m6 = $m4;
        $m4 = $m7;
        $m7 = $m13;
        $m13 = $m14;
        $m14 = $m15;
        $m15 = $m8;
        $m8 = second;
    }};
}

// Expand one round. Repetition is over independent states (two for
// Pair::Interleaved), so each G can issue beside its twin.
macro_rules! word_rounds {
    ($mix:ident, $(
        [$s0:ident, $s1:ident, $s2:ident, $s3:ident, $s4:ident, $s5:ident, $s6:ident, $s7:ident,
         $s8:ident, $s9:ident, $s10:ident, $s11:ident, $s12:ident, $s13:ident, $s14:ident, $s15:ident],
        [$m0:ident, $m1:ident, $m2:ident, $m3:ident, $m4:ident, $m5:ident, $m6:ident, $m7:ident,
         $m8:ident, $m9:ident, $m10:ident, $m11:ident, $m12:ident, $m13:ident, $m14:ident, $m15:ident]
    );+) => {{
        let mut remaining = 7u32;
        loop {
            $($mix!($s0, $s4, $s8, $s12, $m0, $m1);)+
            $($mix!($s1, $s5, $s9, $s13, $m2, $m3);)+
            $($mix!($s2, $s6, $s10, $s14, $m4, $m5);)+
            $($mix!($s3, $s7, $s11, $s15, $m6, $m7);)+
            $($mix!($s0, $s5, $s10, $s15, $m8, $m9);)+
            $($mix!($s1, $s6, $s11, $s12, $m10, $m11);)+
            $($mix!($s2, $s7, $s8, $s13, $m12, $m13);)+
            $($mix!($s3, $s4, $s9, $s14, $m14, $m15);)+

            remaining = remaining.wrapping_sub(1);
            if remaining == 0 {
                break;
            }
            $(permute!($m0, $m1, $m2, $m3, $m4, $m5, $m6, $m7,
                       $m8, $m9, $m10, $m11, $m12, $m13, $m14, $m15);)+
        }
    }};
}

macro_rules! scalar_g {
    ($a:ident, $b:ident, $c:ident, $d:ident, $x:ident, $y:ident) => {{
        $a = $a.wrapping_add($b).wrapping_add($x);
        $d = ($d ^ $a).rotate_right(16);
        $c = $c.wrapping_add($d);
        $b = ($b ^ $c).rotate_right(12);
        $a = $a.wrapping_add($b).wrapping_add($y);
        $d = ($d ^ $a).rotate_right(8);
        $c = $c.wrapping_add($d);
        $b = ($b ^ $c).rotate_right(7);
    }};
}

pub mod cpu;
pub mod engine;
pub mod lanes;
mod many;
mod pair;
#[cfg(not(target_arch = "aarch64"))]
mod rows;
mod tree;

pub use engine::{Degree, Engine, EngineOpts, Isa, Pair, Single};
pub use many::{CountMismatch, MANY_DEFAULT, Many, Mode, many_checked, many_checked_on};

use blaze_int::{Cast, Int};

// Best-effort erasure with black_box and compiler_fence. Copies and registers may remain.
fn scrub<T: Copy>(buf: &mut [T], zero: T) {
    buf.fill(zero);
    core::hint::black_box(&*buf);
    core::sync::atomic::compiler_fence(core::sync::atomic::Ordering::SeqCst);
}

struct KeyWords([u32; 8]);

impl Drop for KeyWords {
    fn drop(&mut self) {
        scrub(&mut self.0, 0);
    }
}

/// Bytes of a hash, and of a key.
pub const OUT_LEN: usize = 32;
/// Bytes of a block, the unit of one compression.
pub const BLOCK_LEN: usize = 64;
/// Bytes of a chunk, a leaf of the hash tree.
pub const CHUNK_LEN: usize = 1024;

/// The block flags (the BLAKE3 paper, table 3).
pub const CHUNK_START: u32 = 1 << 0;
pub const CHUNK_END: u32 = 1 << 1;
pub const PARENT: u32 = 1 << 2;
pub const ROOT: u32 = 1 << 3;
pub const KEYED_HASH: u32 = 1 << 4;
pub const DERIVE_KEY_CONTEXT: u32 = 1 << 5;
pub const DERIVE_KEY_MATERIAL: u32 = 1 << 6;

// The infallible APIs cannot return an error in place of digest bytes. Keep
// rejected output in a separate domain from every standard BLAKE3 mode and
// retain the key so a rejected MAC never becomes a public constant.
const REJECTED_OUTPUT: u32 = 1 << 31;

/// BLAKE3's IV: SHA-256's.
pub const IV: [u32; 8] = [
    0x6A09_E667,
    0xBB67_AE85,
    0x3C6E_F372,
    0xA54F_F53A,
    0x510E_527F,
    0x9B05_688C,
    0x1F83_D9AB,
    0x5BE0_CD19,
];

/// The message permutation applied between rounds: word `i` of the next round's message is
/// the corresponding word selected by `SCHEDULE` in this round.
pub const SCHEDULE: [usize; 16] = [2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8];

/// The most chaining values a hasher's stack holds: one per level of a tree of 2^54 chunks,
/// 2^64 bytes, and one more, the subtree's right child that lazy merging leaves on top.
const MAX_DEPTH: usize = 54;

/// The most lanes of any degree ([`Degree::Sixteen`]).
pub(crate) const MOST_LANES: usize = 16;

/// The hash of `input`, BLAKE3's plain mode.
pub fn hash(input: &[u8]) -> [u8; OUT_LEN] {
    by_default(&IV, 0, input)
}

/// [`one_shot`] by the engine the entries without one run: an input of at most a chunk by
/// [`Single::Scalar`], [`Engine::detected`]'s lone-block form, without reading the CPU's
/// features at all (on x86-64 a load or two a call, which a 64-byte hash of 50 ns would feel);
/// a longer one by [`Engine::detected`].
#[inline(always)]
fn by_default(key: &[u32; 8], flags: u32, input: &[u8]) -> [u8; OUT_LEN] {
    if input.len() <= CHUNK_LEN {
        return one_chunk(Engine::SCALAR, key, flags, input);
    }
    one_shot(Engine::detected(), key, flags, input)
}

/// The digest of `input` in `mode`, by `engine`: [`hash`], [`keyed_hash`] or
/// [`derive_key_with`], with the strategies handed in.
pub fn digest_on(engine: Engine, mut mode: Mode, input: &[u8]) -> [u8; OUT_LEN] {
    let (key, flags) = mode.key_and_flags();
    one_shot(engine, &key.0, flags, input)
}

/// [`hash`] of each of `inputs`, into the same place of `out`: inputs of at most a chunk side
/// by side, one per lane (see [`many`]); a longer one by [`hash`] where it comes.
/// Writes nothing on a count mismatch. Use [`many_checked`] for a typed error.
pub fn hash_many(inputs: &[&[u8]], out: &mut [[u8; OUT_LEN]]) {
    many(&IV, 0, inputs, out);
}

/// [`keyed_hash`] under `key` of each of `inputs`, into the same place of `out`, as
/// [`hash_many`] runs them.
pub fn keyed_hash_many(key: &[u8; OUT_LEN], inputs: &[&[u8]], out: &mut [[u8; OUT_LEN]]) {
    many(&KeyWords(words_of(key)).0, KEYED_HASH, inputs, out);
}

/// [`derive_key_with`] under the context key `key` of each of `inputs`, into the same place of
/// `out`, as [`hash_many`] runs them.
pub fn derive_key_many(key: &[u8; OUT_LEN], inputs: &[&[u8]], out: &mut [[u8; OUT_LEN]]) {
    many(&KeyWords(words_of(key)).0, DERIVE_KEY_MATERIAL, inputs, out);
}

/// The hash of `input` under `key`, BLAKE3's keyed mode.
pub fn keyed_hash(key: &[u8; OUT_LEN], input: &[u8]) -> [u8; OUT_LEN] {
    by_default(&KeyWords(words_of(key)).0, KEYED_HASH, input)
}

/// The key `material` derives under `context`, BLAKE3's key derivation mode.
pub fn derive_key(context: &str, material: &[u8]) -> [u8; OUT_LEN] {
    derive_key_with(&context_key(context), material)
}

/// `context`'s key: the hash of the context string in the context mode, the key every input
/// under that context is hashed with (official BLAKE3's `hazmat::hash_derive_key_context`).
pub fn context_key(context: &str) -> [u8; OUT_LEN] {
    by_default(&IV, DERIVE_KEY_CONTEXT, context.as_bytes())
}

/// The key `material` derives under the context whose [`context_key`] is `key`: what
/// [`derive_key`] computes after the context's key, with the key already made.
pub fn derive_key_with(key: &[u8; OUT_LEN], material: &[u8]) -> [u8; OUT_LEN] {
    by_default(&KeyWords(words_of(key)).0, DERIVE_KEY_MATERIAL, material)
}

/// An input of at most a chunk is its own root, compressed with no hasher (and no chaining
/// value stack to set up); a longer one is the parent of its tree's top two children, which
/// the wide tree gives straight from `input` (the official crate's `hash_all_at_once`).
fn one_shot(e: Engine, key: &[u32; 8], flags: u32, input: &[u8]) -> [u8; OUT_LEN] {
    if input.len() <= CHUNK_LEN {
        return one_chunk(e, key, flags, input);
    }
    let [left, right] = tree::subtree_to_parent(e, key, flags, input, 0);
    parent_output(&left, &right, key, flags, e).root_hash()
}

/// Borrow a complete prefix after the caller has reserved the final block or chunk.
fn take_prefix<const N: usize>(input: &[u8]) -> Option<(&[u8; N], &[u8])> {
    let rest = input.get(N..)?;
    if rest.is_empty() {
        return None;
    }
    match <&[u8; N]>::try_from(input.get(..N)?) {
        Ok(head) => Some((head, rest)),
        Err(_) => None,
    }
}

/// The root of an input of at most a chunk: its blocks compressed where they lie, the last one
/// read by [`lanes::padded_words`], with no buffer and no copy. For an input of at most a block
/// that is one compression, with a zero-padded tail and 32 bytes of output.
fn one_chunk(e: Engine, key: &[u32; 8], flags: u32, input: &[u8]) -> [u8; OUT_LEN] {
    let mut cv = *key;
    let mut start = CHUNK_START;
    let mut rest = input;
    while let Some((block, after)) = take_prefix::<BLOCK_LEN>(rest) {
        single_in_place(e, &mut cv, block, 0, flags | start);
        start = 0;
        rest = after;
    }
    // At most `BLOCK_LEN` (64) bytes are left: the length fits a `u32`.
    let len = rest.len().truncate_to::<u32>();
    let flags = flags | start | CHUNK_END | ROOT;
    let mut block = lanes::padded_words(rest);
    let digest = bytes_of(&first_8(&single(e, &cv, &block, 0, len, flags)));
    if flags & (KEYED_HASH | DERIVE_KEY_MATERIAL | DERIVE_KEY_CONTEXT) != 0 {
        scrub(&mut cv, 0);
        scrub(&mut block, 0);
    }
    digest
}

/// Eight words as their 32 little-endian bytes.
#[inline(always)]
pub fn bytes_of(words: &[u32; 8]) -> [u8; OUT_LEN] {
    let mut out = [0u8; OUT_LEN];
    for (chunk, word) in out.chunks_exact_mut(4).zip(words) {
        chunk.copy_from_slice(&word.to_le_bytes());
    }
    out
}

/// Decode a digest or key as eight little-endian words.
#[inline(always)]
pub fn words_of(bytes: &[u8; OUT_LEN]) -> [u32; 8] {
    let mut words = [0u32; 8];
    for (word, chunk) in words.iter_mut().zip(bytes.chunks_exact(4)) {
        if let &[a, b, c, d] = chunk {
            *word = u32::from_le_bytes([a, b, c, d]);
        }
    }
    words
}

/// The same initial chaining value in every lane.
#[inline(always)]
pub fn broadcast<const N: usize>(key: &[u32; 8]) -> [[u32; N]; 8] {
    [
        [key[0]; N], [key[1]; N], [key[2]; N], [key[3]; N],
        [key[4]; N], [key[5]; N], [key[6]; N], [key[7]; N],
    ]
}

pub(crate) fn first_8(w: &[u32; 16]) -> [u32; 8] {
    let [w0, w1, w2, w3, w4, w5, w6, w7, ..] = *w;
    [w0, w1, w2, w3, w4, w5, w6, w7]
}

/// BLAKE3's compression function, all sixteen words of its output: the first eight are the
/// next chaining value, all sixteen a root's 64 bytes of output. The scalar form,
/// [`Single::Scalar`].
pub fn compress(
    cv: &[u32; 8],
    block: &[u32; 16],
    counter: u64,
    block_len: u32,
    flags: u32,
) -> [u32; 16] {
    let [c0, c1, c2, c3, c4, c5, c6, c7] = *cv;
    let [i0, i1, i2, i3, ..] = IV;
    let mut s0 = c0;
    let mut s1 = c1;
    let mut s2 = c2;
    let mut s3 = c3;
    let mut s4 = c4;
    let mut s5 = c5;
    let mut s6 = c6;
    let mut s7 = c7;
    let mut s8 = i0;
    let mut s9 = i1;
    let mut s10 = i2;
    let mut s11 = i3;
    let mut s12 = counter.truncate_to::<u32>();
    let mut s13 = counter.wrapping_shr(32).truncate_to::<u32>();
    let mut s14 = block_len;
    let mut s15 = flags;
    let [
        mut m0, mut m1, mut m2, mut m3, mut m4, mut m5, mut m6, mut m7,
        mut m8, mut m9, mut m10, mut m11, mut m12, mut m13, mut m14, mut m15,
    ] = *block;
    word_rounds!(scalar_g,
        [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15],
        [m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, m12, m13, m14, m15]
    );
    [
        s0 ^ s8, s1 ^ s9, s2 ^ s10, s3 ^ s11, s4 ^ s12, s5 ^ s13, s6 ^ s14, s7 ^ s15,
        s8 ^ c0, s9 ^ c1, s10 ^ c2, s11 ^ c3, s12 ^ c4, s13 ^ c5, s14 ^ c6, s15 ^ c7,
    ]
}

/// Write the next chaining value back to the chunk, discarding the XOF half.
#[inline(always)]
pub(crate) fn compress_in_place(cv: &mut [u32; 8], block: &[u8; BLOCK_LEN], counter: u64, block_len: u32, flags: u32) {
    *cv = first_8(&compress(cv, &lanes::block_words(block), counter, block_len, flags));
}

/// [`compress`] by `engine`'s [`Single`] form on its [`Isa`]: every form gives the same sixteen
/// words for every input (`tests/engines.rs`, `single_forms_are_the_scalar_one`).
pub fn compress_by(
    engine: Engine,
    cv: &[u32; 8],
    block: &[u32; 16],
    counter: u64,
    block_len: u32,
    flags: u32,
) -> [u32; 16] {
    single(engine, cv, block, counter, block_len, flags)
}

/// The one place a lone block's compression is chosen: the engine's [`Single`].
#[inline(always)]
pub(crate) fn single(e: Engine, cv: &[u32; 8], block: &[u32; 16], counter: u64, block_len: u32, flags: u32) -> [u32; 16] {
    match e.single {
        Single::Scalar => compress(cv, block, counter, block_len, flags),
        Single::Rows => {
            #[cfg(target_arch = "x86_64")]
            {
                x86::rows(e.isa, cv, block, counter, block_len, flags)
            }
            #[cfg(target_arch = "aarch64")]
            {
                compress(cv, block, counter, block_len, flags)
            }
            #[cfg(not(any(target_arch = "x86_64", target_arch = "aarch64")))]
            {
                rows::compress(cv, block, counter, block_len, flags)
            }
        }
    }
}

/// [`single`]'s next chaining value written over `cv`, for a block of a chunk before its last:
/// the scalar form by [`compress_in_place`], the row form through its sixteen words.
#[inline(always)]
pub(crate) fn single_in_place(e: Engine, cv: &mut [u32; 8], block: &[u8; BLOCK_LEN], counter: u64, flags: u32) {
    let full = const { Cast::<usize, u32>::truncate(BLOCK_LEN) };
    match e.single {
        Single::Scalar => compress_in_place(cv, block, counter, full, flags),
        Single::Rows => *cv = first_8(&single(e, cv, &lanes::block_words(block), counter, full, flags)),
    }
}

/// A node not yet compressed: the last block of a chunk, or a parent's two children. Its
/// chaining value is what its parent takes; as the root, it gives the output.
#[derive(Clone)]
pub(crate) struct Output {
    engine: Engine,
    input_cv: [u32; 8],
    block: [u32; 16],
    counter: u64,
    block_len: u32,
    flags: u32,
}

impl Output {
    pub(crate) fn chaining_value(&self) -> [u32; 8] {
        first_8(&single(self.engine, &self.input_cv, &self.block, self.counter, self.block_len, self.flags))
    }

    fn root_words(&self, at: u64) -> [u32; 16] {
        single(self.engine, &self.input_cv, &self.block, at, self.block_len, self.flags | ROOT)
    }

    fn root_hash(&self) -> [u8; OUT_LEN] {
        bytes_of(&first_8(&self.root_words(0)))
    }

    /// Output block `at` of the root: bytes `64 * at..64 * (at + 1)` of the extended output.
    fn root_block(&self, at: u64) -> [u8; BLOCK_LEN] {
        let words = self.root_words(at);
        let mut out = [0u8; BLOCK_LEN];
        for (chunk, word) in out.chunks_exact_mut(4).zip(&words) {
            chunk.copy_from_slice(&word.to_le_bytes());
        }
        out
    }
}

/// A parent node of `left` and `right`.
fn parent_output(left: &[u32; 8], right: &[u32; 8], key: &[u32; 8], flags: u32, engine: Engine) -> Output {
    Output {
        engine,
        input_cv: *key,
        block: tree::parent_block(&[*left, *right]),
        counter: 0,
        block_len: const { Cast::<usize, u32>::truncate(BLOCK_LEN) },
        flags: PARENT | flags,
    }
}

#[repr(u8)]
#[derive(Clone, Copy, PartialEq, Eq)]
enum Feed {
    Open,
    Rejected,
}

/// The chunk being fed: its chaining value after its compressed blocks, and the block after
/// them, held back until more input shows it is not the chunk's last. The bytes of `block`
/// past `block_len` are zero (every write below keeps it so), which is the last block's
/// padding.
#[derive(Clone)]
pub(crate) struct ChunkState {
    cv: [u32; 8],
    counter: u64,
    block: [u8; BLOCK_LEN],
    block_len: u8,
    blocks_compressed: u8,
    feed: Feed,
    flags: u32,
}

impl ChunkState {
    #[inline(always)]
    pub(crate) fn new(key: &[u32; 8], counter: u64, flags: u32) -> ChunkState {
        ChunkState {
            cv: *key,
            counter,
            block: [0; BLOCK_LEN],
            block_len: 0,
            blocks_compressed: 0,
            feed: if counter > u64::MAX / CHUNK_LEN.widen_to::<u64>() { Feed::Rejected } else { Feed::Open },
            flags,
        }
    }

    fn len(&self) -> usize {
        BLOCK_LEN * usize::from(self.blocks_compressed) + usize::from(self.block_len)
    }

    // Open streams have a bounded starting counter. Each update checks the entire
    // feed before even the short append path can advance this position.
    fn byte_position(&self) -> u64 {
        self.counter * CHUNK_LEN.widen_to::<u64>() + self.len().widen_to::<u64>()
    }

    fn accept_feed(&mut self, bytes: usize) -> bool {
        if self.feed == Feed::Rejected || bytes.widen_to::<u64>() > u64::MAX - self.byte_position() {
            self.feed = Feed::Rejected;
            return false;
        }
        true
    }

    fn start_flag(&self) -> u32 {
        if self.blocks_compressed == 0 { CHUNK_START } else { 0 }
    }

    /// Appends `input` to the held block when it fits there, compressing nothing: the common
    /// case of a hasher fed a few bytes at a time, one bounds check and one copy. False, and
    /// nothing changed, when it does not fit. Sound because the held block is compressed only
    /// once input follows it, and a block of at most 64 bytes needs nothing after it yet; a
    /// held block of 0 bytes is the chunk's first (`block_len` is 0 only before a chunk's
    /// first byte), so the bytes go where the first block's do.
    #[inline(always)]
    fn append(&mut self, input: &[u8]) -> bool {
        let held = usize::from(self.block_len);
        let Some(room) = self.block.get_mut(held..held + input.len()) else {
            return false;
        };
        room.copy_from_slice(input);
        // `held + input.len()` is at most `BLOCK_LEN` (64), the room's end: it fits a `u8`.
        self.block_len = (held + input.len()).truncate_to::<u8>();
        true
    }

    /// Compresses `block` as one of the chunk's blocks before its last.
    fn compress_block(&mut self, e: Engine, block: &[u8; BLOCK_LEN]) {
        let flags = self.flags | self.start_flag();
        single_in_place(e, &mut self.cv, block, self.counter, flags);
        self.blocks_compressed += 1;
    }

    /// Feeds `input`; the caller gives a chunk at most [`CHUNK_LEN`] bytes in all. The held
    /// block is topped up first; after it, every block with input after it is compressed where
    /// it lies, and only the last (at most a block) is copied, held back as maybe the chunk's
    /// last.
    pub(crate) fn update(&mut self, e: Engine, mut input: &[u8]) {
        if self.append(input) {
            return;
        }
        if self.block_len > 0 {
            let held = usize::from(self.block_len);
            let take = BLOCK_LEN - held;
            let (Some(head), Some(rest)) = (input.get(..take), input.get(take..)) else {
                self.feed = Feed::Rejected;
                return;
            };
            for (dst, src) in self.block.iter_mut().skip(held).zip(head) {
                *dst = *src;
            }
            input = rest;
            // `append` refused, so more than `take` bytes came: the held block is not the last.
            let block = self.block;
            self.compress_block(e, &block);
            self.block_len = 0;
        }
        while let Some((block, after)) = take_prefix::<BLOCK_LEN>(input) {
            self.compress_block(e, block);
            input = after;
        }
        self.block = [0; BLOCK_LEN];
        for (dst, src) in self.block.iter_mut().zip(input) {
            *dst = *src;
        }
        // At most `BLOCK_LEN` (64) bytes are left: the length fits a `u8`.
        self.block_len = input.len().truncate_to::<u8>();
    }

    /// Both streaming modes keep one CV per set bit in the local counter,
    /// plus an unmerged right child. The byte limit bounds that stack to 55.
    fn push_cv(
        &mut self,
        cvs: &mut [[u32; 8]],
        len: &mut u8,
        cv: [u32; 8],
        counter: u64,
        key: &[u32; 8],
        engine: Engine,
    ) {
        let keep = counter.count_ones();
        while u32::from(*len) > keep {
            let Some([.., left, right]) = cvs.get_mut(..usize::from(*len)) else {
                self.feed = Feed::Rejected;
                return;
            };
            *left = parent_output(left, right, key, self.flags, engine).chaining_value();
            *len -= 1;
        }
        let Some(slot) = cvs.get_mut(usize::from(*len)) else {
            self.feed = Feed::Rejected;
            return;
        };
        *slot = cv;
        *len += 1;
    }

    /// Lazily pushed children above the counter's set bits must merge
    /// together before the final partial chunk joins the tree.
    fn root(&self, cvs: &[[u32; 8]], len: u8, counter: u64, key: &[u32; 8], engine: Engine) -> Output {
        let mut stack = cvs.iter().take(usize::from(len)).rev();
        let Some(&right) = stack.next() else {
            return self.output(engine);
        };
        let mut output = if self.len() > 0 {
            let mut merged = right;
            let surplus = u32::from(len).saturating_sub(counter.count_ones());
            for left in stack.by_ref().take(blaze_int::idx(surplus)) {
                merged = parent_output(left, &merged, key, self.flags, engine).chaining_value();
            }
            let chunk = self.output(engine).chaining_value();
            parent_output(&merged, &chunk, key, self.flags, engine)
        } else {
            // Only a complete subtree leaves an empty chunk and a nonempty stack.
            let Some(left) = stack.next() else {
                return self.output(engine);
            };
            parent_output(left, &right, key, self.flags, engine)
        };
        for left in stack {
            output = parent_output(left, &output.chaining_value(), key, self.flags, engine);
        }
        output
    }

    pub(crate) fn output(&self, e: Engine) -> Output {
        Output {
            engine: e,
            input_cv: self.cv,
            block: lanes::block_words(&self.block),
            counter: self.counter,
            block_len: u32::from(self.block_len),
            flags: self.flags | self.start_flag() | CHUNK_END | match self.feed {
                Feed::Open => 0,
                Feed::Rejected => REJECTED_OUTPUT,
            },
        }
    }
}

/// A stream of at most one chunk never pushes a chaining value. Keep the
/// 1,760-byte payload inactive until the first push, including for clones.
#[derive(Clone)]
enum CvStack {
    Empty,
    Active { len: u8, cvs: [[u32; 8]; MAX_DEPTH + 1] },
}

/// A message fed in pieces: [`Hasher::new`] (the plain hash), [`Hasher::new_keyed`],
/// [`Hasher::new_derive_key`] and [`Hasher::new_from_context_key`] (or [`Hasher::on`], any mode
/// by a handed engine), then [`Hasher::update`]s and [`Hasher::finalize`] (or
/// [`Hasher::finalize_xof`] for more than 32 bytes). Finalizing leaves the hasher as it was, so
/// it can be fed more and finalized again.
#[derive(Clone)]
pub struct Hasher {
    engine: Engine,
    key: [u32; 8],
    /// Carries the mode flags unchanged across every chunk boundary.
    chunk: ChunkState,
    /// The chaining values of the complete subtrees left of `chunk`, largest first, merged
    /// lazily: the top one waits for what comes after it, since it may be a child of the root.
    stack: CvStack,
}

// Stage 0 gives each Engine enum a four-byte tag.
const _: () = assert!(core::mem::size_of::<Hasher>() <= 1928);

impl Hasher {
    #[inline(always)]
    fn with_key(engine: Engine, key: [u32; 8], flags: u32) -> Hasher {
        Hasher {
            engine,
            key,
            chunk: ChunkState::new(&key, 0, flags),
            stack: CvStack::Empty,
        }
    }

    /// A hasher of BLAKE3's plain mode.
    #[inline(always)]
    pub fn new() -> Hasher {
        Hasher::with_key(Engine::detected(), IV, 0)
    }

    /// A hasher of `mode` that runs by `engine`.
    #[inline(always)]
    pub fn on(engine: Engine, mut mode: Mode) -> Hasher {
        let (key, flags) = mode.key_and_flags();
        Hasher::with_key(engine, key.0, flags)
    }

    /// A hasher of the keyed mode under `key`.
    #[inline(always)]
    pub fn new_keyed(key: &[u8; OUT_LEN]) -> Hasher {
        Hasher::with_key(Engine::detected(), words_of(key), KEYED_HASH)
    }

    /// A hasher deriving a key from what it is fed under `context`.
    #[inline(always)]
    pub fn new_derive_key(context: &str) -> Hasher {
        Hasher::new_from_context_key(&context_key(context))
    }

    /// [`Hasher::new_derive_key`] for the context whose [`context_key`] is `key`.
    #[inline(always)]
    pub fn new_from_context_key(key: &[u8; OUT_LEN]) -> Hasher {
        Hasher::with_key(Engine::detected(), words_of(key), DERIVE_KEY_MATERIAL)
    }

    /// Bytes fed so far.
    pub fn count(&self) -> u64 {
        self.chunk.byte_position()
    }

    /// Whether the absolute byte offset exceeded u64::MAX. Once rejected, no more
    /// input is accepted. Discard this stream and its outputs in that case.
    /// Rejected output uses bit 31 of the compression flags outside standard BLAKE3.
    pub fn is_err(&self) -> bool {
        self.chunk.feed == Feed::Rejected
    }

    /// Feeds the entire input or rejects the stream on overflow (see [`Self::is_err`]).
    pub fn update(&mut self, mut input: &[u8]) -> &mut Hasher {
        if !self.chunk.accept_feed(input.len()) {
            return self;
        }
        // A few bytes that fit the held block: one bounds check and a copy.
        if self.chunk.append(input) {
            return self;
        }
        let e = self.engine;
        // The current chunk first. It is closed only when input follows it, since the last
        // chunk is finalized differently (as the root when it is the only one).
        if self.chunk.len() > 0 {
            let take = (CHUNK_LEN - self.chunk.len()).min(input.len());
            let (Some(head), Some(rest)) = (input.get(..take), input.get(take..)) else {
                self.chunk.feed = Feed::Rejected;
                return self;
            };
            self.chunk.update(e, head);
            input = rest;
            if input.is_empty() {
                return self;
            }
            let counter = self.chunk.counter;
            let cv = self.chunk.output(e).chaining_value();
            self.push_cv(cv, counter);
            if self.is_err() {
                return self;
            }
            self.chunk = ChunkState::new(&self.key, counter + 1, self.chunk.flags);
        }
        // The chunk is empty here. While more than a chunk is left (so none of it is the last
        // chunk), the largest power-of-two subtree that fits and that the chunks so far leave
        // room for (a whole number of it so far), hashed wide straight from `input`: so a
        // caller who feeds powers of two gets each as one subtree.
        while input.len() > CHUNK_LEN {
            let counter = self.chunk.counter;
            let so_far = counter * CHUNK_LEN.widen_to::<u64>();
            let mut subtree = tree::largest_power_of_two_at_most(input.len());
            while (subtree - 1).widen_to::<u64>() & so_far != 0 {
                subtree /= 2;
            }
            let chunks = (subtree / CHUNK_LEN).widen_to::<u64>();
            if subtree <= CHUNK_LEN {
                let Some((chunk, rest)) = take_prefix::<CHUNK_LEN>(input) else {
                    self.chunk.feed = Feed::Rejected;
                    return self;
                };
                input = rest;
                self.push_cv(tree::chunk_cv(e, &self.key, self.chunk.flags, chunk, counter), counter);
            } else {
                let (Some(head), Some(rest)) = (input.get(..subtree), input.get(subtree..)) else {
                    self.chunk.feed = Feed::Rejected;
                    return self;
                };
                let [left, right] = tree::subtree_to_parent(e, &self.key, self.chunk.flags, head, counter);
                input = rest;
                // Pushed one at a time, so the right one is never merged before what follows
                // it is known: it may be a child of the root.
                self.push_cv(left, counter);
                self.push_cv(right, counter + chunks / 2);
            }
            if self.is_err() {
                return self;
            }
            self.chunk = ChunkState::new(&self.key, counter + chunks, self.chunk.flags);
        }
        self.chunk.update(e, input);
        self
    }

    /// Pushes the chaining value of the subtree whose first chunk is `counter`, after merging
    /// what the chunks before it complete: each subtree that stays is a one bit of `counter`
    /// (the official crate's "count the 1-bits" form of the paper's merge rule, which holds for
    /// subtrees of any power-of-two size). The new value is not merged: it may be the root's
    /// child, which only what follows it can say.
    fn push_cv(&mut self, cv: [u32; 8], counter: u64) {
        let CvStack::Active { len, cvs } = &mut self.stack else {
            let mut cvs = [[0; 8]; MAX_DEPTH + 1];
            cvs[0] = cv;
            self.stack = CvStack::Active { len: 1, cvs };
            return;
        };
        self.chunk.push_cv(cvs, len, cv, counter, &self.key, self.engine);
    }

    fn root(&self) -> Output {
        if self.is_err() {
            return self.chunk.output(self.engine);
        }
        let CvStack::Active { len, cvs } = &self.stack else {
            return self.chunk.output(self.engine);
        };
        self.chunk.root(cvs, *len, self.chunk.counter, &self.key, self.engine)
    }

    /// The hash of what was fed so far.
    pub fn finalize(&self) -> [u8; OUT_LEN] {
        self.root().root_hash()
    }

    /// The extended output of what was fed so far, read from its start.
    pub fn finalize_xof(&self) -> OutputReader {
        OutputReader { root: self.root(), position: 0 }
    }
}

impl Default for Hasher {
    #[inline(always)]
    fn default() -> Hasher {
        Hasher::new()
    }
}

/// A streaming hasher for one aligned subtree of a BLAKE3 Merkle tree, starting at chunk counter
/// `start_chunk`. Feeds arbitrary slices through the same wide SIMD subtree compressor as
/// [`Hasher`] and finishes either as a non-root 8-word chaining value
/// ([`SubtreeHasher::finalize_non_root`]) for parallel parent folding via [`finalize_subtrees`],
/// or as a root digest when `start_chunk == 0` and this subtree covers the entire message
/// ([`SubtreeHasher::finalize_root`]). A start offset outside the u64 byte range
/// creates a rejected stream (see [`SubtreeHasher::is_err`]).
#[derive(Clone)]
pub struct SubtreeHasher {
    start_chunk: u64,
    chunk: ChunkState,
    stack: [[u32; 8]; MAX_DEPTH + 1],
    key: [u32; 8],
    flags: u32,
    engine: Engine,
    stack_len: u8,
}

impl SubtreeHasher {
    /// A subtree hasher initialized with explicit `key` words, `flags`, and starting chunk counter
    /// `start_chunk`, running on this CPU's detected [`Engine`].
    pub fn new(key: &[u32; 8], flags: u32, start_chunk: u64) -> SubtreeHasher {
        SubtreeHasher::with_engine(Engine::detected(), *key, flags, start_chunk)
    }

    /// A subtree hasher in BLAKE3's plain mode (`IV`, flags `0`) starting at `start_chunk`.
    pub fn new_subtree(start_chunk: u64) -> SubtreeHasher {
        SubtreeHasher::with_engine(Engine::detected(), IV, 0, start_chunk)
    }

    /// A subtree hasher in BLAKE3's keyed mode under `key` starting at `start_chunk`.
    pub fn new_keyed(key: &[u8; OUT_LEN], start_chunk: u64) -> SubtreeHasher {
        SubtreeHasher::with_engine(Engine::detected(), words_of(key), KEYED_HASH, start_chunk)
    }

    /// A subtree hasher in BLAKE3's key-derivation material mode under context key `key` starting
    /// at `start_chunk`.
    pub fn new_from_context_key(key: &[u8; OUT_LEN], start_chunk: u64) -> SubtreeHasher {
        SubtreeHasher::with_engine(Engine::detected(), words_of(key), DERIVE_KEY_MATERIAL, start_chunk)
    }

    /// A subtree hasher of `mode` starting at `start_chunk` on a handed `engine`.
    pub fn on(engine: Engine, mut mode: Mode, start_chunk: u64) -> SubtreeHasher {
        let (key, flags) = mode.key_and_flags();
        SubtreeHasher::with_engine(engine, key.0, flags, start_chunk)
    }

    fn with_engine(engine: Engine, key: [u32; 8], flags: u32, start_chunk: u64) -> SubtreeHasher {
        SubtreeHasher {
            start_chunk,
            chunk: ChunkState::new(&key, start_chunk, flags),
            stack: [[0; 8]; MAX_DEPTH + 1],
            key,
            flags,
            engine,
            stack_len: 0,
        }
    }

    /// Whether the absolute byte offset exceeded u64::MAX. Once rejected, no more
    /// input is accepted. Discard this stream and its outputs in that case.
    /// Rejected output uses bit 31 of the compression flags outside standard BLAKE3.
    pub fn is_err(&self) -> bool {
        self.chunk.feed == Feed::Rejected
    }

    /// Feeds the entire input or rejects the stream on overflow (see [`Self::is_err`]).
    pub fn update(&mut self, mut input: &[u8]) -> &mut SubtreeHasher {
        if !self.chunk.accept_feed(input.len()) {
            return self;
        }
        if self.chunk.append(input) {
            return self;
        }
        let e = self.engine;
        if self.chunk.len() > 0 {
            let take = (CHUNK_LEN - self.chunk.len()).min(input.len());
            let (Some(head), Some(tail)) = (input.get(..take), input.get(take..)) else {
                self.chunk.feed = Feed::Rejected;
                return self;
            };
            self.chunk.update(e, head);
            input = tail;
            if input.is_empty() {
                return self;
            }
            let global_counter = self.chunk.counter;
            let local_counter = global_counter - self.start_chunk;
            let cv = self.chunk.output(e).chaining_value();
            self.push_cv(cv, local_counter);
            if self.is_err() {
                return self;
            }
            self.chunk = ChunkState::new(&self.key, global_counter + 1, self.chunk.flags);
        }
        while input.len() > CHUNK_LEN {
            let global_counter = self.chunk.counter;
            let local_counter = global_counter - self.start_chunk;
            let so_far = local_counter * CHUNK_LEN.widen_to::<u64>();
            let mut subtree = tree::largest_power_of_two_at_most(input.len());
            while subtree > CHUNK_LEN && (subtree - 1).widen_to::<u64>() & so_far != 0 {
                subtree /= 2;
            }
            let chunks = (subtree / CHUNK_LEN).widen_to::<u64>();
            if subtree <= CHUNK_LEN {
                let Some((chunk, rest)) = take_prefix::<CHUNK_LEN>(input) else {
                    self.chunk.feed = Feed::Rejected;
                    return self;
                };
                self.push_cv(tree::chunk_cv(e, &self.key, self.flags, chunk, global_counter), local_counter);
                if self.is_err() {
                    return self;
                }
                self.chunk = ChunkState::new(&self.key, global_counter + 1, self.chunk.flags);
                input = rest;
            } else {
                let (Some(head), Some(rest)) = (input.get(..subtree), input.get(subtree..)) else {
                    self.chunk.feed = Feed::Rejected;
                    return self;
                };
                let [left, right] = tree::subtree_to_parent(e, &self.key, self.flags, head, global_counter);
                self.push_cv(left, local_counter);
                self.push_cv(right, local_counter + chunks / 2);
                if self.is_err() {
                    return self;
                }
                self.chunk = ChunkState::new(&self.key, global_counter + chunks, self.chunk.flags);
                input = rest;
            }
        }
        self.chunk.update(e, input);
        self
    }

    fn push_cv(&mut self, cv: [u32; 8], local_counter: u64) {
        self.chunk.push_cv(&mut self.stack, &mut self.stack_len, cv, local_counter, &self.key, self.engine);
    }

    fn root(&self) -> Output {
        if self.is_err() {
            return self.chunk.output(self.engine);
        }
        let local = self.chunk.counter - self.start_chunk;
        self.chunk.root(&self.stack, self.stack_len, local, &self.key, self.engine)
    }

    /// Compresses this subtree's top node WITHOUT the `ROOT` flag, yielding its 8-word chaining
    /// value for parent-level folding via [`finalize_subtrees`].
    pub fn finalize_non_root(&self) -> [u32; 8] {
        self.root().chaining_value()
    }

    /// Compresses this subtree's top node WITH the `ROOT` flag (valid when `start_chunk == 0` and
    /// this subtree covers the entire message).
    pub fn finalize_root(&self) -> [u8; OUT_LEN] {
        self.root().root_hash()
    }
}

/// Folds the chaining values of aligned power-of-two subtrees (`stripe_chunks` chunks each, plus
/// an optional shorter final tail subtree) into the final 32-byte BLAKE3 digest in plain mode.
///
/// Requires `stripe_chunks.is_power_of_two()` and either zero subtrees (empty input) or at least
/// two subtrees (`full_cvs.len() + usize::from(tail_cv.is_some()) >= 2`); for a message that fits
/// inside a single stripe, use [`Hasher`] or [`SubtreeHasher::finalize_root`].
/// Invalid arguments yield a nonstandard rejection value with flag bit 31 set
/// during compression. Never use it as a digest. For caller-supplied dimensions
/// use [`finalize_subtrees_checked`] to distinguish rejection.
pub fn finalize_subtrees(stripe_chunks: u64, full_cvs: &[[u32; 8]], tail_cv: Option<[u32; 8]>) -> [u8; OUT_LEN] {
    finalize_subtrees_with(Engine::detected(), &IV, 0, stripe_chunks, full_cvs, tail_cv)
}

/// [`finalize_subtrees`] in keyed mode under `key`.
pub fn finalize_subtrees_keyed(
    key: &[u8; OUT_LEN],
    stripe_chunks: u64,
    full_cvs: &[[u32; 8]],
    tail_cv: Option<[u32; 8]>,
) -> [u8; OUT_LEN] {
    finalize_subtrees_with(Engine::detected(), &KeyWords(words_of(key)).0, KEYED_HASH, stripe_chunks, full_cvs, tail_cv)
}

/// [`finalize_subtrees`] in key-derivation material mode under context key `key`.
pub fn finalize_subtrees_from_context_key(
    key: &[u8; OUT_LEN],
    stripe_chunks: u64,
    full_cvs: &[[u32; 8]],
    tail_cv: Option<[u32; 8]>,
) -> [u8; OUT_LEN] {
    finalize_subtrees_with(Engine::detected(), &KeyWords(words_of(key)).0, DERIVE_KEY_MATERIAL, stripe_chunks, full_cvs, tail_cv)
}

/// [`finalize_subtrees`] for `mode` on a handed `engine`.
pub fn finalize_subtrees_on(
    engine: Engine,
    mut mode: Mode,
    stripe_chunks: u64,
    full_cvs: &[[u32; 8]],
    tail_cv: Option<[u32; 8]>,
) -> [u8; OUT_LEN] {
    let (key, flags) = mode.key_and_flags();
    finalize_subtrees_with(engine, &key.0, flags, stripe_chunks, full_cvs, tail_cv)
}

/// [`finalize_subtrees`] with explicit `engine`, `key` words, and `flags`.
pub fn finalize_subtrees_with(
    engine: Engine,
    key: &[u32; 8],
    flags: u32,
    stripe_chunks: u64,
    full_cvs: &[[u32; 8]],
    tail_cv: Option<[u32; 8]>,
) -> [u8; OUT_LEN] {
    match finalize_subtrees_checked(engine, key, flags, stripe_chunks, full_cvs, tail_cv) {
        Some(digest) => digest,
        None => one_chunk(engine, key, flags | REJECTED_OUTPUT, &[]),
    }
}

/// [`finalize_subtrees_with`] returning `None` for invalid stripe widths,
/// unrepresentable byte totals, or a lone chaining value without its root block.
pub fn finalize_subtrees_checked(
    engine: Engine,
    key: &[u32; 8],
    flags: u32,
    stripe_chunks: u64,
    full_cvs: &[[u32; 8]],
    tail_cv: Option<[u32; 8]>,
) -> Option<[u8; OUT_LEN]> {
    let max_chunks = u64::MAX / CHUNK_LEN.widen_to::<u64>();
    if !stripe_chunks.is_power_of_two() || full_cvs.len().widen_to::<u64>() > max_chunks / stripe_chunks {
        return None;
    }
    if (full_cvs.is_empty() && tail_cv.is_some()) || (full_cvs.len() == 1 && tail_cv.is_none()) {
        return None;
    }
    let mut hasher = Hasher::with_key(engine, *key, flags);
    // push_cv uses only the population count. Multiplying a stripe index
    // by its power-of-two width adds only trailing zeros.
    for (idx, &cv) in full_cvs.iter().enumerate() {
        hasher.push_cv(cv, idx.widen_to::<u64>());
    }
    if let Some(tail) = tail_cv {
        hasher.push_cv(tail, full_cvs.len().widen_to::<u64>());
    }
    if hasher.is_err() {
        return None;
    }
    Some(hasher.root().root_hash())
}

/// The extended output of a [`Hasher`]: any number of bytes, read from any position.
#[derive(Clone)]
pub struct OutputReader {
    root: Output,
    position: u64,
}

fn clear_state(key: &mut [u32; 8], chunk: &mut ChunkState, stack: &mut [[u32; 8]]) {
    scrub(key, 0);
    scrub(&mut chunk.cv, 0);
    scrub(&mut chunk.block, 0);
    scrub(stack, [0; 8]);
}

impl Drop for Hasher {
    fn drop(&mut self) {
        if self.chunk.flags & (KEYED_HASH | DERIVE_KEY_MATERIAL | DERIVE_KEY_CONTEXT) != 0 {
            let stack: &mut [[u32; 8]] = match &mut self.stack {
                CvStack::Empty => &mut [],
                CvStack::Active { cvs, .. } => cvs,
            };
            clear_state(&mut self.key, &mut self.chunk, stack);
        }
    }
}

impl Drop for SubtreeHasher {
    fn drop(&mut self) {
        // The raw constructor accepts caller-supplied key words even with flags zero.
        clear_state(&mut self.key, &mut self.chunk, &mut self.stack);
    }
}

impl Drop for Output {
    fn drop(&mut self) {
        if self.flags & (KEYED_HASH | DERIVE_KEY_MATERIAL | DERIVE_KEY_CONTEXT) != 0 {
            scrub(&mut self.input_cv, 0);
            scrub(&mut self.block, 0);
        }
    }
}

impl OutputReader {
    /// Fills `out` with the output from the position on, and moves the position past them.
    /// Leaves both the buffer and position unchanged if the new position would exceed u64::MAX.
    pub fn fill(&mut self, mut out: &mut [u8]) {
        if out.len().widen_to::<u64>() > u64::MAX - self.position {
            return;
        }
        while !out.is_empty() {
            let mut block = self.root.root_block(self.position / BLOCK_LEN.widen_to::<u64>());
            // A remainder of `BLOCK_LEN` (64): it fits a `usize`.
            let offset = (self.position % BLOCK_LEN.widen_to::<u64>()).truncate_to::<usize>();
            let take = (BLOCK_LEN - offset).min(out.len());
            for (dst, src) in out.iter_mut().zip(block.iter().skip(offset)) {
                *dst = *src;
            }
            if self.root.flags & (KEYED_HASH | DERIVE_KEY_MATERIAL | DERIVE_KEY_CONTEXT) != 0 {
                scrub(&mut block, 0);
            }
            let Some(rest) = core::mem::take(&mut out).get_mut(take..) else {
                return;
            };
            out = rest;
            self.position += take.widen_to::<u64>();
        }
    }

    /// The position of the next byte [`OutputReader::fill`] reads.
    pub fn position(&self) -> u64 {
        self.position
    }

    /// Moves the position to `position`.
    pub fn set_position(&mut self, position: u64) {
        self.position = position;
    }
}

/// The roots of `inputs` under `key` and `flags`, into `out`, by this CPU's engine.
fn many(key: &[u32; 8], flags: u32, inputs: &[&[u8]], out: &mut [[u8; OUT_LEN]]) {
    many_on(Engine::detected(), key, flags, inputs, out);
}

/// The roots of `inputs` under `key` and `flags`, into `out`, at the engine's degree: one at a
/// time at [`Degree::One`], else side by side ([`many_of`]).
pub(crate) fn many_on(e: Engine, key: &[u32; 8], flags: u32, inputs: &[&[u8]], out: &mut [[u8; OUT_LEN]]) {
    if inputs.len() != out.len() {
        return;
    }
    match e.degree {
        Degree::One => {
            for (input, slot) in inputs.iter().zip(out.iter_mut()) {
                *slot = one_shot(e, key, flags, input);
            }
        }
        Degree::Two => many_lanes::<2>(e, key, flags, inputs, out),
        Degree::Four => many_lanes::<4>(e, key, flags, inputs, out),
        Degree::Eight => many_lanes::<8>(e, key, flags, inputs, out),
        Degree::Sixteen => many_lanes::<16>(e, key, flags, inputs, out),
    }
}

/// [`many_of`] at `L` lanes on the instructions the engine's [`Isa`] proves.
fn many_lanes<const L: usize>(e: Engine, key: &[u32; 8], flags: u32, inputs: &[&[u8]], out: &mut [[u8; OUT_LEN]]) {
    #[cfg(target_arch = "x86_64")]
    {
        x86::many::<L>(e, key, flags, inputs, out)
    }
    #[cfg(not(target_arch = "x86_64"))]
    {
        many_of::<L>(e, key, flags, inputs, out)
    }
}

/// [`many`] at `N` lanes. Each lane hashes one input of at most a chunk, a block a step, and
/// takes the next input the step after its last block, so lanes of unequal inputs never wait
/// for each other and no input is sorted or grouped: a tape of mixed lengths costs its blocks
/// divided by `N` steps, plus the last few steps with lanes empty. That needs no buffer, so the
/// crate stays without allocation. An input longer than a chunk is hashed one shot where it
/// comes. Always inlined, so it is vectorized for the features of the function it is inlined
/// into.
#[inline(always)]
fn many_of<const N: usize>(e: Engine, key: &[u32; 8], flags: u32, inputs: &[&[u8]], out: &mut [[u8; OUT_LEN]]) {
    let full = const { Cast::<usize, u32>::truncate(BLOCK_LEN) };
    let mut cv: [[u32; N]; 8] = broadcast(key);
    // Each occupied lane owns its output slot until the final compression.
    let mut slots: [Option<&mut [u8; OUT_LEN]>; N] = [const { None }; N];
    let mut rest: [&[u8]; N] = [&[]; N];
    let mut start = [0u32; N];
    let mut pending = inputs.iter().zip(out.iter_mut());
    loop {
        let mut live = false;
        for (lane, ((slot, remaining), first)) in slots.iter_mut().zip(&mut rest).zip(&mut start).enumerate() {
            if slot.is_none() {
                while let Some((&input, dest)) = pending.next() {
                    if input.len() > CHUNK_LEN {
                        *dest = one_shot(e, key, flags, input);
                        continue;
                    }
                    *slot = Some(dest);
                    *remaining = input;
                    *first = CHUNK_START;
                    for (column, &value) in cv.iter_mut().zip(key) {
                        if let Some(word) = column.get_mut(lane) {
                            *word = value;
                        }
                    }
                    break;
                }
            }
            live |= slot.is_some();
        }
        if !live {
            if flags != 0 {
                scrub(&mut cv, [0; N]);
            }
            return;
        }
        let mut rows = [[0; 16]; N];
        let mut block_len = [0; N];
        let mut lane_flags = [0; N];
        let mut last = [false; N];
        let states = rest.iter_mut().zip(&mut start).zip(&mut last);
        let blocks = rows.iter_mut().zip(&mut block_len).zip(&mut lane_flags);
        for (((remaining, first), done), ((row, len), bits)) in states.zip(blocks) {
            *bits = flags | *first;
            *first = 0;
            if let Some((block, after)) = take_prefix::<BLOCK_LEN>(*remaining) {
                *row = lanes::block_words(block);
                *len = full;
                *remaining = after;
            } else {
                // An idle lane hashes an empty block, and nothing reads its result.
                *row = lanes::padded_words(*remaining);
                // No complete prefix with trailing bytes, so at most 64 bytes remain.
                *len = remaining.len().truncate_to::<u32>();
                *bits |= CHUNK_END | ROOT;
                *done = true;
            }
        }
        cv = lanes::compress_each(
            &cv,
            &lanes::columns(&rows),
            [0; N],
            [0; N],
            block_len,
            lane_flags,
        );
        if flags != 0 {
            scrub(&mut rows, [0; 16]);
        }
        for (lane, (slot, done)) in slots.iter_mut().zip(last).enumerate() {
            if !done {
                continue;
            }
            if let Some(dest) = slot.take() {
                let mut digest = [0u32; 8];
                for (word, column) in digest.iter_mut().zip(&cv) {
                    if let Some(value) = column.get(lane) {
                        *word = *value;
                    }
                }
                *dest = bytes_of(&digest);
                if flags != 0 {
                    scrub(&mut digest, 0);
                }
            }
        }
    }
}

/// The wide code compiled for AVX-512F (each word of the transposed state one 512-bit register
/// at 16 lanes, the rotates `vprord`) and for AVX2 (one 256-bit register a word at 8), where
/// the baseline would give them SSE2's 128-bit registers and three instructions a rotate; and
/// the row-vector single compression with AVX2's `vpshufb` for its byte rotations.
///
/// Every `unsafe` call below rests on one assumption, the [`Isa`] contract: an `Isa` of kind
/// `Avx2` is made only by [`Isa::avx2_unchecked`], whose caller promised the CPU has AVX2, or
/// by [`Isa::detected`] after [`crate::cpu::has`] said so; one of kind `Avx512` likewise for AVX-512F
/// and AVX2 both. Each proof includes the implied features and OS register support.
/// The functions operate on ordinary borrowed arrays and slices with no extra
/// alignment, aliasing or length requirements for memory safety.
#[cfg(target_arch = "x86_64")]
#[expect(unsafe_code, reason = "Isa proves CPU and OS support for each target-feature call")]
mod x86 {
    use crate::engine::{Engine, Isa, IsaKind};
    use crate::{CHUNK_LEN, OUT_LEN, rows, tree};

    pub(crate) fn chunks<const L: usize>(
        isa: Isa,
        key: &[u32; 8],
        flags: u32,
        whole: &[&[u8; CHUNK_LEN]],
        counter: u64,
        out: &mut [[u32; 8]],
    ) {
        match isa.kind() {
            IsaKind::Baseline => tree::chunks_of::<L>(key, flags, whole, counter, out),
            // SAFETY: the `Isa` contract above: this CPU has AVX2.
            IsaKind::Avx2 => unsafe { chunks_avx2::<L>(key, flags, whole, counter, out) },
            // SAFETY: the `Isa` contract above: this CPU has AVX-512F.
            IsaKind::Avx512 => unsafe { chunks_avx512::<L>(key, flags, whole, counter, out) },
        }
    }

    pub(crate) fn parents<const L: usize>(
        isa: Isa,
        key: &[u32; 8],
        flags: u32,
        pairs: &[&[[u32; 8]; 2]],
        out: &mut [[u32; 8]],
    ) {
        match isa.kind() {
            IsaKind::Baseline => tree::parents_of::<L>(key, flags, pairs, out),
            // SAFETY: the `Isa` contract above: this CPU has AVX2.
            IsaKind::Avx2 => unsafe { parents_avx2::<L>(key, flags, pairs, out) },
            // SAFETY: the `Isa` contract above: this CPU has AVX-512F.
            IsaKind::Avx512 => unsafe { parents_avx512::<L>(key, flags, pairs, out) },
        }
    }

    pub(crate) fn many<const L: usize>(
        e: Engine,
        key: &[u32; 8],
        flags: u32,
        inputs: &[&[u8]],
        out: &mut [[u8; OUT_LEN]],
    ) {
        match e.isa.kind() {
            IsaKind::Baseline => super::many_of::<L>(e, key, flags, inputs, out),
            // SAFETY: the `Isa` contract above: this CPU has AVX2.
            IsaKind::Avx2 => unsafe { many_avx2::<L>(e, key, flags, inputs, out) },
            // SAFETY: the `Isa` contract above: this CPU has AVX-512F.
            IsaKind::Avx512 => unsafe { many_avx512::<L>(e, key, flags, inputs, out) },
        }
    }

    pub(crate) fn rows(
        isa: Isa,
        cv: &[u32; 8],
        block: &[u32; 16],
        counter: u64,
        block_len: u32,
        flags: u32,
    ) -> [u32; 16] {
        match isa.kind() {
            IsaKind::Baseline => rows::compress(cv, block, counter, block_len, flags),
            // SAFETY: the `Isa` contract above: this CPU has AVX2 (an `Avx512` one has it too).
            IsaKind::Avx2 | IsaKind::Avx512 => unsafe { rows_avx2(cv, block, counter, block_len, flags) },
        }
    }

    #[target_feature(enable = "avx2")]
    fn chunks_avx2<const L: usize>(key: &[u32; 8], flags: u32, whole: &[&[u8; CHUNK_LEN]], counter: u64, out: &mut [[u32; 8]]) {
        tree::chunks_of::<L>(key, flags, whole, counter, out);
    }

    #[target_feature(enable = "avx512f")]
    fn chunks_avx512<const L: usize>(key: &[u32; 8], flags: u32, whole: &[&[u8; CHUNK_LEN]], counter: u64, out: &mut [[u32; 8]]) {
        tree::chunks_of::<L>(key, flags, whole, counter, out);
    }

    #[target_feature(enable = "avx2")]
    fn parents_avx2<const L: usize>(key: &[u32; 8], flags: u32, pairs: &[&[[u32; 8]; 2]], out: &mut [[u32; 8]]) {
        tree::parents_of::<L>(key, flags, pairs, out);
    }

    #[target_feature(enable = "avx512f")]
    fn parents_avx512<const L: usize>(key: &[u32; 8], flags: u32, pairs: &[&[[u32; 8]; 2]], out: &mut [[u32; 8]]) {
        tree::parents_of::<L>(key, flags, pairs, out);
    }

    #[target_feature(enable = "avx2")]
    fn many_avx2<const L: usize>(e: Engine, key: &[u32; 8], flags: u32, inputs: &[&[u8]], out: &mut [[u8; OUT_LEN]]) {
        super::many_of::<L>(e, key, flags, inputs, out);
    }

    #[target_feature(enable = "avx512f")]
    fn many_avx512<const L: usize>(e: Engine, key: &[u32; 8], flags: u32, inputs: &[&[u8]], out: &mut [[u8; OUT_LEN]]) {
        super::many_of::<L>(e, key, flags, inputs, out);
    }

    #[target_feature(enable = "avx2")]
    fn rows_avx2(cv: &[u32; 8], block: &[u32; 16], counter: u64, block_len: u32, flags: u32) -> [u32; 16] {
        rows::compress(cv, block, counter, block_len, flags)
    }
}

#[cfg(test)]
mod tests {
    use blaze_sim::{Config, Tape, check};

    use super::{
        BLOCK_LEN, CHUNK_LEN, Hasher, SubtreeHasher, compress, compress_in_place, context_key, first_8,
        finalize_subtrees, finalize_subtrees_from_context_key, finalize_subtrees_keyed, lanes,
    };

    #[test]
    fn last_chunk_cannot_append_past_the_byte_limit() {
        let mut h = Hasher::new();
        h.chunk.counter = u64::MAX / CHUNK_LEN as u64;
        h.update(&[0; CHUNK_LEN - 1]);
        assert_eq!(h.count(), u64::MAX);
        assert!(!h.is_err());
        h.update(&[1]);
        assert!(h.is_err());
        assert_eq!(h.count(), u64::MAX);
    }

    #[test]
    fn subtree_requires_a_representable_byte_offset() {
        let mut h = SubtreeHasher::new_subtree(u64::MAX / CHUNK_LEN as u64 + 1);
        assert!(h.is_err());
        assert!(h.update(b"abc").is_err());
    }

    #[test]
    fn subtree_limit_includes_start_offset() {
        let mut h = SubtreeHasher::new_subtree(u64::MAX / CHUNK_LEN as u64);
        assert!(!h.is_err());
        h.update(&[0; CHUNK_LEN]);
        assert!(h.is_err());
        assert_eq!(h.chunk.len(), 0);
    }

    #[test]
    fn xof_position_cannot_wrap() {
        let mut reader = Hasher::new().finalize_xof();
        reader.set_position(u64::MAX - 1);
        reader.fill(&mut [0]);
        assert_eq!(reader.position(), u64::MAX);
        let mut out = [42];
        reader.fill(&mut out);
        assert_eq!(reader.position(), u64::MAX);
        assert_eq!(out, [42]);
    }

    #[test]
    fn clearing_includes_inactive_stack_slots_and_buffered_bytes() {
        let mut h = SubtreeHasher::new_keyed(&[42; 32], 0);
        h.update(&[17; CHUNK_LEN + 1]);
        h.stack[super::MAX_DEPTH] = [9; 8];
        super::clear_state(&mut h.key, &mut h.chunk, &mut h.stack);
        assert_eq!(h.key, [0; 8]);
        assert_eq!(h.chunk.cv, [0; 8]);
        assert_eq!(h.chunk.block, [0; BLOCK_LEN]);
        assert!(h.stack.iter().all(|cv| *cv == [0; 8]));
        assert!(core::mem::needs_drop::<Hasher>());
        assert!(core::mem::needs_drop::<SubtreeHasher>());
        assert!(core::mem::needs_drop::<super::OutputReader>());
    }

    #[test]
    fn stack_stays_empty_through_the_first_chunk() {
        let key = [23; 32];
        let chunk = [42; CHUNK_LEN];
        let mut h = Hasher::new_keyed(&key);
        h.update(&chunk);
        assert!(matches!(&h.stack, super::CvStack::Empty));
        assert_eq!(h.finalize(), super::keyed_hash(&key, &chunk));

        let mut longer = h.clone();
        longer.update(&[42]);
        assert!(matches!(&longer.stack, super::CvStack::Active { len: 1, .. }));
        assert_eq!(longer.finalize(), super::keyed_hash(&key, &[42; CHUNK_LEN + 1]));
        assert_eq!(h.finalize(), super::keyed_hash(&key, &chunk));
    }

    /// The in-place moves must implement the public schedule in the same direction.
    #[test]
    fn permutation_matches_schedule() {
        let [
            mut m0, mut m1, mut m2, mut m3, mut m4, mut m5, mut m6, mut m7,
            mut m8, mut m9, mut m10, mut m11, mut m12, mut m13, mut m14, mut m15,
        ] = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15];
        permute!(m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, m12, m13, m14, m15);
        assert_eq!([m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, m12, m13, m14, m15], crate::SCHEDULE);
    }

    /// Deterministic byte value at stream offset `pos`, avoiding any heap buffer for multi-MB tests.
    fn pattern_byte(pos: usize) -> u8 {
        let mut x = (pos as u64).wrapping_add(1).wrapping_mul(0x9e37_79b9_7f4a_7c15);
        x ^= x >> 30;
        x = x.wrapping_mul(0xbf58_476d_1ce4_e5b9);
        x ^= x >> 27;
        x = x.wrapping_mul(0x94d0_49bb_1331_11eb);
        ((x ^ (x >> 31)) >> 56) as u8
    }

    /// Fills `dst` with [`pattern_byte`] starting at logical stream offset `start`.
    fn fill_pattern(start: usize, dst: &mut [u8]) {
        for (i, byte) in dst.iter_mut().enumerate() {
            *byte = pattern_byte(start + i);
        }
    }

    /// Streams logical bytes `start..end` into `feed` in pieces cycling through `splits`
    /// (or 8 KiB chunks when `splits` is empty), using only a stack buffer.
    fn stream_pattern(start: usize, end: usize, splits: &[usize], mut feed: impl FnMut(&[u8])) {
        let mut buf = [0u8; 8192];
        let mut at = start;
        let mut step = 0usize;
        while at < end {
            let want = if splits.is_empty() {
                buf.len()
            } else {
                splits[step % splits.len()].max(1).min(buf.len())
            };
            let take = want.min(end - at);
            fill_pattern(at, &mut buf[..take]);
            feed(&buf[..take]);
            at += take;
            step += 1;
        }
    }

    #[test]
    fn a_non_root_digest_cannot_be_promoted_to_root() {
        let cv = SubtreeHasher::new_subtree(0).update(b"abc").finalize_non_root();
        assert_eq!(super::finalize_subtrees_checked(super::Engine::SCALAR, &super::IV, 0, 1, &[cv], None), None);
    }

    #[test]
    fn invalid_stripe_width_is_rejected() {
        assert_eq!(super::finalize_subtrees_checked(super::Engine::SCALAR, &super::IV, 0, 3, &[[0; 8]; 2], None), None);
    }

    #[test]
    fn full_stripes_must_fit_the_byte_limit() {
        assert_eq!(super::finalize_subtrees_checked(super::Engine::SCALAR, &super::IV, 0, 1 << 53, &[[0; 8]; 2], None), None);
    }

    #[test]
    fn mismatched_digest_count_is_rejected() {
        let mut out = [[42; 32]; 2];
        super::hash_many(&[b"one"], &mut out);
        assert_eq!(out, [[42; 32]; 2]);
    }

    #[test]
    fn oversized_last_block_uses_only_first_block() {
        let mut bytes = [7; BLOCK_LEN + 1];
        bytes[BLOCK_LEN] = 99;
        assert_eq!(lanes::padded_words(&bytes), lanes::block_words(&[7; BLOCK_LEN]));
    }

    fn parallel_hash_pattern_plain(len: usize, stripe_chunks: u64, splits: &[usize]) -> [u8; 32] {
        let stripe_bytes = usize::try_from(stripe_chunks).expect("stripe fits") * CHUNK_LEN;
        if len == 0 {
            return finalize_subtrees(stripe_chunks, &[], None);
        }
        if len <= stripe_bytes {
            let mut h = SubtreeHasher::new_subtree(0);
            stream_pattern(0, len, splits, |chunk| {
                h.update(chunk);
            });
            return h.finalize_root();
        }
        let full_count = len / stripe_bytes;
        let mut full_cvs = [[0u32; 8]; 2048];
        assert!(full_count <= full_cvs.len(), "test stack cap");
        for (i, slot) in full_cvs[..full_count].iter_mut().enumerate() {
            let lo = i * stripe_bytes;
            let hi = lo + stripe_bytes;
            let mut h = SubtreeHasher::new_subtree(u64::try_from(i).expect("i fits") * stripe_chunks);
            stream_pattern(lo, hi, splits, |chunk| {
                h.update(chunk);
            });
            *slot = h.finalize_non_root();
        }
        let rem_lo = full_count * stripe_bytes;
        let tail_cv = if rem_lo < len {
            let mut h = SubtreeHasher::new_subtree(u64::try_from(full_count).expect("n fits") * stripe_chunks);
            stream_pattern(rem_lo, len, splits, |chunk| {
                h.update(chunk);
            });
            Some(h.finalize_non_root())
        } else {
            None
        };
        finalize_subtrees(stripe_chunks, &full_cvs[..full_count], tail_cv)
    }

    fn feed_slice_split(hasher: &mut SubtreeHasher, data: &[u8], splits: &[usize]) {
        if splits.is_empty() {
            hasher.update(data);
            return;
        }
        let mut at = 0usize;
        let mut step = 0usize;
        while at < data.len() {
            let take = splits[step % splits.len()].max(1).min(data.len() - at);
            hasher.update(&data[at..at + take]);
            at += take;
            step += 1;
        }
    }

    fn parallel_hash_slice_plain(data: &[u8], stripe_chunks: u64, splits: &[usize]) -> [u8; 32] {
        let stripe_bytes = usize::try_from(stripe_chunks).expect("stripe fits") * CHUNK_LEN;
        if data.is_empty() {
            return finalize_subtrees(stripe_chunks, &[], None);
        }
        if data.len() <= stripe_bytes {
            let mut h = SubtreeHasher::new_subtree(0);
            feed_slice_split(&mut h, data, splits);
            return h.finalize_root();
        }
        let full_count = data.len() / stripe_bytes;
        let mut full_cvs = [[0u32; 8]; 64];
        assert!(full_count <= full_cvs.len(), "slice stack cap");
        for (i, slot) in full_cvs[..full_count].iter_mut().enumerate() {
            let lo = i * stripe_bytes;
            let hi = lo + stripe_bytes;
            let mut h = SubtreeHasher::new_subtree(u64::try_from(i).expect("i fits") * stripe_chunks);
            feed_slice_split(&mut h, &data[lo..hi], splits);
            *slot = h.finalize_non_root();
        }
        let rem_lo = full_count * stripe_bytes;
        let tail_cv = if rem_lo < data.len() {
            let mut h = SubtreeHasher::new_subtree(u64::try_from(full_count).expect("n fits") * stripe_chunks);
            feed_slice_split(&mut h, &data[rem_lo..], splits);
            Some(h.finalize_non_root())
        } else {
            None
        };
        finalize_subtrees(stripe_chunks, &full_cvs[..full_count], tail_cv)
    }

    /// `SubtreeHasher` + `finalize_subtrees` matches both `blaze_blake3::Hasher` and the
    /// official `blake3` crate bit-for-bit across critical lengths, power-of-two stripe widths,
    /// and arbitrary odd streaming splits.
    #[test]
    fn subtree_hasher_matches_reference_across_lengths_stripes_and_splits() {
        const LENGTHS: &[usize] = &[
            0, 1, 1023, 1024, 1025, 65_535, 65_536, 65_537, 131_072, 196_608, 500_000, 1_500_000,
        ];
        const STRIPES: &[u64] = &[1, 2, 4, 8, 16, 64];
        const ODD_SPLITS: &[&[usize]] = &[&[], &[1, 7, 63, 64, 65, 333, 1023, 1025, 4099]];

        for &len in LENGTHS {
            let mut serial = Hasher::new();
            let mut reference = blake3::Hasher::new();
            stream_pattern(0, len, &[], |chunk| {
                serial.update(chunk);
                reference.update(chunk);
            });
            let want_serial = serial.finalize();
            let want_ref = *reference.finalize().as_bytes();
            assert_eq!(want_serial, want_ref, "serial mismatch at len={len}");

            for &stripe_chunks in STRIPES {
                for &splits in ODD_SPLITS {
                    if len > 196_608 && !splits.is_empty() && stripe_chunks < 64 {
                        continue;
                    }
                    let got = parallel_hash_pattern_plain(len, stripe_chunks, splits);
                    assert_eq!(
                        got, want_ref,
                        "subtree plain mismatch at len={len}, stripe_chunks={stripe_chunks}, splits={splits:?}"
                    );
                }
            }
        }
    }

    /// `SubtreeHasher` + `finalize_subtrees_from_context_key` and `finalize_subtrees_keyed` match
    /// official `blake3` derive-key and keyed modes bit-for-bit.
    #[test]
    fn subtree_hasher_matches_derive_key_and_keyed_modes() {
        let domain = "blaze plain store segment 1";
        let ctx_key = context_key(domain);
        let mut mac_key = [0; 32];
        for (i, byte) in mac_key.iter_mut().enumerate() {
            *byte = (i as u8).wrapping_mul(13).wrapping_add(7);
        }
        let splits = [17usize, 64, 511, 1024, 2049, 8193];

        for &len in &[0usize, 1, 1024, 1025, 65_536, 131_072, 196_609, 300_000] {
            let mut ref_dk = blake3::Hasher::new_derive_key(domain);
            let mut ref_mac = blake3::Hasher::new_keyed(&mac_key);
            stream_pattern(0, len, &[], |chunk| {
                ref_dk.update(chunk);
                ref_mac.update(chunk);
            });
            let want_dk = *ref_dk.finalize().as_bytes();
            let want_mac = *ref_mac.finalize().as_bytes();

            for &stripe_chunks in &[1u64, 4, 16, 64] {
                let stripe_bytes = usize::try_from(stripe_chunks).expect("fit") * CHUNK_LEN;
                let (got_dk, got_mac) = if len == 0 {
                    (
                        finalize_subtrees_from_context_key(&ctx_key, stripe_chunks, &[], None),
                        finalize_subtrees_keyed(&mac_key, stripe_chunks, &[], None),
                    )
                } else if len <= stripe_bytes {
                    let mut h_dk = SubtreeHasher::new_from_context_key(&ctx_key, 0);
                    let mut h_mac = SubtreeHasher::new_keyed(&mac_key, 0);
                    stream_pattern(0, len, &splits, |chunk| {
                        h_dk.update(chunk);
                        h_mac.update(chunk);
                    });
                    (h_dk.finalize_root(), h_mac.finalize_root())
                } else {
                    let full = len / stripe_bytes;
                    let mut dk_cvs = [[0u32; 8]; 512];
                    let mut mac_cvs = [[0u32; 8]; 512];
                    assert!(full <= dk_cvs.len());
                    for i in 0..full {
                        let lo = i * stripe_bytes;
                        let hi = lo + stripe_bytes;
                        let sc = u64::try_from(i).expect("fit") * stripe_chunks;
                        let mut h_dk = SubtreeHasher::new_from_context_key(&ctx_key, sc);
                        let mut h_mac = SubtreeHasher::new_keyed(&mac_key, sc);
                        stream_pattern(lo, hi, &splits, |chunk| {
                            h_dk.update(chunk);
                            h_mac.update(chunk);
                        });
                        dk_cvs[i] = h_dk.finalize_non_root();
                        mac_cvs[i] = h_mac.finalize_non_root();
                    }
                    let rem = full * stripe_bytes;
                    let (dk_tail, mac_tail) = if rem < len {
                        let sc = u64::try_from(full).expect("fit") * stripe_chunks;
                        let mut h_dk = SubtreeHasher::new_from_context_key(&ctx_key, sc);
                        let mut h_mac = SubtreeHasher::new_keyed(&mac_key, sc);
                        stream_pattern(rem, len, &splits, |chunk| {
                            h_dk.update(chunk);
                            h_mac.update(chunk);
                        });
                        (Some(h_dk.finalize_non_root()), Some(h_mac.finalize_non_root()))
                    } else {
                        (None, None)
                    };
                    (
                        finalize_subtrees_from_context_key(&ctx_key, stripe_chunks, &dk_cvs[..full], dk_tail),
                        finalize_subtrees_keyed(&mac_key, stripe_chunks, &mac_cvs[..full], mac_tail),
                    )
                };
                assert_eq!(got_dk, want_dk, "derive-key mismatch len={len} stripe={stripe_chunks}");
                assert_eq!(got_mac, want_mac, "keyed mismatch len={len} stripe={stripe_chunks}");
            }
        }
    }

    /// Property test: arbitrary drawn lengths, power-of-two stripe widths, and random streaming
    /// chunk splits match official `blake3::hash` bit-for-bit.
    #[test]
    fn subtree_hasher_property_matches_blake3() {
        check(Config::cases(200), |tape: &Tape| {
            let len = usize::try_from(tape.range(0..20_000, "len")).expect("len fits");
            let mut data = [0u8; 20_000];
            tape.fill(&mut data[..len], "data");
            let shift = tape.range(0..5, "stripe_shift");
            let stripe_chunks = 1u64 << shift;
            let n_splits = usize::try_from(tape.range(1..6, "n_splits")).expect("n_splits fits");
            let mut splits = [1usize; 6];
            for slot in &mut splits[..n_splits] {
                *slot = usize::try_from(tape.range(1..2049, "split")).expect("split fits");
            }
            let got = parallel_hash_slice_plain(&data[..len], stripe_chunks, &splits[..n_splits]);
            let want = *blake3::hash(&data[..len]).as_bytes();
            assert_eq!(got, want, "len={len} stripe_chunks={stripe_chunks} splits={:?}", &splits[..n_splits]);
        });
    }

    /// The in-place form is the first eight words of [`compress`] of the block's words: drawn
    /// chaining values, blocks, counters, lengths and flags.
    #[test]
    fn in_place_is_the_first_eight_words() {
        check(Config::cases(2_000), |tape: &Tape| {
            let mut cv = [0; 8];
            for word in &mut cv {
                *word = tape.next_u32("cv");
            }
            let mut block = [0; BLOCK_LEN];
            tape.fill(&mut block, "block");
            let counter = tape.next_u64("counter");
            let block_len = u32::try_from(tape.range(0..65, "block length")).expect("at most 64");
            let flags = u32::try_from(tape.below(128, "flags")).expect("under 128");
            let want = first_8(&compress(&cv, &lanes::block_words(&block), counter, block_len, flags));
            let mut got = cv;
            compress_in_place(&mut got, &block, counter, block_len, flags);
            assert_eq!(got, want);
        });
    }
}

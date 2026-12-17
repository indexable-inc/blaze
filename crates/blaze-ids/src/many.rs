//! [`ContentId::of_many_in`](crate::ContentId::of_many_in): many short inputs hashed a lane each.
//!
//! A one-chunk input's blocks before its last go through [`leading_lanes`], and each input's
//! last block, of any length, through the same lane-wise compression as [`b3::tree`]'s chunks
//! and parents. `of_many_is_of_for_each` holds every path to the hasher at every
//! length and grouping, and the tests here hold one lane from the key to `blaze-blake3`,
//! so a change in any fails there and not in an ID.

use core::alloc::Allocator;

#[cfg(all(target_arch = "x86_64", not(mblaze)))]
use blaze_blake3::cpu::{self, Feature};
use blaze_blake3::{
    CHUNK_END, CHUNK_START, DERIVE_KEY_MATERIAL, ROOT, broadcast, bytes_of, words_of,
    lanes::{block_words, columns, padded_words, rows_of},
};
use blaze_int::{Int, idx};
use blaze_own::{Erased, cap::Vec as CapVec};

use crate::{
    ContentId,
    b3::{self, BLOCK_LEN, CHUNK_LEN, ContextKey, LANES},
    radix,
};

/// How a backend hashes what [`compress_lanes`] doesn't: a one-chunk input's blocks before its
/// last, and an input longer than a chunk.
pub(crate) trait Leading {
    /// The chaining value after the first `blocks` blocks (1 to 15) of each of `members`, a
    /// lane each, written to `cvs` in their order.
    fn leading_blocks(
        key: &[u32; 8],
        inputs: &[&[u8]],
        members: &[u32],
        blocks: usize,
        cvs: &mut [[u32; 8]],
    );

    /// The derived key of `input`, longer than a chunk, under the context key `key`.
    fn long(key: &ContextKey, input: &[u8]) -> [u8; 32];
}

/// The buffers [`ContentId::of_many_into`](crate::ContentId::of_many_into) works in, the
/// caller's and in its allocator, kept warm from call to call by whoever holds it (a worker's
/// scratch): the inputs grouped by leading blocks, the grouping's cursors and one group's
/// chaining values. Nothing of a call is left in it that a later call reads.
pub struct ManyScratch<A: Allocator + Clone> {
    groups: radix::Csr<u32, A>,
    /// std's `Vec` in `A`: blaze-radix's `Csr::rebuild` takes its cursors so.
    cursors: std::vec::Vec<u32, A>,
    cvs: CapVec<[u32; 8]>,
}

impl<A: Allocator + Clone> ManyScratch<A> {
    /// Empty, its buffers to be in `alloc`; nothing is allocated until the first call.
    pub fn new_in(alloc: A) -> ManyScratch<A> {
        ManyScratch {
            groups: radix::Csr::new_in(alloc.clone()),
            cursors: std::vec::Vec::new_in(alloc),
            cvs: CapVec::new(),
        }
    }
}

impl<A: Allocator + Clone> Drop for ManyScratch<A> {
    fn drop(&mut self) {
        // The cursor buffer owns the allocator used for both buffers.
        let erased = Erased::new(self.cursors.allocator());
        with alloc = erased.handle() { self.cvs.clear_and_free() }
    }
}

/// Blocks before the final block, or None for inputs handled by the long path.
fn leading(len: usize) -> Option<u32> {
    match u32::try_from(len) {
        Ok(n) if len <= CHUNK_LEN => Some(n.saturating_sub(1) / b3::BLOCK_LEN_U32),
        Ok(_) | Err(_) => None,
    }
}

/// The content IDs of `inputs` in a vector of `alloc`, the call's scratch in `alloc` too.
pub(crate) fn of_many_in<A: Allocator + Clone>(
    key: &ContextKey,
    inputs: &[&[u8]],
    alloc: A,
) -> blaze_own::Vec<ContentId, A> {
    // alloc: the result, which the caller keeps, and the call's scratch, freed on return
    let mut out = blaze_own::Vec::with_capacity_in(inputs.len(), alloc.clone());
    let mut scratch = ManyScratch::new_in(alloc);
    of_many_into::<b3::Many, _, _>(key, inputs, &mut out, &mut scratch);
    out
}

/// [`of_many_in`] by the backend `L`, replacing `out`, working in `scratch`: a warm
/// call whose `out` and `scratch` have the room allocates nothing.
pub(crate) fn of_many_into<L: Leading, A: Allocator, B: Allocator + Clone>(
    key: &ContextKey,
    inputs: &[&[u8]],
    out: &mut blaze_own::Vec<ContentId, A>,
    scratch: &mut ManyScratch<B>,
) {
    // Beyond the CSR's u32 positions and prefix sums, use the stack-only lane path.
    // A later batch must not need to grow scratch after earlier output was written.
    let Ok(count) = u32::try_from(inputs.len()) else {
        out.resize(inputs.len(), ContentId::default());
        crate::each::fill_slots(key, inputs, out.as_mut_slice());
        return;
    };
    crate::hashed_many(inputs);
    if count == 0 {
        out.clear();
        return;
    }
    let words = words_of(key);
    let ManyScratch { groups, cursors, cvs } = scratch;
    groups.rebuild(
        CHUNK_LEN / BLOCK_LEN,
        (0..count).zip(inputs).filter_map(|(at, input)| Some((leading(input.len())?, at))),
        cursors,
    );
    // Only groups with leading blocks need chaining values. Reserve the largest
    // before changing the caller's output, then reuse that space for every group.
    let largest = (1..groups.rows()).map(|group| groups.row(group).len()).max().unwrap_or(0);
    if cvs.len() < largest {
        let erased = Erased::new(cursors.allocator());
        with alloc = erased.handle() { cvs.resize(largest, [0; 8]) }
    }
    out.resize(inputs.len(), ContentId::default());
    for (slot, input) in out.iter_mut().zip(inputs) {
        if leading(input.len()).is_none() {
            *slot = ContentId(L::long(key, input));
        }
    }
    for group in 0..groups.rows() {
        let members = groups.row(group);
        if members.is_empty() {
            continue;
        }
        let start = if group == 0 {
            Start::Key(&words)
        } else {
            let (values, _) = cvs.as_mut_slice().split_at_mut(members.len());
            L::leading_blocks(&words, inputs, members, group, values);
            Start::After(values)
        };
        last_blocks(inputs, members, start, group, out);
    }
}

/// What a group's last blocks are compressed from: the context key itself, for inputs of at
/// most one block, else each member's chaining value after its leading blocks.
#[derive(Clone, Copy)]
enum Start<'a> {
    Key(&'a [u32; 8]),
    After(&'a [[u32; 8]]),
}

/// Each of `members`' last block, the bytes from block `group` on, compressed from `start` as
/// its chunk's end and the root, its content ID written to `out`: 16 lanes in AVX-512 registers
/// and 8 in AVX2 ones where the CPU has them, else [`LANES`] at the target's baseline.
fn last_blocks(
    inputs: &[&[u8]],
    members: &[u32],
    start: Start<'_>,
    group: usize,
    out: &mut [ContentId],
) {
    #[cfg(all(target_arch = "x86_64", not(mblaze)))]
    {
        if cpu::has(Feature::Avx512f) {
            return x86::last_blocks_avx512(inputs, members, start, group, out);
        }
        if cpu::has(Feature::Avx2) {
            return x86::last_blocks_avx2(inputs, members, start, group, out);
        }
    }
    last_blocks_of::<LANES>(inputs, members, start, group, out);
}

/// [`last_blocks`] `N` members at a time. Always inlined, so it is vectorized for the features
/// of the function it is inlined into.
#[inline(always)]
fn last_blocks_of<const N: usize>(
    inputs: &[&[u8]],
    members: &[u32],
    mut start: Start<'_>,
    group: usize,
    out: &mut [ContentId],
) {
    let first = if group == 0 { CHUNK_START } else { 0 };
    let flags = DERIVE_KEY_MATERIAL | first | CHUNK_END | ROOT;
    let result = members.chunks(N).try_for_each(|batch| {
        let cv: [[u32; N]; 8] = match start {
            Start::Key(key) => broadcast(key),
            Start::After(cvs) => {
                let previous = cvs.get(..batch.len()).ok_or("missing chaining values")?;
                let rest = cvs.get(batch.len()..).ok_or("missing chaining values")?;
                start = Start::After(rest);
                let mut cv = [[0; N]; 8];
                for (word, column) in cv.iter_mut().enumerate() {
                    for (lane, words) in column.iter_mut().zip(previous) {
                        *lane = *words.get(word).ok_or("invalid chaining word")?;
                    }
                }
                cv
            }
        };
        let mut rows = [[0; 16]; N];
        let mut block_len = [0; N];
        for ((row, len), &at) in rows.iter_mut().zip(&mut block_len).zip(batch) {
            let input = inputs.get(idx(at)).ok_or("missing input")?;
            let offset = group.checked_mul(BLOCK_LEN).ok_or("block offset overflow")?;
            let last = input
                .get(offset..)
                .filter(|last| last.len() <= BLOCK_LEN)
                .ok_or("invalid final block")?;
            *len = last.len().narrow_or_stop::<u32>();
            *row = padded_words(last);
        }
        let ids = rows_of(&compress_lanes(&cv, &columns(&rows), block_len, flags));
        for (id, &at) in ids.iter().zip(batch) {
            let slot = out.get_mut(idx(at)).ok_or("missing output")?;
            *slot = ContentId(bytes_of(id));
        }
        Ok::<(), &str>(())
    });
    if let Err(reason) = result {
        // An invalid internal grouping must never publish a partially hashed batch.
        panic!("BLAKE3 block group {group}: {reason}");
    }
}

/// BLAKE3's compression of one block of chunk 0 in each of `N` lanes, each with its own block
/// length: [`b3::compress`] at counter 0. Gives the chaining value, the first 32
/// bytes of the output when `flags` has `ROOT`. Always inlined, so a caller compiled with more
/// vector features (`x86::leading_lanes_avx512`) vectorizes it with them.
#[inline(always)]
fn compress_lanes<const N: usize>(
    cv: &[[u32; N]; 8],
    message: &[[u32; N]; 16],
    block_len: [u32; N],
    flags: u32,
) -> [[u32; N]; 8] {
    b3::compress(cv, message, [0; N], [0; N], block_len, flags)
}

/// [`Leading::leading_blocks`] by [`compress_lanes`]: 16 members at a time in AVX-512 registers
/// where the CPU has them, 8 in AVX2 ones, else [`LANES`].
pub(crate) fn leading_lanes(
    key: &[u32; 8],
    inputs: &[&[u8]],
    members: &[u32],
    blocks: usize,
    cvs: &mut [[u32; 8]],
) {
    #[cfg(all(target_arch = "x86_64", not(mblaze)))]
    {
        if cpu::has(Feature::Avx512f) {
            return x86::leading_lanes_avx512(key, inputs, members, blocks, cvs);
        }
        if cpu::has(Feature::Avx2) {
            return x86::leading_lanes_avx2(key, inputs, members, blocks, cvs);
        }
    }
    leading_lanes_of::<LANES>(key, inputs, members, blocks, cvs);
}

/// [`leading_lanes`] `N` members at a time, a block of each per compression. Always inlined, so
/// it is vectorized for the features of the function it is inlined into.
#[inline(always)]
fn leading_lanes_of<const N: usize>(
    key: &[u32; 8],
    inputs: &[&[u8]],
    members: &[u32],
    blocks: usize,
    cvs: &mut [[u32; 8]],
) {
    let flags = DERIVE_KEY_MATERIAL;
    assert_eq!(members.len(), cvs.len(), "one chaining value per member");
    for (batch, output) in members.chunks(N).zip(cvs.chunks_mut(N)) {
        // Resolve each input once. Empty lanes stay zero throughout the block loop.
        let mut lanes: [&[u8]; N] = [&[]; N];
        for (lane, &at) in lanes.iter_mut().zip(batch) {
            let Some(&input) = inputs.get(idx(at)) else {
                panic!("missing BLAKE3 input {at}");
            };
            assert!(input.len() / BLOCK_LEN >= blocks, "BLAKE3 input {at} lacks {blocks} whole blocks");
            *lane = input;
        }
        let mut cv = broadcast::<N>(key);
        for block in 0..blocks {
            let mut rows = [[0; 16]; N];
            for (row, lane) in rows.iter_mut().zip(&mut lanes) {
                if let Some((bytes, rest)) = crate::split_prefix::<BLOCK_LEN>(*lane) {
                    *row = block_words(bytes);
                    *lane = rest;
                }
            }
            let first = if block == 0 { CHUNK_START } else { 0 };
            cv = compress_lanes(&cv, &columns(&rows), [b3::BLOCK_LEN_U32; N], flags | first);
        }
        let rows = rows_of(&cv);
        let (values, _) = rows.split_at(batch.len());
        output.copy_from_slice(values);
    }
}

/// [`leading_lanes_of`] and [`last_blocks_of`] compiled for AVX-512F at 16 lanes (each word of
/// the transposed state one 512-bit register, the rotates `vprord`) and for AVX2 at 8 (one
/// 256-bit register a word), where the baseline would give them SSE2's two 128-bit registers
/// a word and three instructions a rotate.
#[cfg(all(target_arch = "x86_64", not(mblaze)))]
#[expect(unsafe_code, reason = "each target-feature call checks the CPU and OS support first")]
mod x86 {
    use blaze_blake3::cpu::{self, Feature};

    use super::Start;
    use crate::ContentId;

    pub(super) fn leading_lanes_avx512(
        key: &[u32; 8],
        inputs: &[&[u8]],
        members: &[u32],
        blocks: usize,
        cvs: &mut [[u32; 8]],
    ) {
        assert!(
            cpu::has(Feature::Avx512f),
            "AVX-512F lanes on a CPU without it"
        );
        // SAFETY: cpu::has confirms AVX-512F and OS support for ZMM and opmask state.
        unsafe { leading_wide(key, inputs, members, blocks, cvs) }
    }

    pub(super) fn leading_lanes_avx2(
        key: &[u32; 8],
        inputs: &[&[u8]],
        members: &[u32],
        blocks: usize,
        cvs: &mut [[u32; 8]],
    ) {
        assert!(cpu::has(Feature::Avx2), "AVX2 lanes on a CPU without it");
        // SAFETY: cpu::has confirms AVX2 and OS support for saving YMM registers.
        unsafe { leading_narrow(key, inputs, members, blocks, cvs) }
    }

    pub(super) fn last_blocks_avx512(
        inputs: &[&[u8]],
        members: &[u32],
        start: Start<'_>,
        group: usize,
        out: &mut [ContentId],
    ) {
        assert!(
            cpu::has(Feature::Avx512f),
            "AVX-512F lanes on a CPU without it"
        );
        // SAFETY: cpu::has confirms AVX-512F and OS support for ZMM and opmask state.
        unsafe { last_wide(inputs, members, start, group, out) }
    }

    pub(super) fn last_blocks_avx2(
        inputs: &[&[u8]],
        members: &[u32],
        start: Start<'_>,
        group: usize,
        out: &mut [ContentId],
    ) {
        assert!(cpu::has(Feature::Avx2), "AVX2 lanes on a CPU without it");
        // SAFETY: cpu::has confirms AVX2 and OS support for saving YMM registers.
        unsafe { last_narrow(inputs, members, start, group, out) }
    }

    #[target_feature(enable = "avx512f")]
    fn leading_wide(
        key: &[u32; 8],
        inputs: &[&[u8]],
        members: &[u32],
        blocks: usize,
        cvs: &mut [[u32; 8]],
    ) {
        super::leading_lanes_of::<16>(key, inputs, members, blocks, cvs);
    }

    #[target_feature(enable = "avx2")]
    fn leading_narrow(
        key: &[u32; 8],
        inputs: &[&[u8]],
        members: &[u32],
        blocks: usize,
        cvs: &mut [[u32; 8]],
    ) {
        super::leading_lanes_of::<8>(key, inputs, members, blocks, cvs);
    }

    #[target_feature(enable = "avx512f")]
    fn last_wide(
        inputs: &[&[u8]],
        members: &[u32],
        start: Start<'_>,
        group: usize,
        out: &mut [ContentId],
    ) {
        super::last_blocks_of::<16>(inputs, members, start, group, out);
    }

    #[target_feature(enable = "avx2")]
    fn last_narrow(
        inputs: &[&[u8]],
        members: &[u32],
        start: Start<'_>,
        group: usize,
        out: &mut [ContentId],
    ) {
        super::last_blocks_of::<8>(inputs, members, start, group, out);
    }
}

#[cfg(all(test, not(blaze_check)))]
#[test]
fn chunk_and_parent_batches_match_scalar_digests() {
    use blaze_blake3::{Engine, Mode, digest_on};

    let bytes: Vec<u8> = (0..65538usize).map(|i| (i ^ (i >> 8) ^ (i >> 11)).truncate_to::<u8>()).collect();
    const LENGTHS: &[usize] = &[
        0, 1, 63, 64, 65, 1024, 1025, 2048, 4095, 4096, 4097, 8191, 8192, 8193,
        11 * CHUNK_LEN, 16383, 16384, 16385, 27 * CHUNK_LEN + 63, 65535, 65536, 65537,
    ];
    let mut inputs: [&[u8]; LENGTHS.len()] = [&[]; LENGTHS.len()];
    for (input, &n) in inputs.iter_mut().zip(LENGTHS) {
        *input = &bytes[1..1 + n];
    }
    let domain = "blaze batched tree test";
    let key = b3::context_key(domain);
    let ids = ContentId::of_many_in(domain, &inputs, blaze_own::testing::TestHeap);
    for (input, id) in inputs.into_iter().zip(&ids) {
        let plain = digest_on(Engine::SCALAR, Mode::Hash, input);
        assert_eq!(b3::hash(input), plain, "{} bytes", input.len());
        assert_eq!(id.0, digest_on(Engine::SCALAR, Mode::DeriveKey(key), input));
        // Exercise both tree widths even on hosts with only one native kernel.
        for width in [4, 8] {
            if input.len() >= width * CHUNK_LEN {
                let cv = if width == 4 {
                    b3::subtree::<4>(&blaze_blake3::IV, 0, &[], input, 0, ROOT)
                } else {
                    b3::subtree::<8>(&blaze_blake3::IV, 0, &[], input, 0, ROOT)
                };
                assert_eq!(cv, Some(words_of(&plain)), "{width} lanes, {} bytes", input.len());
            }
        }
    }
}

#[cfg(all(test, not(all(mblaze, target_arch = "x86_64"))))]
mod tests;

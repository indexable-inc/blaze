//! [`ChunkedBitSet<I, A>`]: a bit set over a fixed domain in chunks of [`CHUNK_BITS`] bits,
//! where an all-zero or all-one chunk is one word and a mixed chunk is a counted block that
//! copies of the set share until one writes it: the dataflow state of a large function body,
//! where most chunks of most states are uniform and states are copied at every block entry
//! (after rustc's `ChunkedBitSet`, with the uniform chunks a word instead of an enum with a
//! counted pointer).
//!
//! # Layout and floor
//!
//! A chunk is one pointer word. Null means all zeros and address 1 means all ones. A mixed
//! chunk points to a block holding the reference and bit counts, a spare-list link, the
//! allocator and 32 words of bits (280 bytes plus allocator and any extra padding on 64-bit targets).
//! There a set of uniform chunks is 8 bytes per 2,048 ids (a 32nd of a bit set's
//! memory); a mixed chunk costs its block once however many copies share it. `contains` reads
//! the chunk word and at most one bit word: one or two lines. A copy of the set is a copy of
//! its chunk words and one count raised per mixed chunk. A union, difference or intersection
//! visits each chunk once; a uniform chunk on either side is decided by its word alone, and two
//! mixed chunks read their 512 bytes and write 256 at most.
//!
//! A mixed chunk's block is written only when no other copy shares it: a write first copies a
//! shared block (copy on write). The counts are not atomic, so the set is neither `Send` nor
//! `Sync`. Its vector stores raw block pointers, which implement neither trait.
//!
//! # When the plain `BitSet` (blaze-ids) is the right one instead
//!
//! When the domain is small (one chunk or a few: a bit set has no chunk word and no count), or
//! when the set is not copied and its bits are scattered so that every chunk is mixed: then
//! this is a bit set plus a word and a count per 2,048 bits.
//!
//! # Measured (`examples/sets.rs`, release, one Mac run, 2026-11-15)
//!
//! A copy and a union, ns, against a plain bit set: 376 against 2,023 at 262,144 ids, 5,621
//! against 21,955 at 4,194,304. A second run (2026-11-15, one run, this machine): 275 against
//! 682, and 4,233 against 17,908.

use core::alloc::{AllocatorClone, Layout};
use core::{
    any::type_name,
    cell::Cell,
    marker::PhantomData,
    mem::DropGuard,
    ptr::{self, NonNull},
};

use blaze_int::Int;
use blaze_own::{AllocFailure, Erased, cap::Vec, replace_linear};

use crate::{
    error::{fail, overflow, refused},
    id::Id,
    plant::{self, Plant},
};

/// Bits in a chunk.
pub const CHUNK_BITS: usize = 2048;

/// Words in a chunk's block.
const WORDS: usize = CHUNK_BITS / 64;

/// A mixed chunk's bits.
///
/// # Invariants
///
/// - Each live chunk word owns one reference. A spare or detached block also carries
///   a reference until it is installed or released. Only the last owner frees it.
/// - `count` is the number of bits set in `words`. Spares start at zero. A uniform
///   result is detached before release, even if the allocator subsequently panics.
/// - Bits past the domain (in a set's last chunk) are 0.
/// - `alloc` made this block, for `Layout::new::<Block<A>>()`, and frees it.
/// - `next` links the block into a list of spare blocks while a combine holds it, else null.
#[repr(C)]
struct Block<A> {
    // Each reference occupies a distinct pointer slot, so the address space
    // bounds the number of live owners below usize::MAX.
    refs: Cell<usize>,
    count: u32,
    next: *mut Block<A>,
    alloc: A,
    words: [u64; WORDS],
}

/// Address 1 is never a block's (pointer-aligned). Neither sentinel is dereferenced.
#[inline(always)]
fn ones<A>() -> *mut Block<A> {
    ptr::without_provenance_mut(1)
}

/// What a chunk word means.
enum Chunk<A> {
    Zeros,
    Ones,
    Mixed(*mut Block<A>),
}

#[inline(always)]
fn chunk<A>(word: *mut Block<A>) -> Chunk<A> {
    if word.is_null() {
        Chunk::Zeros
    } else if word == ones() {
        Chunk::Ones
    } else {
        Chunk::Mixed(word)
    }
}

/// The words of a chunk of `bits` bits that are all set.
fn full_words(bits: usize) -> [u64; WORDS] {
    let mut words = [0u64; WORDS];
    for (at, word) in words.iter_mut().enumerate() {
        let from = at * 64;
        if from + 64 <= bits {
            *word = !0;
        } else if from < bits {
            *word = (1u64 << (bits - from)) - 1;
        }
    }
    words
}

fn popcount(words: &[u64; WORDS]) -> u32 {
    words.iter().map(|w| w.count_ones()).sum()
}

/// Lowers a block's count of references; the last one frees it through its own allocator.
///
/// # Safety
///
/// `block` is the original allocation pointer. The caller has detached one owned
/// reference and no borrows through that reference remain.
// SAFETY: callers remove the owner before release. No user code runs between checking
// the single-threaded count and either decrementing it or consuming the last owner.
unsafe fn release<A: AllocatorClone>(block: *mut Block<A>) {
    // SAFETY: the detached reference keeps the initialized Cell live for this access.
    let refs = unsafe { &(*block).refs };
    let owners = refs.get();
    if owners > 1 {
        refs.set(owners - 1);
        return;
    }
    // SAFETY: the Cell borrow has ended. The last owner moves out the only field needing
    // drop, then frees the non-null allocation with its original provenance and layout.
    unsafe {
        let alloc = ptr::read(&raw const (*block).alloc);
        alloc.deallocate(NonNull::new_unchecked(block.cast::<u8>()), Layout::new::<Block<A>>());
    }
}

/// Raises a block's count of references for another chunk word.
///
/// # Safety
///
/// The caller holds a live reference to `block` and takes ownership of the new one on success.
#[track_caller]
// SAFETY: only the Cell changes, on one thread, and overflow refuses publication.
unsafe fn share<A>(block: *mut Block<A>) -> Result<(), AllocFailure> {
    // SAFETY: the caller's reference keeps the initialized Cell live through the increment.
    let refs = unsafe { &(*block).refs };
    let Some(more) = refs.get().checked_add(1) else {
        return Err(overflow(type_name::<Block<A>>(), refs.get(), 1));
    };
    refs.set(more);
    Ok(())
}

/// A fresh block of `words` with `count` bits set and one reference, in a clone of `alloc`.
fn new_block<A: AllocatorClone>(alloc: &A, words: [u64; WORDS], count: u32) -> Result<*mut Block<A>, AllocFailure> {
    // Clone before allocating so a panicking clone cannot strand an unowned block.
    let alloc = alloc.clone();
    let layout = Layout::new::<Block<A>>();
    let block = alloc.allocate(layout).map_err(|_| refused(type_name::<Block<A>>(), layout))?;
    let block = block.cast::<Block<A>>().as_ptr();
    // SAFETY: allocate returned exclusive, aligned storage for the entire nonzero Block.
    // Write initializes every field without reading or dropping the old bytes.
    unsafe {
        block.write(Block { refs: Cell::new(1), count, next: ptr::null_mut(), alloc, words });
    }
    Ok(block)
}

/// Spare blocks a combine allocated up front, linked by `next`.
struct Spares<A: AllocatorClone> {
    head: *mut Block<A>,
}

impl<A: AllocatorClone> Spares<A> {
    /// `n` spare blocks, or the refusal with every one made so far freed.
    fn try_new(alloc: &A, n: usize) -> Result<Spares<A>, AllocFailure> {
        let mut spares = Spares { head: ptr::null_mut() };
        for _ in 0..n {
            let block = new_block(alloc, [0; WORDS], 0)?;
            // SAFETY: fresh and live; it joins the list, which `Drop` frees.
            unsafe { (*block).next = spares.head };
            spares.head = block;
        }
        Ok(spares)
    }

    /// A spare block; the combine counted one for every use.
    #[track_caller]
    fn take(&mut self) -> Option<*mut Block<A>> {
        let block = self.head;
        if block.is_null() {
            return None;
        }
        // SAFETY: a block on the list is live and its `next` is the rest of the list.
        unsafe {
            self.head = (*block).next;
            (*block).next = ptr::null_mut();
        }
        Some(block)
    }

    fn drain(&mut self) {
        while let Some(block) = self.take() {
            // SAFETY: a spare block is live with one reference, the list's, given up here.
            unsafe { release(block) };
        }
    }
}

impl<A: AllocatorClone> Drop for Spares<A> {
    fn drop(&mut self) {
        // take() detaches each spare first. Finish the list if an allocator drops badly.
        let mut guard = DropGuard::new(self, |rest| rest.drain());
        guard.drain();
        let _ = DropGuard::dismiss(guard);
    }
}

/// A combine of two sets, chunk by chunk.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Op {
    Union,
    Subtract,
    Intersect,
}

/// A set of ids `I` below a domain. A copy costs one pointer per chunk of 2,048 ids.
/// Out-of-domain insertions and combinations of different domains leave the set unchanged.
pub struct ChunkedBitSet<I: Id, A: AllocatorClone> {
    chunks: Vec<*mut Block<A>>,
    alloc: A,
    domain: usize,
    _id: PhantomData<fn(I) -> I>,
}

impl<I: Id, A: AllocatorClone> ChunkedBitSet<I, A> {
    /// An empty set of ids below `domain`: one word per chunk.
    pub fn try_new_empty_in(domain: u32, alloc: A) -> Result<ChunkedBitSet<I, A>, AllocFailure> {
        ChunkedBitSet::try_filled(domain, alloc, ptr::null_mut())
    }

    /// A set of every id below `domain`.
    pub fn try_new_full_in(domain: u32, alloc: A) -> Result<ChunkedBitSet<I, A>, AllocFailure> {
        ChunkedBitSet::try_filled(domain, alloc, ones())
    }

    /// [`ChunkedBitSet::try_new_empty_in`], panicking with the refusal.
    pub fn new_empty_in(domain: u32, alloc: A) -> ChunkedBitSet<I, A> {
        match ChunkedBitSet::try_new_empty_in(domain, alloc) {
            Ok(set) => set,
            Err(failure) => fail(failure),
        }
    }

    fn try_filled(domain: u32, alloc: A, word: *mut Block<A>) -> Result<ChunkedBitSet<I, A>, AllocFailure> {
        let domain = blaze_int::idx(domain);
        let n = domain / CHUNK_BITS + usize::from(domain % CHUNK_BITS != 0);
        let erased = Erased::new(&alloc);
        let chunks = with alloc = erased.handle() { Vec::try_from_elem(word, n) }?;
        Ok(ChunkedBitSet { chunks, alloc, domain, _id: PhantomData })
    }

    /// The ids it can hold: `0..domain`.
    pub fn domain(&self) -> usize {
        self.domain
    }

    /// The bits of chunk `k`: [`CHUNK_BITS`], or fewer for the last.
    #[inline]
    fn bits(&self, k: usize) -> usize {
        (self.domain - k * CHUNK_BITS).min(CHUNK_BITS)
    }

    /// The chunk and the bit within it, if the domain contains this id.
    #[inline]
    #[track_caller]
    fn place(&self, id: I) -> Option<(usize, usize)> {
        let at = id.index();
        if at >= self.domain {
            return None;
        }
        Some((at / CHUNK_BITS, at % CHUNK_BITS))
    }

    #[inline]
    #[track_caller]
    pub fn contains(&self, id: I) -> bool {
        let Some((k, bit)) = self.place(id) else { return false };
        let Some(&slot) = self.chunks.get(k) else { return false };
        match chunk(slot) {
            Chunk::Zeros => false,
            Chunk::Ones => true,
            // SAFETY: a mixed chunk word points at a live block.
            Chunk::Mixed(block) => unsafe { &(*block).words }.get(bit / 64).is_some_and(|&word| word >> (bit % 64) & 1 != 0),
        }
    }

    /// Install a fresh block. The caller retains ownership of any displaced block.
    fn install(&mut self, k: usize, words: [u64; WORDS], count: u32) -> Result<*mut Block<A>, AllocFailure> {
        let fresh = new_block(&self.alloc, words, count)?;
        let Some(slot) = self.chunks.get_mut(k) else {
            // SAFETY: the new block was never published and has one reference.
            unsafe { release(fresh) };
            return Err(overflow(type_name::<Self>(), k, 1));
        };
        *slot = fresh;
        Ok(fresh)
    }

    /// Chunk `k`'s block, unshared: copied first when another chunk word shares it. Refused
    /// with nothing changed.
    fn writable(&mut self, k: usize) -> Result<*mut Block<A>, AllocFailure> {
        let Some(Chunk::Mixed(block)) = self.chunks.get(k).copied().map(chunk) else {
            return Err(overflow(type_name::<Self>(), k, 1));
        };
        // SAFETY: this slot owns a live reference. Copy the fields before calling the
        // allocator, which may release other owners. No field borrow spans that call.
        let (refs, words, count) = unsafe { ((*block).refs.get(), (*block).words, (*block).count) };
        if refs == 1 || plant::on(Plant::ChunkWritesShared) {
            return Ok(block);
        }
        let copy = self.install(k, words, count)?;
        // SAFETY: this chunk word has given up its reference to the live block.
        unsafe { release(block) };
        Ok(copy)
    }

    /// Adds `id`; whether it was new. Refused with nothing changed when a block cannot be had.
    #[track_caller]
    pub fn try_insert(&mut self, id: I) -> Result<bool, AllocFailure> {
        let Some((k, bit)) = self.place(id) else { return Ok(false) };
        let bits = self.bits(k);
        let (word, mask) = (bit / 64, 1u64 << (bit % 64));
        let slot = self.chunks.get_mut(k).ok_or_else(|| overflow(type_name::<Self>(), k, 1))?;
        match chunk(*slot) {
            Chunk::Ones => Ok(false),
            Chunk::Zeros if bits == 1 => {
                *slot = ones();
                Ok(true)
            }
            Chunk::Zeros => {
                let mut words = [0u64; WORDS];
                *words.get_mut(word).ok_or_else(|| overflow(type_name::<Block<A>>(), word, 1))? = mask;
                self.install(k, words, 1)?;
                Ok(true)
            }
            Chunk::Mixed(block) => {
                // SAFETY: a mixed chunk word points at a live block.
                let words = unsafe { &(*block).words };
                if *words.get(word).ok_or_else(|| overflow(type_name::<Block<A>>(), word, 1))? & mask != 0 {
                    return Ok(false);
                }
                let block = self.writable(k)?;
                // SAFETY: writable returned a live block. No word borrow escapes (even
                // under the test plant), and the absent bit bounds count + 1 by bits.
                let count = unsafe {
                    let words = &mut (*block).words;
                    *words.get_mut(word).ok_or_else(|| overflow(type_name::<Block<A>>(), word, 1))? |= mask;
                    (*block).count += 1;
                    (*block).count
                };
                if blaze_int::idx(count) == bits {
                    *self.chunks.get_mut(k).ok_or_else(|| overflow(type_name::<Self>(), k, 1))? = ones();
                    // SAFETY: the chunk word gives up its block for the ones word.
                    unsafe { release(block) };
                }
                Ok(true)
            }
        }
    }

    /// Adds an in-domain id, returning false if outside the domain or already present.
    #[track_caller]
    pub fn insert(&mut self, id: I) -> bool {
        match self.try_insert(id) {
            Ok(new) => new,
            Err(failure) => fail(failure),
        }
    }

    /// Takes `id` out; whether it was in. Refused with nothing changed when a block cannot be
    /// had (taking one id out of an all-ones chunk makes it mixed).
    #[track_caller]
    pub fn try_remove(&mut self, id: I) -> Result<bool, AllocFailure> {
        let Some((k, bit)) = self.place(id) else { return Ok(false) };
        let bits = self.bits(k);
        let (word, mask) = (bit / 64, 1u64 << (bit % 64));
        let slot = self.chunks.get_mut(k).ok_or_else(|| overflow(type_name::<Self>(), k, 1))?;
        match chunk(*slot) {
            Chunk::Zeros => Ok(false),
            Chunk::Ones if bits == 1 => {
                *slot = ptr::null_mut();
                Ok(true)
            }
            Chunk::Ones => {
                let mut words = full_words(bits);
                *words.get_mut(word).ok_or_else(|| overflow(type_name::<Block<A>>(), word, 1))? &= !mask;
                // `bits - 1` fits 32 bits: a chunk has at most 2,048.
                self.install(k, words, (bits - 1).truncate_to::<u32>())?;
                Ok(true)
            }
            Chunk::Mixed(block) => {
                // SAFETY: a mixed chunk word points at a live block.
                let words = unsafe { &(*block).words };
                if *words.get(word).ok_or_else(|| overflow(type_name::<Block<A>>(), word, 1))? & mask == 0 {
                    return Ok(false);
                }
                let block = self.writable(k)?;
                // SAFETY: writable returned a live block. No word borrow escapes (even
                // under the test plant), and the present bit proves count is positive.
                let count = unsafe {
                    let words = &mut (*block).words;
                    *words.get_mut(word).ok_or_else(|| overflow(type_name::<Block<A>>(), word, 1))? &= !mask;
                    (*block).count -= 1;
                    (*block).count
                };
                if count == 0 {
                    *self.chunks.get_mut(k).ok_or_else(|| overflow(type_name::<Self>(), k, 1))? = ptr::null_mut();
                    // SAFETY: the chunk word gives up its block for the zeros word.
                    unsafe { release(block) };
                }
                Ok(true)
            }
        }
    }

    /// [`ChunkedBitSet::try_remove`], panicking with the refusal.
    #[track_caller]
    pub fn remove(&mut self, id: I) -> bool {
        match self.try_remove(id) {
            Ok(was) => was,
            Err(failure) => fail(failure),
        }
    }

    /// Sets every chunk to `word`, giving up every block.
    fn fill(&mut self, word: *mut Block<A>) {
        for slot in self.chunks.iter_mut() {
            // Detach before releasing. The block's allocator can panic in Drop.
            if let Chunk::Mixed(block) = chunk(core::mem::replace(slot, word)) {
                // SAFETY: the chunk word gives up its live block.
                unsafe { release(block) };
            }
        }
    }

    /// Empties the set.
    pub fn clear(&mut self) {
        self.fill(ptr::null_mut());
    }

    /// Puts every id of the domain in.
    pub fn insert_all(&mut self) {
        self.fill(ones());
    }

    /// How many ids are in.
    pub fn count(&self) -> usize {
        let mut total = 0;
        for (k, &word) in self.chunks.iter().enumerate() {
            total += match chunk(word) {
                Chunk::Zeros => 0,
                Chunk::Ones => self.bits(k),
                // SAFETY: a mixed chunk word points at a live block.
                Chunk::Mixed(block) => blaze_int::idx(unsafe { (*block).count }),
            };
        }
        total
    }

    pub fn is_empty(&self) -> bool {
        self.chunks.iter().all(|word| word.is_null())
    }

    /// How many chunks are mixed, each a block (for a cost check).
    pub fn mixed_chunks(&self) -> usize {
        self.chunks.iter().filter(|&&word| matches!(chunk(word), Chunk::Mixed(_))).count()
    }

    /// The ids in, ascending.
    pub fn iter(&self) -> impl Iterator<Item = I> + '_ {
        self.chunks.iter().enumerate().flat_map(move |(k, &word)| {
            let base = k * CHUNK_BITS;
            let (range, mixed) = match chunk(word) {
                Chunk::Zeros => (0..0, None),
                Chunk::Ones => (base..base + self.bits(k), None),
                Chunk::Mixed(block) => (0..0, Some(block)),
            };
            let ones = range.map(|at| I::from_u32(at.truncate_to::<u32>()));
            let mixed = mixed.into_iter().flat_map(move |block| {
                (0..WORDS).map_while(move |w| {
                    // SAFETY: &self keeps this block live. Copy each word before yielding
                    // so even the shared-write test plant cannot invalidate a borrowed word.
                    let left = unsafe { &(*block).words }.get(w).copied()?;
                    Some((w, left))
                }).flat_map(move |(w, mut left)| {
                    core::iter::from_fn(move || {
                        if left == 0 {
                            return None;
                        }
                        let bit = blaze_int::idx(left.trailing_zeros());
                        left &= left - 1;
                        Some(I::from_u32((base + w * 64 + bit).truncate_to::<u32>()))
                    })
                })
            });
            ones.chain(mixed)
        })
    }

    /// Adds every id of `other`; whether any was new. Refused with nothing changed.
    #[track_caller]
    pub fn try_union(&mut self, other: &ChunkedBitSet<I, A>) -> Result<bool, AllocFailure> {
        self.combine(other, Op::Union)
    }

    /// Takes every id of `other` out; whether any was in. Refused with nothing changed.
    #[track_caller]
    pub fn try_subtract(&mut self, other: &ChunkedBitSet<I, A>) -> Result<bool, AllocFailure> {
        self.combine(other, Op::Subtract)
    }

    /// Keeps only the ids `other` has too; whether any went. Refused with nothing changed.
    #[track_caller]
    pub fn try_intersect(&mut self, other: &ChunkedBitSet<I, A>) -> Result<bool, AllocFailure> {
        self.combine(other, Op::Intersect)
    }

    /// [`ChunkedBitSet::try_union`], panicking with the refusal.
    #[track_caller]
    pub fn union(&mut self, other: &ChunkedBitSet<I, A>) -> bool {
        match self.try_union(other) {
            Ok(changed) => changed,
            Err(failure) => fail(failure),
        }
    }

    /// Different domains cannot share tail masks.
    /// The two passes of a combine: count the spare blocks it could need and make them, so
    /// nothing can be refused half way; then each chunk once.
    #[track_caller]
    fn combine(&mut self, other: &ChunkedBitSet<I, A>, op: Op) -> Result<bool, AllocFailure> {
        if self.domain != other.domain {
            return Ok(false);
        }
        let mut need = 0usize;
        for (&s, &o) in self.chunks.iter().zip(other.chunks.iter()) {
            need += usize::from(match (chunk(s), chunk(o)) {
                (Chunk::Ones, Chunk::Mixed(_)) => op == Op::Subtract,
                // SAFETY: the slot owns a reference throughout this single-threaded Cell read.
                (Chunk::Mixed(a), Chunk::Mixed(b)) => a != b && unsafe { (*a).refs.get() > 1 },
                (Chunk::Zeros, Chunk::Mixed(_))
                | (Chunk::Zeros | Chunk::Ones | Chunk::Mixed(_), Chunk::Zeros | Chunk::Ones) => false,
            });
        }
        let mut spares = Spares::try_new(&self.alloc, need)?;
        let mut changed = false;
        for (k, (slot, &o)) in self.chunks.iter_mut().zip(other.chunks.iter()).enumerate() {
            let s = *slot;
            let bits = other.bits(k);
            let next = match (op, chunk(s), chunk(o)) {
                // Decided by a uniform word.
                (Op::Union | Op::Subtract, Chunk::Zeros | Chunk::Ones | Chunk::Mixed(_), Chunk::Zeros)
                | (Op::Intersect, Chunk::Zeros | Chunk::Ones | Chunk::Mixed(_), Chunk::Ones)
                | (Op::Union, Chunk::Ones, Chunk::Mixed(_))
                | (Op::Subtract | Op::Intersect, Chunk::Zeros, Chunk::Mixed(_)) => s,
                (Op::Union, Chunk::Zeros | Chunk::Ones | Chunk::Mixed(_), Chunk::Ones) => ones(),
                (Op::Subtract, Chunk::Zeros | Chunk::Ones | Chunk::Mixed(_), Chunk::Ones)
                | (Op::Intersect, Chunk::Zeros | Chunk::Ones | Chunk::Mixed(_), Chunk::Zeros) => ptr::null_mut(),
                // Takes the other's block, shared.
                (Op::Union, Chunk::Zeros, Chunk::Mixed(b)) | (Op::Intersect, Chunk::Ones, Chunk::Mixed(b)) => {
                    // SAFETY: `b` is live; this chunk word takes a reference.
                    unsafe { share(b) }?;
                    b
                }
                // The complement of the other's block, in a spare.
                (Op::Subtract, Chunk::Ones, Chunk::Mixed(b)) => {
                    let full = full_words(bits);
                    let fresh = spares.take().ok_or_else(|| overflow(type_name::<Block<A>>(), need, 1))?;
                    // SAFETY: `b` is live; `fresh` is a spare, live and unshared.
                    unsafe {
                        let dst = &mut (*fresh).words;
                        for ((word, mask), &bits) in dst.iter_mut().zip(full).zip(&(*b).words) {
                            *word = mask & !bits;
                        }
                        // `bits` fits 32 bits: a chunk has at most 2,048.
                        (*fresh).count = bits.truncate_to::<u32>() - (*b).count;
                    }
                    fresh
                }
                (Op::Union | Op::Subtract | Op::Intersect, Chunk::Mixed(a), Chunk::Mixed(b)) if a == b => {
                    if op == Op::Subtract { ptr::null_mut() } else { s }
                }
                (Op::Union | Op::Subtract | Op::Intersect, Chunk::Mixed(a), Chunk::Mixed(b)) => {
                    let mut out = [0u64; WORDS];
                    // SAFETY: the slots keep both blocks live. No callbacks run while
                    // reading the arrays, and their borrows end before any in-place write.
                    let (aw, bw) = unsafe { (&(*a).words, &(*b).words) };
                    for ((word, &left), &right) in out.iter_mut().zip(aw).zip(bw) {
                        *word = match op {
                            Op::Union => left | right,
                            Op::Subtract => left & !right,
                            Op::Intersect => left & right,
                        };
                    }
                    if out == *aw {
                        s
                    } else {
                        let count = popcount(&out);
                        if count == 0 {
                            ptr::null_mut()
                        } else if blaze_int::idx(count) == bits {
                            ones()
                        // SAFETY: the slot owns a reference throughout this single-threaded Cell read.
                        } else if unsafe { (*a).refs.get() > 1 } {
                            let fresh = spares.take().ok_or_else(|| overflow(type_name::<Block<A>>(), need, 1))?;
                            // SAFETY: `fresh` is a spare, live and unshared.
                            unsafe {
                                (*fresh).words = out;
                                (*fresh).count = count;
                            }
                            fresh
                        } else {
                            // SAFETY: the slot is the sole owner and the array borrows
                            // above are dead. No callback can acquire a share before writing.
                            unsafe {
                                (*a).words = out;
                                (*a).count = count;
                            }
                            changed = true;
                            s
                        }
                    }
                }
            };
            if next != s {
                *slot = next;
                if let Chunk::Mixed(block) = chunk(s) {
                    // SAFETY: the chunk word gives up its live block for `next`.
                    unsafe { release(block) };
                }
                changed = true;
            }
        }
        Ok(changed)
    }

    /// A copy in a clone of the allocator, its mixed chunks shared; refused with nothing made.
    pub fn try_clone(&self) -> Result<ChunkedBitSet<I, A>, AllocFailure> {
        // Own the prefix immediately so a reference count overflow unwinds earlier shares.
        let mut copy = ChunkedBitSet {
            chunks: Vec::new(),
            alloc: self.alloc.clone(),
            domain: self.domain,
            _id: PhantomData,
        };
        let erased = Erased::new(&copy.alloc);
        with alloc = erased.handle() { copy.chunks.try_reserve_exact(self.chunks.len()) }?;
        for &word in self.chunks.iter() {
            if let Chunk::Mixed(block) = chunk(word) {
                // SAFETY: `block` is live; the copy's chunk word takes a reference.
                unsafe { share(block) }?;
            }
            with alloc = erased.handle() { copy.chunks.push(word) }
        }
        Ok(copy)
    }
}

impl<I: Id, A: AllocatorClone> Clone for ChunkedBitSet<I, A> {
    fn clone(&self) -> Self {
        match self.try_clone() {
            Ok(copy) => copy,
            Err(failure) => fail(failure),
        }
    }
}

impl<I: Id, A: AllocatorClone> PartialEq for ChunkedBitSet<I, A> {
    fn eq(&self, other: &Self) -> bool {
        self.domain == other.domain
            && self.chunks.iter().zip(other.chunks.iter()).all(|(&s, &o)| match (chunk(s), chunk(o)) {
                (Chunk::Zeros, Chunk::Zeros) | (Chunk::Ones, Chunk::Ones) => true,
                // SAFETY: mixed chunk words point at live blocks.
                (Chunk::Mixed(a), Chunk::Mixed(b)) => a == b || unsafe { (*a).words == (*b).words },
                (Chunk::Zeros, Chunk::Ones | Chunk::Mixed(_))
                | (Chunk::Ones, Chunk::Zeros | Chunk::Mixed(_))
                | (Chunk::Mixed(_), Chunk::Zeros | Chunk::Ones) => false,
            })
    }
}

impl<I: Id, A: AllocatorClone> Eq for ChunkedBitSet<I, A> {}

impl<I: Id, A: AllocatorClone> Drop for ChunkedBitSet<I, A> {
    fn drop(&mut self) {
        // The drain resumes on unwind and frees the pointer array after its last slot.
        let chunks = replace_linear(&mut self.chunks, Vec::new());
        chunks.drop_with_fn(&self.alloc, |word| {
            if let Chunk::Mixed(block) = chunk(word) {
                // SAFETY: consuming this slot gives up its one live block reference.
                unsafe { release(block) };
            }
        });
    }
}

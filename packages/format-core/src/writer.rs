//! Writing a buffer: [`Writer`], over a buffer in an allocator the caller names, made by
//! [`Writer::new`] from [`WriterOpts`]; [`Persist`], the one trait a kept value writes and reads
//! itself by; and [`AlignedIn`], owned bytes at the format's alignment, in the caller's allocator.
//!
//! Callers returning `blaze_own::Vec<u8, A>` use [`Own`]`<A>` as their [`WriterIn`].
//! [`AlignedIn`] uses a capability vector and owns the allocator for teardown. With the `alloc` feature an
//! allocator `A` itself also names `alloc`'s `Vec<u8, A>`, for the crates whose record buffers
//! are still `alloc`'s (blaze-surface's `RecordBytes`, blaze-run's events, blaze-expand's and
//! blaze-keyed's payload writers): the allocator is named there too, never defaulted. One writer,
//! one set of methods; the buffer type is a parameter of it, with no default (D170 C1).
//!
//! Nothing here allocates but the writer's own buffer, in the allocator its opts name, and
//! [`AlignedIn::copy_from`], in the allocator it is handed. The read side ([`Persist::read`],
//! [`read_verified`]) allocates nothing: a value is read in place, borrowing its buffer.
//!
//! The item under `alloc` that names `Global` ([`Aligned`]) exists only for callers not yet
//! ported; it is deprecated in its doc and names [`AlignedIn`] as what replaces it.
#![blaze::sans_io]

use core::alloc::Allocator;
use core::mem::{align_of, size_of};
use blaze_own::{Erased, cap::Vec};

// The `alloc` feature's two names, each once: the feature goes whole when its callers are ported
// (compiler/tools/dev/switches.txt).
#[cfg(feature = "alloc")]
use alloc::{alloc::Global, vec::Vec as AllocVec};

use crate::{ALIGN, HEADER_LEN, LEN_AT, MAGIC, ROOT_AT, Record, SchemaHash, raw};

/// Where a [`Writer`]'s buffer is allocated, which names the buffer: [`Own`]`<A>` for
/// `blaze_own::Vec<u8, A>`, or (with the `alloc` feature) an allocator `A` for `alloc`'s
/// `Vec<u8, A>`.
pub trait WriterIn: Sized {
    type Buffer: WriteBuffer<In = Self>;
    /// An empty buffer in this place. The initial capacity is a hint.
    fn buffer(self, capacity: usize) -> Self::Buffer;
}

/// A growable buffer of bytes a [`Writer`] appends to, and where it is allocated: the
/// operations a writer needs, each the collection's own.
pub trait WriteBuffer: Sized {
    type In: WriterIn<Buffer = Self>;
    fn len(&self) -> usize;
    fn clear(&mut self);
    /// Preserve the logical bytes, including on failure. On return, appending
    /// up to `additional` bytes by resize or extension needs no allocation.
    fn reserve(&mut self, additional: usize);
    fn extend_from_slice(&mut self, bytes: &[u8]);
    /// Makes the length `len`, new bytes `fill`.
    fn resize(&mut self, len: usize, fill: u8);
    fn as_mut_slice(&mut self) -> &mut [u8];
}

/// A writer's buffer in blaze's own collection, `blaze_own::Vec<u8, A>`, allocated in `A`.
#[derive(Clone, Copy, Debug)]
pub struct Own<A>(pub A);

impl<A: Allocator> WriterIn for Own<A> {
    type Buffer = blaze_own::Vec<u8, A>;
    fn buffer(self, capacity: usize) -> blaze_own::Vec<u8, A> {
        blaze_own::Vec::with_capacity_in(capacity.min(MAX_INITIAL_CAPACITY), self.0)
    }
}

impl<A: Allocator> WriteBuffer for blaze_own::Vec<u8, A> {
    type In = Own<A>;
    fn len(&self) -> usize {
        blaze_own::Vec::len(self)
    }
    fn clear(&mut self) {
        blaze_own::Vec::clear(self);
    }
    fn reserve(&mut self, additional: usize) {
        blaze_own::Vec::reserve(self, additional);
    }
    fn extend_from_slice(&mut self, bytes: &[u8]) {
        blaze_own::Vec::extend_from_slice(self, bytes);
    }
    fn resize(&mut self, len: usize, fill: u8) {
        blaze_own::Vec::resize(self, len, fill);
    }
    fn as_mut_slice(&mut self) -> &mut [u8] {
        blaze_own::Vec::as_mut_slice(self)
    }
}

/// `alloc`'s `Vec<u8, A>` as a buffer, in the allocator `A` the caller names: kept until the
/// crates the module's comment names hold their record buffers in `blaze_own::Vec`, then
/// deleted with the `alloc` feature.
#[cfg(feature = "alloc")]
impl<A: Allocator> WriterIn for A {
    type Buffer = AllocVec<u8, A>;
    fn buffer(self, capacity: usize) -> AllocVec<u8, A> {
        AllocVec::with_capacity_in(capacity.min(MAX_INITIAL_CAPACITY), self)
    }
}

#[cfg(feature = "alloc")]
impl<A: Allocator> WriteBuffer for AllocVec<u8, A> {
    type In = A;
    fn len(&self) -> usize {
        AllocVec::len(self)
    }
    fn clear(&mut self) {
        AllocVec::clear(self);
    }
    fn reserve(&mut self, additional: usize) {
        AllocVec::reserve(self, additional);
    }
    fn extend_from_slice(&mut self, bytes: &[u8]) {
        AllocVec::extend_from_slice(self, bytes);
    }
    fn resize(&mut self, len: usize, fill: u8) {
        AllocVec::resize(self, len, fill);
    }
    fn as_mut_slice(&mut self) -> &mut [u8] {
        AllocVec::as_mut_slice(self)
    }
}

/// Appends records to one buffer, aligned, and gives each a place for the [`Rel`]s of others.
/// Padding between records is zeros, so equal values written in the same order are equal bytes,
/// whatever allocator the buffer is in. The buffer is in `P` ([`WriterIn`]), which every writer
/// names: there is no default.
///
/// [`Rel`]: crate::Rel
pub struct Writer<P: WriterIn> {
    pub bytes: P::Buffer,
}

#[cfg(feature = "alloc")]
#[cfg(all(target_pointer_width = "64", not(mblaze)))]
const _: () = assert!(size_of::<Writer<Global>>() == 24);

/// The room a writer's buffer is made with when its opts say `capacity: None`: what every writer
/// was made with before the opts existed. It changes no byte written, only when the buffer grows.
pub const WRITER_CAPACITY: usize = 4096;

// Capacity estimates can originate in wire lengths. Larger buffers grow as bytes arrive.
const MAX_INITIAL_CAPACITY: usize = 1024 * 1024;

/// What a [`Writer`] is made from ([`Writer::new`], rule 83 options-struct): every field is
/// written at every use, `Writer::new(WriterOpts { schema, alloc: Own(frame), capacity: None })`.
///
/// A call's named arguments: write it as a literal in the call that takes it (rule 83).
#[blaze::args]
#[derive(Clone, Copy, Debug)]
pub struct WriterOpts<P> {
    /// The schema the buffer's header names: its root record's type's (or the [`Persist`]
    /// type's). It is the schema part of the record's key (D162): the store files a buffer under
    /// `Key::of(schema, producer, inputs)` with this same value.
    pub schema: SchemaHash,
    /// Where the buffer is allocated ([`WriterIn`]): `Own(alloc)` for `blaze_own::Vec<u8, A>`.
    pub alloc: P,
    /// Initial capacity hint, clamped between the header size and 1 MiB. Defaults to
    /// [`WRITER_CAPACITY`]. It changes no byte written.
    pub capacity: Option<usize>,
}

pub(crate) fn padded_len(at: usize, multiple: usize) -> Option<usize> {
    match at.checked_rem(multiple)? {
        0 => Some(at),
        rem => at.checked_add(multiple - rem),
    }
}

/// The padding and payload together fit one addressable byte slice.
struct CheckedAppend {
    at: usize,
    additional: usize,
}

impl CheckedAppend {
    fn new(len: usize, align: usize, payload: usize) -> Option<Self> {
        if align > ALIGN {
            return None;
        }
        let at = padded_len(len, align)?;
        let end = at.checked_add(payload)?;
        if isize::try_from(end).is_err() {
            return None;
        }
        Some(Self { at, additional: end - len })
    }
}

impl<P: WriterIn> Writer<P> {
    /// The writer `opts` describe: its buffer in `opts.alloc`, its header naming `opts.schema`.
    /// [`Writer::finish`] hands back a `P::Buffer`.
    pub fn new(opts: WriterOpts<P>) -> Writer<P> {
        let capacity = opts.capacity.unwrap_or(WRITER_CAPACITY).clamp(HEADER_LEN, MAX_INITIAL_CAPACITY);
        Writer::with_buffer(opts.schema, opts.alloc.buffer(capacity))
    }

    /// A writer over `bytes`, a buffer [`Writer::finish`] handed back, cleared and keeping its
    /// capacity: a caller that writes many values hands each finished buffer back, and once it
    /// has grown a write allocates nothing. The buffer's type names the writer's `P`, and its
    /// allocator is the one it was made in. A conversion of that buffer, not a second way to make
    /// a writer from nothing.
    pub fn with_buffer<B>(schema: SchemaHash, mut bytes: B) -> Writer<P>
    where
        B: WriteBuffer<In = P>,
        P: WriterIn<Buffer = B>,
    {
        bytes.clear();
        bytes.reserve(HEADER_LEN);
        bytes.extend_from_slice(&MAGIC);
        bytes.extend_from_slice(&schema.0.0);
        bytes.resize(HEADER_LEN, 0);
        debug_assert_eq!(bytes.len(), HEADER_LEN);
        Writer { bytes }
    }

    /// Where the next `T` pushed will be, from the buffer's start: what a record's [`Rel`]s
    /// and [`Slice`]s are made from before it is pushed. An unsupported alignment yields
    /// `u64::MAX`, outside the range of any buffer.
    ///
    /// [`Rel`]: crate::Rel
    /// [`Slice`]: crate::Slice
    pub fn next<T: Record>(&self) -> u64 {
        CheckedAppend::new(self.bytes.len(), align_of::<T>(), 0)
            .map(|plan| crate::derive_record::usize_to_u64(plan.at))
            .unwrap_or(u64::MAX)
    }

    /// Pads with zeros to a multiple of `align`, at most [`ALIGN`], and says where that is.
    /// Returns `u64::MAX` without writing for zero or unsupported alignment.
    pub fn pad(&mut self, align: usize) -> u64 {
        self.append(align, &[])
    }

    fn append(&mut self, align: usize, payload: &[u8]) -> u64 {
        let Some(plan) = CheckedAppend::new(self.bytes.len(), align, payload.len()) else {
            return u64::MAX;
        };
        // Reserve before publishing even the padding, including the byte
        // that gives a standalone zero-sized record a distinct position.
        self.bytes.reserve(plan.additional);
        self.bytes.resize(plan.at, 0);
        self.bytes.extend_from_slice(payload);
        crate::derive_record::usize_to_u64(plan.at)
    }

    /// Where `value` was written, from the buffer's start.
    pub fn push<T: Record>(&mut self, value: &T) -> u64 {
        let bytes = raw::bytes_of(core::slice::from_ref(value));
        if size_of::<T>() == 0 {
            // A standalone record needs a position before the end for finish() and
            // strictly before the next Rel field, where offset zero means NONE.
            return self.append(align_of::<T>(), &[0]);
        }
        self.append(align_of::<T>(), bytes)
    }

    pub fn push_slice<T: Record>(&mut self, values: &[T]) -> u64 {
        self.append(align_of::<T>(), raw::bytes_of(values))
    }

    /// Where `bytes` were written, at a multiple of [`ALIGN`]: a buffer of this format held
    /// inside another (a record's payload) is then opened where it is, with no copy, since
    /// [`crate::open`] takes only a buffer aligned to [`ALIGN`].
    pub fn push_buffer(&mut self, bytes: &[u8]) -> u64 {
        self.append(ALIGN, bytes)
    }

    /// Where `text` was written, for a [`crate::Str`] of `text.len()` bytes.
    pub fn push_str(&mut self, text: &str) -> u64 {
        self.push_slice(text.as_bytes())
    }

    /// The buffer, with `root` as its root record. An invalid root yields an empty buffer
    /// so even a root inside the final alignment padding cannot pass header validation.
    pub fn finish(mut self, root: u64) -> P::Buffer {
        if root < crate::derive_record::usize_to_u64(HEADER_LEN)
            || root >= crate::derive_record::usize_to_u64(self.bytes.len())
        {
            self.bytes.clear();
            return self.bytes;
        }
        let len = self.pad(ALIGN);
        if len == u64::MAX {
            self.bytes.clear();
            return self.bytes;
        }
        let Some(fields) = self.bytes.as_mut_slice().get_mut(LEN_AT..HEADER_LEN) else {
            self.bytes.clear();
            return self.bytes;
        };
        let (length, offset) = fields.split_at_mut(ROOT_AT - LEN_AT);
        length.copy_from_slice(&len.to_le_bytes());
        offset.copy_from_slice(&root.to_le_bytes());
        self.bytes
    }
}

/// A value a query returns, or the store keeps: written once, read in place. The one generic
/// persistence trait: a value writes itself into a writer the caller made, in the caller's
/// allocator, and reads itself from bytes it borrows, allocating nothing.
pub trait Persist: Send + Sync + 'static {
    /// The schema of the value's buffer: what its writer's [`WriterOpts::schema`] is, and the
    /// schema part of its key (D162).
    const SCHEMA: SchemaHash;
    /// The value as read from a buffer, borrowing it.
    type Ref<'a>: Copy;
    /// Writes the value into `out`, a writer of [`Persist::SCHEMA`] whose buffer is wherever
    /// its maker put it, returning where its root is. The same bytes whatever `P` is.
    fn write<P: WriterIn>(&self, out: &mut Writer<P>) -> u64;
    /// The value in `buffer`, checked as [`crate::open_as`] checks, read in place. Bytes this
    /// process did not write are read through [`read_verified`], so a `read` may rely on the
    /// buffer being one some blaze wrote whole.
    fn read(buffer: &[u8]) -> Result<Self::Ref<'_>, crate::FormatError>;
}

/// [`Persist::read`] of bytes from outside this process, after checking they are the buffer
/// `key` names. Allocates nothing.
pub fn read_verified<P: Persist>(
    buffer: &[u8],
    key: blaze_ids::ContentId,
) -> Result<P::Ref<'_>, crate::FormatError> {
    crate::verify(buffer, key)?;
    P::read(buffer)
}

/// `value` as a buffer of its own, in `alloc` ([`WriterIn`]: `Own(alloc)` for a
/// `blaze_own::Vec<u8, A>`).
pub fn to_bytes<T: Persist, P: WriterIn>(value: &T, alloc: P) -> P::Buffer {
    let mut out = Writer::new(WriterOpts { schema: T::SCHEMA, alloc, capacity: None });
    let root = value.write(&mut out);
    out.finish(root)
}

#[derive(Clone, Copy)]
#[repr(C, align(16))]
pub(crate) struct Block([u8; ALIGN]);

const _: () = assert!(size_of::<Block>() == ALIGN && align_of::<Block>() == ALIGN);

/// Owned bytes at an address aligned to [`ALIGN`], in the allocator `A` the caller names: what a
/// buffer is read from when it is not mmapped (a `Vec<u8>` is aligned to 1). Copying into one is
/// the one allocation a reader of unaligned bytes makes; mapped or aligned bytes are read where
/// they are. Once the last [`Aligned`] is ported this is renamed `Aligned`.
pub struct AlignedIn<A: Allocator> {
    blocks: Vec<Block>,
    // The last block may contain padding beyond the logical byte length.
    len: usize,
    alloc: A,
}

#[cfg(feature = "alloc")]
#[cfg(all(target_pointer_width = "64", not(mblaze)))]
const _: () = assert!(size_of::<AlignedIn<Global>>() == 32);

impl<A: Allocator> AlignedIn<A> {
    /// `bytes`, copied into blocks of [`ALIGN`] bytes in `alloc`, the last one's tail zeros.
    /// Returns the block layout overflow or allocator refusal without publishing a partial copy.
    pub fn try_copy_from(bytes: &[u8], alloc: A) -> Result<Self, blaze_own::AllocFailure> {
        let erased = Erased::new(&alloc);
        let blocks = with alloc = erased.handle() { raw::try_copy_into_blocks(bytes)? };
        Ok(AlignedIn { blocks, alloc, len: bytes.len() })
    }

    /// Copies through the allocator's infallible collection API. Use [`Self::try_copy_from`]
    /// when allocation failure needs to be returned to the caller.
    pub fn copy_from(bytes: &[u8], alloc: A) -> AlignedIn<A> {
        let erased = Erased::new(&alloc);
        let blocks = with alloc = erased.handle() { raw::copy_into_blocks(bytes) };
        AlignedIn { blocks, alloc, len: bytes.len() }
    }
}

impl<A: Allocator + Clone> Clone for AlignedIn<A> {
    fn clone(&self) -> Self {
        Self::copy_from(self, self.alloc.clone())
    }
}

impl<A: Allocator> Drop for AlignedIn<A> {
    #[blaze::consumes]
    fn drop(&mut self) {
        // Erased forwards to the same owned allocator used at construction.
        let erased = Erased::new(&self.alloc);
        with alloc = erased.handle() { self.blocks.clear_and_free() }
    }
}

impl<A: Allocator> core::ops::Deref for AlignedIn<A> {
    type Target = [u8];

    fn deref(&self) -> &[u8] {
        raw::blocks_bytes(&self.blocks, self.len)
    }
}

impl<A: Allocator> core::fmt::Debug for AlignedIn<A> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("AlignedIn").field("len", &self.len).finish()
    }
}

/// DEPRECATED: [`AlignedIn`] on the global heap, for the callers that held one before the
/// allocator was named (D170 C1): left in blaze-expand (src/failed.rs and its tests) and
/// blaze-surface (src/testing.rs and its tests), each moved to [`AlignedIn::copy_from`] with its
/// own allocator by its crate's conversion (compiler/tools/dev/switches.txt). No new caller may use it.
#[cfg(feature = "alloc")]
#[derive(Clone)]
pub struct Aligned(AlignedIn<Global>);

#[cfg(feature = "alloc")]
impl Aligned {
    /// DEPRECATED: [`AlignedIn::copy_from`] with the caller's allocator replaces it.
    pub fn copy_from(bytes: &[u8]) -> Aligned {
        Aligned(AlignedIn::copy_from(bytes, Global))
    }
}

#[cfg(feature = "alloc")]
impl core::ops::Deref for Aligned {
    type Target = [u8];

    fn deref(&self) -> &[u8] {
        &self.0
    }
}

#[cfg(feature = "alloc")]
impl core::fmt::Debug for Aligned {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("Aligned").field("len", &self.0.len).finish()
    }
}

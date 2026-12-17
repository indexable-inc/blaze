//! Key encoding: the one way new code feeds a key digest (class 4, "a key that conflates two
//! inputs"; docs/plan/design/key-parts.md is the spec and its table the contract, pinned by
//! the golden-byte tests below).
//!
//! - [`KeyWriter`]: a digest under one [`Domain`], written field by field
//!   (`KeyWriter::new(&D).field(F, &part).finish()`). There is no method that takes raw bytes;
//!   [`KeyWriter::raw_bytes_for`] is the one escape, for a [`Legacy`] encoder named in this file,
//!   and the `raw-key-bytes` ratchet counts its callers.
//! - [`KeyPart`]: a value with one self-delimiting encoding: a tag byte that names its form, then
//!   a fixed-width body, or a length and the bytes. Implemented for the fixed-width integers,
//!   `bool`, `char`, `str` and `[u8]`, the ids of this crate, tuples, [`Seq`], `Option`,
//!   [`Read`], [`Ordinal`] and `blaze_roots::RelPath` (with feature `roots`). Deliberately NOT for `Result` (an error
//!   is a [`Read::Refused`] with its own tag, never "no answer"), `f32`/`f64` (only
//!   [`F32Bits`]/[`F64Bits`], which say they are the bits), `usize`/`isize` (their width is the
//!   machine's: widen to `u64`), paths and `OsStr` (a machine's spelling: a `RelPath` is
//!   workspace-relative), pointers and references to them, `Instant` and `SystemTime`, and
//!   [`crate::Idx`] (a run's arrival order).
//! - [`Read`]: an answer as a key holds it: [`Read::Have`] a value, [`Read::Absent`] (the world
//!   says there is none) or [`Read::Refused`] with the refusal's own tag. The three were one
//!   digest in three places before 28ea1c9b2e.
//! - [`Ordinal`]: an index field as a typed id whose `u32::MAX` is unrepresentable, so no index
//!   field can carry a sentinel (`Option<Ordinal<K>>` says "none").
//! - [`Tape`]: the bytes a [`KeyWriter`] would feed, into the caller's buffer, for golden tests.
//!
//! The digest is BLAKE3 `derive_key(domain name, encoding)`: equal to
//! [`crate::ContentId::of_domain`] of the tape's bytes.

use core::marker::PhantomData;
use core::num::NonZeroU32;

use blaze_int::Int;
#[cfg(feature = "roots")]
use blaze_roots::RelPath;

use crate::producer::{Producer, ProducerId};
use crate::{ContentId, Domain, Fingerprint, b3, hashed};

/// Every form's tag byte (the spec's table, in the same order). A tag is never reused.
mod tag {
    pub(super) const BOOL: u8 = 0x01;
    pub(super) const U8: u8 = 0x02;
    pub(super) const U16: u8 = 0x03;
    pub(super) const U32: u8 = 0x04;
    pub(super) const U64: u8 = 0x05;
    pub(super) const U128: u8 = 0x06;
    pub(super) const I8: u8 = 0x07;
    pub(super) const I16: u8 = 0x08;
    pub(super) const I32: u8 = 0x09;
    pub(super) const I64: u8 = 0x0A;
    pub(super) const I128: u8 = 0x0B;
    pub(super) const CHAR: u8 = 0x0C;
    pub(super) const F32_BITS: u8 = 0x0D;
    pub(super) const F64_BITS: u8 = 0x0E;
    pub(super) const BYTES: u8 = 0x10;
    pub(super) const STR: u8 = 0x11;
    pub(super) const REL_PATH: u8 = 0x14;
    pub(super) const CONTENT_ID: u8 = 0x20;
    pub(super) const FINGERPRINT: u8 = 0x21;
    pub(super) const KINDED: u8 = 0x22;
    pub(super) const PRODUCER: u8 = 0x23;
    pub(super) const ORDINAL: u8 = 0x24;
    pub(super) const NONE: u8 = 0x30;
    pub(super) const SOME: u8 = 0x31;
    pub(super) const HAVE: u8 = 0x38;
    pub(super) const ABSENT: u8 = 0x39;
    pub(super) const REFUSED: u8 = 0x3A;
    pub(super) const TUPLE: u8 = 0x40;
    pub(super) const SEQ: u8 = 0x41;
    pub(super) const VARIANT: u8 = 0x50;

    /// Every tag, for the distinctness test.
    #[cfg(test)]
    pub(super) const ALL: [u8; 30] = [
        BOOL, U8, U16, U32, U64, U128, I8, I16, I32, I64, I128, CHAR, F32_BITS, F64_BITS, BYTES, STR, REL_PATH,
        CONTENT_ID, FINGERPRINT, KINDED, PRODUCER, ORDINAL, NONE, SOME, HAVE, ABSENT, REFUSED, TUPLE, SEQ, VARIANT,
    ];
}

/// A value with one self-delimiting encoding (the module doc lists the forms): two values of one
/// type encode alike only when they are equal, and no encoding is a prefix of another's, so a
/// sequence of parts decodes one way.
pub trait KeyPart {
    fn put(&self, w: &mut PartWriter<'_>);
}

/// Where a part's bytes go: a hasher, or a golden test's buffer.
enum Feed<'w> {
    Hash(&'w mut b3::Hasher),
    Tape { buf: &'w mut [u8], at: &'w mut Result<usize, TapeFull> },
}

/// What a [`KeyPart`] writes into: other parts only, through the typed methods. No method takes
/// raw bytes.
pub struct PartWriter<'w> {
    feed: Feed<'w>,
}

impl PartWriter<'_> {
    /// One part.
    pub fn part<P: KeyPart + ?Sized>(&mut self, part: &P) -> &mut Self {
        part.put(self);
        self
    }

    /// Variant `n` of an enum and its payload (`&()` for a unit variant): `0x50`, `n` as u16 LE,
    /// the payload's part.
    pub fn variant<P: KeyPart + ?Sized>(&mut self, n: u16, payload: &P) -> &mut Self {
        let [lo, hi] = n.to_le_bytes();
        self.feed(&[tag::VARIANT, lo, hi]);
        payload.put(self);
        self
    }

    /// A newtype's value under its kind ([`kinds`]): `0x22`, the kind as u16 LE, the payload's
    /// part. What an id or key newtype of another crate writes (`ItemKey`, `InstanceKey`), so a
    /// field that changes which id it holds changes its bytes.
    pub fn kinded<P: KeyPart + ?Sized>(&mut self, kind: KindTag, payload: &P) -> &mut Self {
        let [lo, hi] = kind.0.to_le_bytes();
        self.feed(&[tag::KINDED, lo, hi]);
        payload.put(self);
        self
    }

    /// `Some` of a value written by `f`, which writes exactly one part: `0x31`, then it. For a
    /// value whose walk can stop (a type by its structure); a plain value is `Some(x)`'s part.
    pub fn some_with<E>(&mut self, f: impl FnOnce(&mut Self) -> Result<(), E>) -> Result<&mut Self, E> {
        self.feed(&[tag::SOME]);
        f(self)?;
        Ok(self)
    }

    /// [`Read::Have`] of a value written by `f`, which writes exactly one part: `0x38`, then it.
    pub fn have_with<E>(&mut self, f: impl FnOnce(&mut Self) -> Result<(), E>) -> Result<&mut Self, E> {
        self.feed(&[tag::HAVE]);
        f(self)?;
        Ok(self)
    }

    /// A [`Seq`] of `items`, each written by `f` as exactly one part: `0x41`, the count as u64
    /// LE, then each.
    pub fn seq_with<T, E>(&mut self, items: &[T], mut f: impl FnMut(&mut Self, &T) -> Result<(), E>) -> Result<&mut Self, E> {
        self.seq_head(items.len());
        for item in items {
            f(self, item)?;
        }
        Ok(self)
    }

    fn seq_head(&mut self, count: usize) {
        self.scalar(tag::SEQ, count.widen_to::<u64>().to_le_bytes());
    }

    /// A tag and a fixed-width little-endian body of at most 16 bytes, fed as one write.
    fn scalar<const N: usize>(&mut self, tag: u8, body: [u8; N]) {
        // The widest body is a u128's: the split below is in bounds for every `N` that builds.
        struct Width<const SIZE: usize>;
        impl<const SIZE: usize> Width<SIZE> {
            const CHECK: () = assert!(SIZE <= 16);
        }
        let () = Width::<N>::CHECK;
        let mut b = [0u8; 17];
        let [kind, payload @ ..] = &mut b;
        *kind = tag;
        payload.split_at_mut(N).0.copy_from_slice(&body);
        let (written, _) = b.split_at(1 + N);
        self.feed(written);
    }

    /// A tag, the length as u64 LE, the bytes: one write when it fits a block.
    fn framed(&mut self, tag: u8, bytes: &[u8]) {
        let mut b = [0u8; 64];
        let [kind, payload @ ..] = &mut b;
        *kind = tag;
        payload.split_at_mut(8).0.copy_from_slice(&bytes.len().widen_to::<u64>().to_le_bytes());
        let total = 9 + bytes.len();
        match b.get_mut(9..total) {
            Some(room) => {
                room.copy_from_slice(bytes);
                // In bounds: `9..total` was.
                let (written, _) = b.split_at(total);
                self.feed(written);
            }
            None => {
                self.feed(b.split_at(9).0);
                self.feed(bytes);
            }
        }
    }

    /// A tag and a 32-byte id.
    fn id32(&mut self, tag: u8, id: &[u8; 32]) {
        let mut b = [0u8; 33];
        let [kind, body @ ..] = &mut b;
        *kind = tag;
        *body = *id;
        self.feed(&b);
    }

    fn feed(&mut self, bytes: &[u8]) {
        match &mut self.feed {
            Feed::Hash(hasher) => {
                hashed(bytes.len(), 0);
                hasher.update(bytes);
            }
            Feed::Tape { buf, at } => {
                if let Ok(start) = **at {
                    let room = start.checked_add(bytes.len()).and_then(|end| buf.get_mut(start..end));
                    **at = match room {
                        Some(room) => {
                            room.copy_from_slice(bytes);
                            Ok(start + bytes.len())
                        }
                        None => Err(TapeFull),
                    };
                }
            }
        }
    }
}

/// A field's id in its key: written as u16 LE before the field's part. A key's fields are
/// written in ascending id order, each once (the spec's rule; a key's golden test pins it).
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct Field(u16);

impl Field {
    pub const fn new(id: u16) -> Field {
        Field(id)
    }
}

/// A digest under one domain, fed by fields only.
pub struct KeyWriter {
    hasher: b3::Hasher,
    // Set before writing the header. A stopped or unwound walk must never publish a prefix.
    pending: Option<Field>,
}

impl KeyWriter {
    pub fn new(domain: &'static Domain) -> KeyWriter {
        KeyWriter { hasher: b3::Hasher::new_from_context_key(domain.key()), pending: None }
    }

    /// Field `field`, holding `part`.
    pub fn field<P: KeyPart + ?Sized>(&mut self, field: Field, part: &P) -> &mut KeyWriter {
        let mut w = self.start(field);
        part.put(&mut w);
        self.pending = None;
        self
    }

    /// Field `field`, holding one part that `f` writes: for a value whose walk can stop (a type
    /// by its structure), the stop returned and the key left unfinished. Discard the writer
    /// on error. Further fields and `finish` panic because the hash may contain a partial part.
    pub fn field_with<E>(&mut self, field: Field, f: impl FnOnce(&mut PartWriter<'_>) -> Result<(), E>) -> Result<&mut KeyWriter, E> {
        let mut w = self.start(field);
        f(&mut w)?;
        self.pending = None;
        Ok(self)
    }

    fn start(&mut self, field: Field) -> PartWriter<'_> {
        if let Some(Field(id)) = self.pending {
            panic!("cannot extend a key with unfinished field {id}");
        }
        self.pending = Some(field);
        let mut w = PartWriter { feed: Feed::Hash(&mut self.hasher) };
        w.feed(&field.0.to_le_bytes());
        w
    }

    pub fn finish(&self) -> ContentId {
        if let Some(Field(id)) = self.pending {
            panic!("cannot finish a key with unfinished field {id}");
        }
        hashed(0, 1);
        ContentId(self.hasher.finalize())
    }

    /// The one raw escape: bytes fed as they are, for `legacy`, an encoder whose bytes are
    /// persisted in keys that must not move. A [`LegacyBytes`] takes no part and a [`KeyWriter`]
    /// no bytes, so the two never mix; the `raw-key-bytes` ratchet counts each caller.
    pub fn raw_bytes_for(domain: &'static Domain, legacy: Legacy) -> LegacyBytes {
        LegacyBytes { hasher: b3::Hasher::new_from_context_key(domain.key()), legacy }
    }
}

/// The encoders allowed to feed raw bytes ([`KeyWriter::raw_bytes_for`]), each until it is
/// ported. A new one is a decision row, never a quiet addition.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Legacy {
    /// blaze-keyed `KeyHasher::of`: a kind's tag and version, LE, before its parts
    /// (crates/blaze-keyed/src/kind.rs), whose keys are every keyed record's.
    KeyedKindHeader,
}

impl Legacy {
    pub const ALL: [Legacy; 1] = [Legacy::KeyedKindHeader];

    pub const fn name(self) -> &'static str {
        match self {
            Legacy::KeyedKindHeader => "blaze-keyed KeyHasher kind header",
        }
    }
}

/// A legacy encoder's raw digest ([`KeyWriter::raw_bytes_for`]).
pub struct LegacyBytes {
    hasher: b3::Hasher,
    legacy: Legacy,
}

impl LegacyBytes {
    pub fn bytes(&mut self, bytes: &[u8]) -> &mut LegacyBytes {
        hashed(bytes.len(), 0);
        self.hasher.update(bytes);
        self
    }

    /// Which encoder this is.
    pub fn legacy(&self) -> Legacy {
        self.legacy
    }

    pub fn finish(&self) -> ContentId {
        hashed(0, 1);
        ContentId(self.hasher.finalize())
    }
}

/// The bytes a [`KeyWriter`] would feed, written into the caller's buffer: what a golden test
/// pins. Its bytes under a domain digest as the writer's ([`crate::ContentId::of_domain`]).
pub struct Tape<'b> {
    buf: &'b mut [u8],
    at: Result<usize, TapeFull>,
}

/// A [`Tape`]'s buffer was too small for what was written.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct TapeFull;

impl<'b> Tape<'b> {
    pub fn new(buf: &'b mut [u8]) -> Tape<'b> {
        Tape { buf, at: Ok(0) }
    }

    /// [`KeyWriter::field`] onto the tape.
    pub fn field<P: KeyPart + ?Sized>(&mut self, field: Field, part: &P) -> &mut Tape<'b> {
        let mut w = PartWriter { feed: Feed::Tape { buf: &mut *self.buf, at: &mut self.at } };
        w.feed(&field.0.to_le_bytes());
        part.put(&mut w);
        self
    }

    /// One part with no field id before it: what a part's own golden bytes are.
    pub fn part<P: KeyPart + ?Sized>(&mut self, part: &P) -> &mut Tape<'b> {
        let mut w = PartWriter { feed: Feed::Tape { buf: &mut *self.buf, at: &mut self.at } };
        part.put(&mut w);
        self
    }

    pub fn bytes(&self) -> Result<&[u8], TapeFull> {
        match self.at {
            Ok(len) => self.buf.get(..len).ok_or(TapeFull),
            Err(full) => Err(full),
        }
    }
}

/// An id or key newtype's kind ([`PartWriter::kinded`], [`Ordinal`]): made only in [`kinds`],
/// the one table, so no two kinds share a tag.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct KindTag(u16);

/// The kinds, one tag each. A tag is never reused; a new kind takes the next number.
pub mod kinds {
    use super::KindTag;

    /// blaze-id `ItemKey`: an item's content id.
    pub const ITEM_KEY: KindTag = KindTag(1);
    /// blaze-typeck `ItemKey`: the front end's 128-bit item key.
    pub const TYPECK_ITEM: KindTag = KindTag(2);
    /// blaze-typeck `Name`: an interned name's 64-bit key.
    pub const TYPECK_NAME: KindTag = KindTag(3);
    /// blaze-build `InstanceKey`.
    pub const INSTANCE_KEY: KindTag = KindTag(4);
    /// blaze-build `VtableKey`.
    pub const VTABLE_KEY: KindTag = KindTag(5);
    /// An expression's index in its owner's body (`ExprId`).
    pub const EXPR: KindTag = KindTag(6);
    /// A variant's index in its ADT.
    pub const VARIANT: KindTag = KindTag(7);
    /// A closure's or coroutine's ordinal in its owner.
    pub const BODY_ORDINAL: KindTag = KindTag(8);

    /// Every kind, for the distinctness test.
    pub const ALL: [KindTag; 8] = [ITEM_KEY, TYPECK_ITEM, TYPECK_NAME, INSTANCE_KEY, VTABLE_KEY, EXPR, VARIANT, BODY_ORDINAL];
}

/// A marker that names an [`Ordinal`]'s kind.
pub trait KeyKind {
    const KIND: KindTag;
}

/// An index of kind `K` (a variant, an ordinal, an expression) as a key holds it. `u32::MAX`
/// cannot be made ([`Ordinal::new`] refuses it), so no index field carries a sentinel: "none"
/// is `Option<Ordinal<K>>` (no wider: the niche).
pub struct Ordinal<K> {
    plus_one: NonZeroU32,
    of: PhantomData<fn() -> K>,
}

/// [`Ordinal::new`] of `u32::MAX`, the value a sentinel would be.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct OrdinalAtMax;

impl<K> Ordinal<K> {
    pub const fn new(n: u32) -> Result<Ordinal<K>, OrdinalAtMax> {
        match n.checked_add(1) {
            Some(plus_one) => match NonZeroU32::new(plus_one) {
                Some(plus_one) => Ok(Ordinal { plus_one, of: PhantomData }),
                None => Err(OrdinalAtMax),
            },
            None => Err(OrdinalAtMax),
        }
    }

    pub const fn get(self) -> u32 {
        self.plus_one.get() - 1
    }
}

// By hand: a derive would ask `K` (a marker) for each trait.
impl<K> Clone for Ordinal<K> {
    fn clone(&self) -> Self {
        *self
    }
}
impl<K> Copy for Ordinal<K> {}
impl<K> PartialEq for Ordinal<K> {
    fn eq(&self, other: &Self) -> bool {
        self.plus_one == other.plus_one
    }
}
impl<K> Eq for Ordinal<K> {}

impl<K: KeyKind> KeyPart for Ordinal<K> {
    fn put(&self, w: &mut PartWriter<'_>) {
        let [k0, k1] = K::KIND.0.to_le_bytes();
        let [n0, n1, n2, n3] = self.get().to_le_bytes();
        w.feed(&[tag::ORDINAL, k0, k1, n0, n1, n2, n3]);
    }
}

/// A refusal's tag in a [`Read::Refused`]: one per refusal kind of its type.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct RefusalTag(u8);

impl RefusalTag {
    pub const fn new(tag: u8) -> RefusalTag {
        RefusalTag(tag)
    }
}

/// The ways an answer of one question can be refused, each its own [`RefusalTag`]
/// ([`refusal_tags_distinct`] holds a type to that in its tests).
pub trait Refusal: Copy + 'static {
    const ALL: &'static [Self];
    fn tag(self) -> RefusalTag;
}

/// Two refusals of one type with one tag: their places in [`Refusal::ALL`].
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct SameRefusalTag {
    pub first: usize,
    pub second: usize,
}

/// Whether every refusal of `R` has a tag of its own.
pub fn refusal_tags_distinct<R: Refusal>() -> Result<(), SameRefusalTag> {
    for (first, a) in R::ALL.iter().enumerate() {
        for (second, b) in R::ALL.iter().enumerate().skip(first + 1) {
            if a.tag() == b.tag() {
                return Err(SameRefusalTag { first, second });
            }
        }
    }
    Ok(())
}

/// An answer as a key holds it: a value, none (the world says there is none), or a refusal by
/// its kind. Three digests, never one: a refused question that read as `Absent` (run.rs's
/// resolve, code_reads.rs's `track_caller` before 28ea1c9b2e) verified against a row that
/// read "none".
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Read<T, R> {
    Have(T),
    Absent,
    Refused(R),
}

impl<T: KeyPart, R: Refusal> KeyPart for Read<T, R> {
    fn put(&self, w: &mut PartWriter<'_>) {
        match self {
            Read::Have(value) => {
                w.feed(&[tag::HAVE]);
                value.put(w);
            }
            Read::Absent => w.feed(&[tag::ABSENT]),
            Read::Refused(why) => w.feed(&[tag::REFUSED, why.tag().0]),
        }
    }
}

/// A slice of parts: `0x41`, the count as u64 LE, each part. (`[u8]` is bytes, not a `Seq`.)
#[derive(Clone, Copy)]
pub struct Seq<'a, T>(pub &'a [T]);

impl<T: KeyPart> KeyPart for Seq<'_, T> {
    fn put(&self, w: &mut PartWriter<'_>) {
        w.seq_head(self.0.len());
        for item in self.0 {
            item.put(w);
        }
    }
}

/// An `f32` by its bits: `-0.0` and `0.0`, and two NaNs, are apart. The only float form.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct F32Bits(pub u32);

impl F32Bits {
    pub fn of(value: f32) -> F32Bits {
        F32Bits(value.to_bits())
    }
}

/// An `f64` by its bits, as [`F32Bits`].
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct F64Bits(pub u64);

impl F64Bits {
    pub fn of(value: f64) -> F64Bits {
        F64Bits(value.to_bits())
    }
}

impl<T: KeyPart + ?Sized> KeyPart for &T {
    fn put(&self, w: &mut PartWriter<'_>) {
        (**self).put(w);
    }
}

impl KeyPart for bool {
    fn put(&self, w: &mut PartWriter<'_>) {
        w.scalar(tag::BOOL, [u8::from(*self)]);
    }
}

impl KeyPart for u8 {
    fn put(&self, w: &mut PartWriter<'_>) {
        w.scalar(tag::U8, self.to_le_bytes());
    }
}

impl KeyPart for u16 {
    fn put(&self, w: &mut PartWriter<'_>) {
        w.scalar(tag::U16, self.to_le_bytes());
    }
}

impl KeyPart for u32 {
    fn put(&self, w: &mut PartWriter<'_>) {
        w.scalar(tag::U32, self.to_le_bytes());
    }
}

impl KeyPart for u64 {
    fn put(&self, w: &mut PartWriter<'_>) {
        w.scalar(tag::U64, self.to_le_bytes());
    }
}

impl KeyPart for u128 {
    fn put(&self, w: &mut PartWriter<'_>) {
        w.scalar(tag::U128, self.to_le_bytes());
    }
}

impl KeyPart for i8 {
    fn put(&self, w: &mut PartWriter<'_>) {
        w.scalar(tag::I8, self.to_le_bytes());
    }
}

impl KeyPart for i16 {
    fn put(&self, w: &mut PartWriter<'_>) {
        w.scalar(tag::I16, self.to_le_bytes());
    }
}

impl KeyPart for i32 {
    fn put(&self, w: &mut PartWriter<'_>) {
        w.scalar(tag::I32, self.to_le_bytes());
    }
}

impl KeyPart for i64 {
    fn put(&self, w: &mut PartWriter<'_>) {
        w.scalar(tag::I64, self.to_le_bytes());
    }
}

impl KeyPart for i128 {
    fn put(&self, w: &mut PartWriter<'_>) {
        w.scalar(tag::I128, self.to_le_bytes());
    }
}

impl KeyPart for char {
    fn put(&self, w: &mut PartWriter<'_>) {
        w.scalar(tag::CHAR, u32::from(*self).to_le_bytes());
    }
}

impl KeyPart for F32Bits {
    fn put(&self, w: &mut PartWriter<'_>) {
        w.scalar(tag::F32_BITS, self.0.to_le_bytes());
    }
}

impl KeyPart for F64Bits {
    fn put(&self, w: &mut PartWriter<'_>) {
        w.scalar(tag::F64_BITS, self.0.to_le_bytes());
    }
}

impl KeyPart for [u8] {
    fn put(&self, w: &mut PartWriter<'_>) {
        w.framed(tag::BYTES, self);
    }
}

impl<const N: usize> KeyPart for [u8; N] {
    fn put(&self, w: &mut PartWriter<'_>) {
        w.framed(tag::BYTES, self);
    }
}

impl KeyPart for str {
    fn put(&self, w: &mut PartWriter<'_>) {
        w.framed(tag::STR, self.as_bytes());
    }
}

#[cfg(feature = "roots")]
impl KeyPart for RelPath<'_> {
    fn put(&self, w: &mut PartWriter<'_>) {
        w.framed(tag::REL_PATH, self.as_str().as_bytes());
    }
}

impl KeyPart for ContentId {
    fn put(&self, w: &mut PartWriter<'_>) {
        w.id32(tag::CONTENT_ID, &self.0);
    }
}

impl KeyPart for Fingerprint {
    fn put(&self, w: &mut PartWriter<'_>) {
        w.scalar(tag::FINGERPRINT, self.0.to_le_bytes());
    }
}

impl<P: Producer> KeyPart for ProducerId<P> {
    fn put(&self, w: &mut PartWriter<'_>) {
        let mut b = [0u8; 34];
        let [tag_byte, row, body @ ..] = &mut b;
        *tag_byte = tag::PRODUCER;
        // Row indices are the u8 tags of the producer table.
        *row = P::ROW.index().narrow_or_stop::<u8>();
        *body = self.id().0;
        w.feed(&b);
    }
}

impl<T: KeyPart> KeyPart for Option<T> {
    fn put(&self, w: &mut PartWriter<'_>) {
        match self {
            None => w.feed(&[tag::NONE]),
            Some(value) => {
                w.feed(&[tag::SOME]);
                value.put(w);
            }
        }
    }
}

impl KeyPart for () {
    fn put(&self, w: &mut PartWriter<'_>) {
        w.feed(&[tag::TUPLE, 0]);
    }
}

impl<A: KeyPart> KeyPart for (A,) {
    fn put(&self, w: &mut PartWriter<'_>) {
        w.feed(&[tag::TUPLE, 1]);
        self.0.put(w);
    }
}

impl<A: KeyPart, B: KeyPart> KeyPart for (A, B) {
    fn put(&self, w: &mut PartWriter<'_>) {
        w.feed(&[tag::TUPLE, 2]);
        self.0.put(w);
        self.1.put(w);
    }
}

impl<A: KeyPart, B: KeyPart, C: KeyPart> KeyPart for (A, B, C) {
    fn put(&self, w: &mut PartWriter<'_>) {
        w.feed(&[tag::TUPLE, 3]);
        self.0.put(w);
        self.1.put(w);
        self.2.put(w);
    }
}

impl<A: KeyPart, B: KeyPart, C: KeyPart, D: KeyPart> KeyPart for (A, B, C, D) {
    fn put(&self, w: &mut PartWriter<'_>) {
        w.feed(&[tag::TUPLE, 4]);
        self.0.put(w);
        self.1.put(w);
        self.2.put(w);
        self.3.put(w);
    }
}

impl<A: KeyPart, B: KeyPart, C: KeyPart, D: KeyPart, E: KeyPart> KeyPart for (A, B, C, D, E) {
    fn put(&self, w: &mut PartWriter<'_>) {
        w.feed(&[tag::TUPLE, 5]);
        self.0.put(w);
        self.1.put(w);
        self.2.put(w);
        self.3.put(w);
        self.4.put(w);
    }
}

impl<A: KeyPart, B: KeyPart, C: KeyPart, D: KeyPart, E: KeyPart, F: KeyPart> KeyPart for (A, B, C, D, E, F) {
    fn put(&self, w: &mut PartWriter<'_>) {
        w.feed(&[tag::TUPLE, 6]);
        self.0.put(w);
        self.1.put(w);
        self.2.put(w);
        self.3.put(w);
        self.4.put(w);
        self.5.put(w);
    }
}

impl<A: KeyPart, B: KeyPart, C: KeyPart, D: KeyPart, E: KeyPart, F: KeyPart, G: KeyPart>
    KeyPart for (A, B, C, D, E, F, G)
{
    fn put(&self, w: &mut PartWriter<'_>) {
        w.feed(&[tag::TUPLE, 7]);
        self.0.put(w);
        self.1.put(w);
        self.2.put(w);
        self.3.put(w);
        self.4.put(w);
        self.5.put(w);
        self.6.put(w);
    }
}

impl<A: KeyPart, B: KeyPart, C: KeyPart, D: KeyPart, E: KeyPart, F: KeyPart, G: KeyPart, H: KeyPart>
    KeyPart for (A, B, C, D, E, F, G, H)
{
    fn put(&self, w: &mut PartWriter<'_>) {
        w.feed(&[tag::TUPLE, 8]);
        self.0.put(w);
        self.1.put(w);
        self.2.put(w);
        self.3.put(w);
        self.4.put(w);
        self.5.put(w);
        self.6.put(w);
        self.7.put(w);
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::producer::{CodeBuilder, Producers};

    static TEST_DOMAIN: Domain = Domain::new("blaze-ids key parts test 1");
    const F: Field = Field::new(7);

    /// One part's bytes, into `buf`.
    fn bytes_of<'b, P: KeyPart + ?Sized>(part: &P, buf: &'b mut [u8; 256]) -> &'b [u8] {
        let mut tape = Tape::new(&mut buf[..]);
        tape.part(part);
        let len = match tape.bytes() {
            Ok(b) => b.len(),
            Err(TapeFull) => panic!("a test part over 256 bytes"),
        };
        &buf[..len]
    }

    fn golden<P: KeyPart + ?Sized>(part: &P, want: &[u8], what: &str) {
        let mut buf = [0u8; 256];
        let got = bytes_of(part, &mut buf);
        assert!(got == want, "{what}: {got:02x?} is not the spec's {want:02x?}");
    }

    /// The spec's table, byte for byte (docs/plan/design/key-parts.md): a change here is a
        /// change of every key that holds the form, so it moves the spec and every domain's version.
    #[test]
    fn golden_bytes_of_every_form() {
        golden(&true, &[0x01, 0x01], "bool");
        golden(&false, &[0x01, 0x00], "bool");
        golden(&0xABu8, &[0x02, 0xAB], "u8");
        golden(&0x0102u16, &[0x03, 0x02, 0x01], "u16");
        golden(&0x01020304u32, &[0x04, 0x04, 0x03, 0x02, 0x01], "u32");
        golden(&1u64, &[0x05, 1, 0, 0, 0, 0, 0, 0, 0], "u64");
        golden(&1u128, &[0x06, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], "u128");
        golden(&-1i8, &[0x07, 0xFF], "i8");
        golden(&-2i16, &[0x08, 0xFE, 0xFF], "i16");
        golden(&-1i32, &[0x09, 0xFF, 0xFF, 0xFF, 0xFF], "i32");
        golden(&-1i64, &[0x0A, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF], "i64");
        golden(&0i128, &[0x0B, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], "i128");
        golden(&'A', &[0x0C, 0x41, 0, 0, 0], "char");
        golden(&F32Bits::of(1.0), &[0x0D, 0x00, 0x00, 0x80, 0x3F], "f32 bits");
        golden(&F64Bits::of(-0.0), &[0x0E, 0, 0, 0, 0, 0, 0, 0, 0x80], "f64 bits");
        golden(&b"ab"[..], &[0x10, 2, 0, 0, 0, 0, 0, 0, 0, b'a', b'b'], "bytes");
        golden(b"ab", &[0x10, 2, 0, 0, 0, 0, 0, 0, 0, b'a', b'b'], "byte array");
        golden("ab", &[0x11, 2, 0, 0, 0, 0, 0, 0, 0, b'a', b'b'], "str");
        match RelPath::new("a/b", 64) {
            Ok(rel) => golden(&rel, &[0x14, 3, 0, 0, 0, 0, 0, 0, 0, b'a', b'/', b'b'], "rel path"),
            Err(_) => panic!("a/b is a canonical relative path"),
        }
        let mut id = [0x20u8; 33];
        id[1..].copy_from_slice(&[7u8; 32]);
        golden(&ContentId([7; 32]), &id, "content id");
        golden(&Fingerprint(1), &[0x21, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], "fingerprint");
        let producers = Producers::for_tests(b"golden");
        let code = producers.get::<CodeBuilder>();
        let mut want = [0u8; 34];
        want[0] = 0x23;
        want[1] = 4;
        want[2..].copy_from_slice(&code.id().0);
        golden(&code, &want, "producer id");
        golden(&None::<u8>, &[0x30], "none");
        golden(&Some(1u8), &[0x31, 0x02, 1], "some");
        golden(&Read::<u8, Why>::Have(1), &[0x38, 0x02, 1], "have");
        golden(&Read::<u8, Why>::Absent, &[0x39], "absent");
        golden(&Read::<u8, Why>::Refused(Why::Second), &[0x3A, 2], "refused");
        golden(&(), &[0x40, 0], "unit");
        golden(&(1u8, true), &[0x40, 2, 0x02, 1, 0x01, 1], "pair");
        golden(&Seq(&[1u8, 2]), &[0x41, 2, 0, 0, 0, 0, 0, 0, 0, 0x02, 1, 0x02, 2], "seq");
        let Ok(ord) = Ordinal::<Variants>::new(3) else { panic!("3 is a valid ordinal") };
        golden(&Some(ord), &[0x31, 0x24, 7, 0, 3, 0, 0, 0], "ordinal");
        let mut buf = [0u8; 256];
        let mut tape = Tape::new(&mut buf);
        tape.part(&Variant(9));
        let ok = tape.bytes() == Ok(&[0x50, 9, 0, 0x40, 0][..]);
        assert!(ok, "variant");
        let mut kinded = [0u8; 256];
        let mut tape = Tape::new(&mut kinded);
        tape.part(&Item(5));
        let ok = tape.bytes() == Ok(&[0x22, 2, 0, 0x06, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0][..]);
        assert!(ok, "kinded");
        // A field: its id u16 LE, then its part.
        let mut buf = [0u8; 256];
        let mut tape = Tape::new(&mut buf);
        tape.field(Field::new(0x0102), &1u8);
        assert!(tape.bytes() == Ok(&[0x02, 0x01, 0x02, 1][..]), "field");
        std::println!("key parts: every form's golden bytes hold");
    }

    /// The digest is `derive_key(domain, tape)`: what the spec says a reader recomputes.
    #[test]
    fn writer_digests_its_tape() {
        let mut buf = [0u8; 256];
        let mut tape = Tape::new(&mut buf);
        tape.field(Field::new(1), "a").field(Field::new(2), &Some(3u32)).field(Field::new(3), &Read::<bool, Why>::Absent);
        let want = match tape.bytes() {
            Ok(bytes) => ContentId::of_domain(&TEST_DOMAIN, bytes),
            Err(TapeFull) => panic!("tape full"),
        };
        let got = KeyWriter::new(&TEST_DOMAIN).field(Field::new(1), "a").field(Field::new(2), &Some(3u32)).field(Field::new(3), &Read::<bool, Why>::Absent).finish();
        assert!(got == want, "the writer's digest is its tape's");
        // A long part takes the two-write path: same bytes, same digest.
        let long = [9u8; 100];
        let mut buf = [0u8; 256];
        let mut tape = Tape::new(&mut buf);
        tape.field(F, &long);
        let want = tape.bytes().map(|b| ContentId::of_domain(&TEST_DOMAIN, b));
        assert!(Ok(KeyWriter::new(&TEST_DOMAIN).field(F, &long).finish()) == want, "a long part");
    }

    #[derive(Clone, Copy, PartialEq, Eq)]
    enum Why {
        First,
        Second,
    }

    impl Refusal for Why {
        const ALL: &'static [Why] = &[Why::First, Why::Second];
        fn tag(self) -> RefusalTag {
            match self {
                Why::First => RefusalTag::new(1),
                Why::Second => RefusalTag::new(2),
            }
        }
    }

    /// The planted control: a refusal type whose two kinds share a tag.
    #[derive(Clone, Copy, PartialEq, Eq)]
    enum Twins {
        One,
        Other,
    }

    impl Refusal for Twins {
        const ALL: &'static [Twins] = &[Twins::One, Twins::Other];
        fn tag(self) -> RefusalTag {
            let _ = self;
            RefusalTag::new(1)
        }
    }

    enum Variants {}
    impl KeyKind for Variants {
        const KIND: KindTag = kinds::VARIANT;
    }

    struct Variant(u16);
    impl KeyPart for Variant {
        fn put(&self, w: &mut PartWriter<'_>) {
            w.variant(self.0, &());
        }
    }

    struct Item(u128);
    impl KeyPart for Item {
        fn put(&self, w: &mut PartWriter<'_>) {
            w.kinded(kinds::TYPECK_ITEM, &self.0);
        }
    }

    #[test]
    fn tags_kinds_and_refusals_are_distinct() {
        for (i, a) in tag::ALL.iter().enumerate() {
            assert!(!tag::ALL[i + 1..].contains(a), "tag {a:#04x} twice");
        }
        for (i, a) in kinds::ALL.iter().enumerate() {
            assert!(!kinds::ALL[i + 1..].contains(a), "kind {} twice", a.0);
        }
        assert!(refusal_tags_distinct::<Why>().is_ok());
        // The control: the check catches a type whose refusals share a tag.
        assert!(refusal_tags_distinct::<Twins>() == Err(SameRefusalTag { first: 0, second: 1 }));
    }

    #[test]
    fn ordinal_refuses_the_sentinel() {
        assert!(Ordinal::<Variants>::new(u32::MAX).err() == Some(OrdinalAtMax));
        assert!(Ordinal::<Variants>::new(u32::MAX - 1).map(Ordinal::get) == Ok(u32::MAX - 1));
        assert!(Ordinal::<Variants>::new(0).map(Ordinal::get) == Ok(0));
        assert!(core::mem::size_of::<Option<Ordinal<Variants>>>() == 4, "none takes the niche");
    }

    /// One field's value, of one type, in a small domain that covers every shape the forms tell
    /// apart: nesting, empty against absent, a refusal against none, a split between two strings.
    type Shape<'a> = Option<Read<(&'a str, &'a str, Seq<'a, u8>), Why>>;

    fn shapes() -> std::vec::Vec<(std::string::String, std::vec::Vec<u8>)> {
        let strs = ["", "a", "ab", "b", "bc", "c"];
        let seqs: [&[u8]; 4] = [&[], &[0], &[0, 0], &[1]];
        let mut values: std::vec::Vec<(std::string::String, Shape<'_>)> = std::vec![
            ("none".into(), None),
            ("absent".into(), Some(Read::Absent)),
            ("refused first".into(), Some(Read::Refused(Why::First))),
            ("refused second".into(), Some(Read::Refused(Why::Second))),
        ];
        for a in strs {
            for b in strs {
                for s in seqs {
                    values.push((std::format!("have {a:?} {b:?} {s:?}"), Some(Read::Have((a, b, Seq(s))))));
                }
            }
        }
        values
            .into_iter()
            .map(|(what, value)| {
                let mut buf = [0u8; 256];
                (what, bytes_of(&value, &mut buf).to_vec())
            })
            .collect()
    }

    /// The oracle: the first two labels whose encodings are equal.
    fn first_conflation(encoded: &[(std::string::String, std::vec::Vec<u8>)]) -> Option<(std::string::String, std::string::String)> {
        for (i, (a, x)) in encoded.iter().enumerate() {
            for (b, y) in &encoded[i + 1..] {
                if x == y {
                    return Some((a.clone(), b.clone()));
                }
            }
        }
        None
    }

    /// Injective over every value of the shape domain (distinct values, distinct bytes); and the
    /// oracle catches a planted encoder that drops the length prefix and reads a refusal as
    /// absent (the encodings 28ea1c9b2e fixed by hand).
    #[test]
    fn distinct_values_encode_apart_and_a_planted_conflation_is_caught() {
        let encoded = shapes();
        assert!(encoded.len() == 4 + 6 * 6 * 4);
        assert!(first_conflation(&encoded).is_none(), "{:?}", first_conflation(&encoded));
        // Prefix-free too: a field after a value never makes two (value, next) pairs equal.
        for (a, x) in &encoded {
            for (b, y) in &encoded {
                if a != b && y.starts_with(x) {
                    panic!("{a} is a prefix of {b}");
                }
            }
        }
        // The plant: concatenated text with no length, a refusal written as absent.
        let planted: std::vec::Vec<(std::string::String, std::vec::Vec<u8>)> = encoded
            .iter()
            .map(|(what, _)| {
                let mut bytes = std::vec::Vec::new();
                if what.starts_with("refused") || what == "absent" {
                    bytes.push(0);
                } else if let Some(rest) = what.strip_prefix("have ") {
                    bytes.push(1);
                    bytes.extend(rest.split(' ').take(2).flat_map(|s| s.trim_matches('"').bytes().collect::<std::vec::Vec<u8>>()));
                }
                (what.clone(), bytes)
            })
            .collect();
        assert!(first_conflation(&planted).is_some(), "the oracle must catch the planted encoder");
        std::println!("key parts: {} values apart; the planted encoder conflates {:?}", encoded.len(), first_conflation(&planted));
    }
}

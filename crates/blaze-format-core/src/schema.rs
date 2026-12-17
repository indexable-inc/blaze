//! BLAKE3 as `const fn`s, so a record's [`SchemaHash`] is a constant made from its
//! description: the same bytes as [`ContentId::of`] of that description under
//! [`SCHEMA_DOMAIN`], which the tests check against the `blake3` crate.
#![blaze::sans_io]

use blaze_own::blaze_int::Cast;
use blaze_ids::ContentId;

use crate::SchemaHash;

/// The domain every schema hash is derived under.
pub const SCHEMA_DOMAIN: &str = "blaze v2 schema 1";

/// Domain used to derive stable `FieldId`s from field names when no explicit `@id(N)` is given.
pub const FIELD_ID_DOMAIN: &str = "blaze state field 1";

/// BLAKE3 domain for content-addressing `FnSigHash` ABI signatures.
pub const FN_SIG_DOMAIN: &str = "blaze hot fn sig 1";

/// The schema hash of a record described by `description`: its name, version and fields, as
/// the writer of the record spells them. Any change to the layout must change the text.
pub const fn schema(description: &str) -> SchemaHash {
    SchemaHash(ContentId(derive_key(SCHEMA_DOMAIN, Input::Bytes(description.as_bytes()))))
}

/// One part of a schema made by [`schema_of`]: each is framed by its length, so two lists of
/// parts hash equal only when they are equal.
#[derive(Clone, Copy, Debug)]
pub enum Part<'a> {
    Str(&'a str),
    U64(u64),
    Schema(SchemaHash),
}

/// The schema hash of a record made of `parts`: what [`crate::record!`] makes from a struct's
/// name, version, and each field's name, offset and schema.
pub const fn schema_of(parts: &[Part<'_>]) -> SchemaHash {
    SchemaHash(ContentId(derive_key(SCHEMA_DOMAIN, Input::Parts(parts))))
}

#[cfg(blaze)]
#[rustc_intrinsic]
const fn blaze_type_schema_hash<T: ?Sized>() -> [u8; 32] {
    [0u8; 32]
}

/// Computes the deterministic structural [`SchemaHash`] of type `T` at compile time.
///
/// Under Blaze (`cfg(blaze)`), delegates to the compiler-backed `blaze_type_schema_hash::<T>()`
/// intrinsic (implemented by `blaze_build::schema_hash::hash_type_schema` under
/// `blaze_build::schema_hash::SCHEMA_DOMAIN`). Under `rustc` (`cfg(not(blaze))`), falls back to
/// hashing `T`'s size and alignment via [`schema_of`].
pub const fn schema_hash_of<T: 'static>() -> SchemaHash {
    #[cfg(blaze)]
    {
        SchemaHash(ContentId(blaze_type_schema_hash::<T>()))
    }
    #[cfg(not(blaze))]
    {
        schema_of(&[
            Part::U64(crate::wire_size(core::mem::size_of::<T>())),
            Part::U64(crate::wire_size(core::mem::align_of::<T>())),
        ])
    }
}

/// Computes an 8-byte record tag combining a 4-byte `prefix` with the first 4 bytes of
/// [`schema_hash_of::<T>()`].
pub const fn schema_tag_of<T: 'static>(prefix: [u8; 4]) -> [u8; 8] {
    let [a, b, c, d] = prefix;
    let [e, f, g, h, ..] = schema_hash_of::<T>().0.0;
    [a, b, c, d, e, f, g, h]
}

const IV: [u32; 8] = [
    0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A, 0x510E527F, 0x9B05688C, 0x1F83D9AB, 0x5BE0CD19,
];
const CHUNK_START: u32 = 1;
const CHUNK_END: u32 = 2;
const PARENT: u32 = 4;
const ROOT: u32 = 8;
const DERIVE_KEY_CONTEXT: u32 = 32;
const DERIVE_KEY_MATERIAL: u32 = 64;

#[derive(Clone, Copy)]
enum Input<'a> {
    Bytes(&'a [u8]),
    /// Each part as its length (8 bytes, little-endian) and then its bytes.
    Parts(&'a [Part<'a>]),
}

/// Stream framed parts without summing their lengths into a machine word.
/// A numeric part fits together with its length prefix in the pending word.
struct Reader<'a> {
    pending: u128,
    parts: &'a [Part<'a>],
    bytes: &'a [u8],
    index: u64,
    remaining: u8,
}

#[cfg(all(target_pointer_width = "64", not(mblaze)))]
const _: () = assert!(core::mem::size_of::<Reader<'static>>() == 64);

impl<'a> Reader<'a> {
    const fn has_more(&self) -> bool {
        self.remaining != 0 || !self.bytes.is_empty() || !self.parts.is_empty()
    }

    const fn next(&mut self) -> Option<u8> {
        if self.remaining == 0 {
            if let Some((&byte, rest)) = self.bytes.split_first() {
                self.bytes = rest;
                return Some(byte);
            }
            let Some((part, rest)) = self.parts.split_first() else {
                return None;
            };
            self.parts = rest;
            self.remaining = 8;
            match part {
                Part::Str(text) => {
                    self.bytes = text.as_bytes();
                    self.pending = Cast::<usize, u128>::widen(text.len());
                }
                Part::Schema(schema) => {
                    self.bytes = &schema.0.0;
                    self.pending = 32;
                }
                Part::U64(value) => {
                    self.remaining = 16;
                    self.pending = 8 | (Cast::<u64, u128>::widen(*value) << 64);
                }
            }
        }
        let [low, ..] = self.pending.to_le_bytes();
        self.pending >>= 8;
        self.remaining -= 1;
        Some(low)
    }
}

const fn g(a: &mut u32, b: &mut u32, c: &mut u32, d: &mut u32, x: u32, y: u32) {
    *a = (*a).wrapping_add(*b).wrapping_add(x);
    *d = (*d ^ *a).rotate_right(16);
    *c = (*c).wrapping_add(*d);
    *b = (*b ^ *c).rotate_right(12);
    *a = (*a).wrapping_add(*b).wrapping_add(y);
    *d = (*d ^ *a).rotate_right(8);
    *c = (*c).wrapping_add(*d);
    *b = (*b ^ *c).rotate_right(7);
}

const fn compress(
    cv: &[u32; 8],
    block: &[u32; 16],
    counter: u64,
    len: u32,
    flags: u32,
) -> [u32; 8] {
    let [v0, v1, v2, v3, v4, v5, v6, v7] = *cv;
    let [i0, i1, i2, i3, ..] = IV;
    let [a, b, c, d, e, f, g0, h] = counter.to_le_bytes();
    let mut state = [
        v0, v1, v2, v3, v4, v5, v6, v7, i0, i1, i2, i3,
        u32::from_le_bytes([a, b, c, d]), u32::from_le_bytes([e, f, g0, h]), len, flags,
    ];
    let [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15] = &mut state;
    let mut message = *block;
    let mut round = 0;
    while round < 7 {
        let [m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, m12, m13, m14, m15] = message;
        g(s0, s4, s8, s12, m0, m1);
        g(s1, s5, s9, s13, m2, m3);
        g(s2, s6, s10, s14, m4, m5);
        g(s3, s7, s11, s15, m6, m7);
        g(s0, s5, s10, s15, m8, m9);
        g(s1, s6, s11, s12, m10, m11);
        g(s2, s7, s8, s13, m12, m13);
        g(s3, s4, s9, s14, m14, m15);
        message = [m2, m6, m3, m10, m7, m0, m4, m13, m1, m11, m12, m5, m9, m14, m15, m8];
        round += 1;
    }
    // Only the first eight output words are used by this 32-byte digest.
    [*s0 ^ *s8, *s1 ^ *s9, *s2 ^ *s10, *s3 ^ *s11,
     *s4 ^ *s12, *s5 ^ *s13, *s6 ^ *s14, *s7 ^ *s15]
}

/// A compression not yet run: the last one of a chunk or a parent, which is the root's when
/// nothing follows.
struct Output {
    counter: u64,
    cv: [u32; 8],
    block: [u32; 16],
    len: u32,
    flags: u32,
}

#[cfg(all(target_pointer_width = "64", not(mblaze)))]
const _: () = assert!(core::mem::size_of::<Output>() == 112);

impl Output {
    const fn chaining_value(&self) -> [u32; 8] {
        compress(&self.cv, &self.block, self.counter, self.len, self.flags)
    }

    const fn root(&self) -> [u8; 32] {
        let words = compress(&self.cv, &self.block, 0, self.len, self.flags | ROOT);
        let mut out = [0; 32];
        let mut dst: &mut [u8] = &mut out;
        let mut src: &[u32] = &words;
        while let ([a, b, c, d, tail @ ..], [word, rest @ ..]) = (dst, src) {
            let [w, x, y, z] = word.to_le_bytes();
            *a = w;
            *b = x;
            *c = y;
            *d = z;
            dst = tail;
            src = rest;
        }
        out
    }
}

/// Consume up to 16 blocks, retaining the last for potential root compression.
const fn chunk(reader: &mut Reader<'_>, key: &[u32; 8], flags: u32) -> Output {
    let index = reader.index;
    reader.index = index.wrapping_add(1);
    let mut cv = *key;
    let mut start = CHUNK_START;
    let mut blocks = 0;
    loop {
        let mut block = [0u32; 16];
        let mut words: &mut [u32] = &mut block;
        let mut len = 0;
        'fill: while let Some((word, rest)) = words.split_first_mut() {
            let mut shift = 0;
            while shift < 32 {
                let Some(byte) = reader.next() else { break 'fill };
                *word |= Cast::<u8, u32>::widen(byte) << shift;
                len += 1;
                shift += 8;
            }
            words = rest;
        }
        blocks += 1;
        if blocks == 16 || !reader.has_more() {
            return Output { cv, block, counter: index, len, flags: flags | start | CHUNK_END };
        }
        cv = compress(&cv, &block, index, len, flags | start);
        start = 0;
    }
}

/// Consume up to 2^height chunks. Each complete left subtree pairs with
/// the next subtree of equal height, or the final shorter right subtree.
const fn subtree(reader: &mut Reader<'_>, key: &[u32; 8], flags: u32, height: u32) -> Output {
    let mut output = chunk(reader, key, flags);
    let mut level = 0;
    while level < height && reader.has_more() {
        let [a, b, c, d, e, f, g, h] = output.chaining_value();
        let [i, j, k, l, m, n, o, p] = subtree(reader, key, flags, level).chaining_value();
        output = Output {
            cv: *key,
            block: [a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p],
            counter: 0,
            len: 64,
            flags: flags | PARENT,
        };
        level += 1;
    }
    output
}

const fn hash(input: Input<'_>, key: &[u32; 8], flags: u32) -> [u8; 32] {
    let mut reader = Reader { parts: &[], bytes: &[], pending: 0, remaining: 0, index: 0 };
    match input {
        Input::Bytes(bytes) => reader.bytes = bytes,
        Input::Parts(parts) => reader.parts = parts,
    }
    // Even a slice of parts with repeated references fits in two length words.
    subtree(&mut reader, key, flags, 2 * usize::BITS).root()
}

const fn words(bytes: &[u8; 32]) -> [u32; 8] {
    let mut words = [0; 8];
    let mut dst: &mut [u32] = &mut words;
    let mut src: &[u8] = bytes;
    while let ([word, tail @ ..], [a, b, c, d, rest @ ..]) = (dst, src) {
        *word = u32::from_le_bytes([*a, *b, *c, *d]);
        dst = tail;
        src = rest;
    }
    words
}

/// `blake3::Hasher::new_derive_key(context)` fed `material`.
const fn derive_key(context: &str, material: Input<'_>) -> [u8; 32] {
    let key = hash(Input::Bytes(context.as_bytes()), &IV, DERIVE_KEY_CONTEXT);
    hash(material, &words(&key), DERIVE_KEY_MATERIAL)
}

#[cfg(test)]
mod tests {
    use super::{
        Input, Part, SCHEMA_DOMAIN, derive_key, schema, schema_hash_of, schema_of, schema_tag_of,
    };
    use crate::{SchemaHash, must_ok};
    use blaze_ids::ContentId;

    fn runtime(material: &[u8]) -> [u8; 32] {
        ContentId::of(SCHEMA_DOMAIN, material).0
    }

    #[test]
    fn const_blake3_is_blake3() {
        let lens = [
            0, 1, 2, 3, 63, 64, 65, 127, 128, 129, 1023, 1024, 1025, 2047, 2048, 2049, 3072, 3073,
            4096, 4097, 5000, 8192, 8193, 16_385, 31_744, 65_537,
        ];
        let bytes: [u8; 65_537] = core::array::from_fn(|i| must_ok(u8::try_from(i % 251), "below 251"));
        for len in lens {
            let input = &bytes[..len];
            assert_eq!(
                derive_key(SCHEMA_DOMAIN, Input::Bytes(input)),
                runtime(input),
                "{len} bytes"
            );
        }
        let long = "a context longer than one block of sixty-four bytes, so the key takes two";
        let input = &bytes[..3000];
        let expected =
            blaze_ids::b3::Hasher::new_derive_key(long).update(input).finalize();
        assert_eq!(derive_key(long, Input::Bytes(input)), expected);
    }

    #[test]
    fn a_schema_is_its_content_id() {
        const NODE: SchemaHash = schema("node 1: kind u16, size u32");
        assert_eq!(NODE.0, ContentId::of(SCHEMA_DOMAIN, b"node 1: kind u16, size u32"));
        assert_ne!(NODE, schema("node 2: kind u16, size u32"));
    }

    #[test]
    fn parts_are_framed() {
        let inner = schema("u32");
        let parts = [Part::Str("node"), Part::U64(1), Part::Str("kind"), Part::Schema(inner)];
        let mut framed = [0u8; 4 * 8 + 4 + 8 + 4 + 32];
        let mut rest = framed.as_mut_slice();
        for bytes in [b"node".as_slice(), &1u64.to_le_bytes(), b"kind", &inner.0.0] {
            let (len, payload) = rest.split_at_mut(8);
            len.copy_from_slice(&crate::wire_size(bytes.len()).to_le_bytes());
            let (part, tail) = payload.split_at_mut(bytes.len());
            part.copy_from_slice(bytes);
            rest = tail;
        }
        assert!(rest.is_empty());
        assert_eq!(schema_of(&parts).0.0, runtime(&framed));
        assert_ne!(
            schema_of(&[Part::Str("ab"), Part::Str("c")]),
            schema_of(&[Part::Str("a"), Part::Str("bc")])
        );
        assert_eq!(schema_of(&[]).0.0, runtime(&[]));
        let many: [Part<'_>; 200] = core::array::from_fn(|n| Part::U64(crate::wire_size(n)));
        let mut framed = [0u8; 200 * 16];
        for (n, frame) in framed.chunks_exact_mut(16).enumerate() {
            let (len, value) = frame.split_at_mut(8);
            len.copy_from_slice(&8u64.to_le_bytes());
            value.copy_from_slice(&crate::wire_size(n).to_le_bytes());
        }
        assert_eq!(schema_of(&many).0.0, runtime(&framed));
    }

    #[test]
    fn schema_hash_and_tag_are_deterministic_and_prefix_preserving() {
        const H_U32: SchemaHash = schema_hash_of::<u32>();
        const TAG_U32: [u8; 8] = schema_tag_of::<u32>(*b"BZ2T");
        assert_eq!(H_U32, schema_hash_of::<u32>());
        assert_eq!(&TAG_U32[..4], b"BZ2T");
        assert_eq!(&TAG_U32[4..8], &H_U32.0.0[..4]);
    }
}

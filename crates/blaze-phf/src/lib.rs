//! Perfect hashes of fixed name sets (keywords, lint names, attribute names), built by `const
//! fn` as the crate that declares the set compiles: no build step to rerun, no table built at
//! run time, no dependency. A set that names a key twice, or that no seed hashes perfectly,
//! fails to compile.
//!
//! The scheme is PTHash's (Pibiri and Trani, SIGIR 2021): a key's 64-bit hash picks a bucket,
//! each bucket has a pilot found when the table is built, and the hash mixed with its bucket's
//! pilot picks the key's slot. Buckets are placed largest first. With at most half the slots
//! taken and about four keys a bucket, a pilot is found in a few tries, so a set of a thousand
//! names costs const evaluation a few hundred thousand steps.
//!
//! Cost: 2 bytes a slot (two slots a key, rounded up to a power of two) and 2 bytes a bucket (a
//! quarter of a bucket a key): about 4.5 to 8.5 bytes a key. A lookup is one hash of the bytes
//! (a 64-bit multiply for every 8 of them and two more), two dependent loads and one compare of
//! the one key it can be.
//!
//! ```
//! use blaze_phf::{Phf, buckets, slots};
//!
//! const KEYWORDS: &[&str] = &["fn", "let", "match"];
//! static TABLE: Phf<{ slots(KEYWORDS.len()) }, { buckets(KEYWORDS.len()) }> = Phf::new(KEYWORDS);
//! assert_eq!(TABLE.get("let"), Some(1));
//! assert_eq!(TABLE.get("lot"), None);
//! ```

#![no_std]
#![feature(register_tool, custom_inner_attributes)]
#![register_tool(blaze)]
#![blaze::sans_io]
#![deny(blaze::sans_io_core, blaze::std_use, blaze::implicit_allocator, blaze::process_static)]
#![forbid(unsafe_code)]

const K0: u64 = 0x243f_6a88_85a3_08d3;
const K1: u64 = 0x1319_8a2e_0370_7344;
const K2: u64 = 0xa409_3822_299f_31d0;

/// A slot no key is in.
const EMPTY: u16 = u16::MAX;
/// The pilots tried for one bucket before the next seed is.
const PILOTS: u16 = 4096;
/// The seeds tried before the set is refused.
const SEEDS: u64 = 64;
/// The largest bucket placed; a seed that makes a larger one is passed over.
const LARGEST: usize = 32;

/// The slots of a table of `keys` keys: twice as many, rounded up to a power of two.
pub const fn slots(keys: usize) -> usize {
    // The highest representable power of two can hold at most half as many keys.
    // Guard both the doubling and the rounding, even with overflow checks off.
    assert!(keys <= (1usize << (usize::BITS - 2)), "perfect hash slot count overflows usize");
    (2 * keys).next_power_of_two()
}

/// The buckets of a table of `keys` keys: one for every four.
pub const fn buckets(keys: usize) -> usize {
    keys / 4 + 1
}

// Const evaluation cannot call From. Zero-extend from the low bytes on every target.
#[inline(always)]
const fn wide_word(word: usize) -> u64 {
    #[cfg(target_pointer_width = "64")]
    let wide = u64::from_le_bytes(word.to_le_bytes());
    #[cfg(target_pointer_width = "32")]
    let wide = {
        let [a, b, c, d] = word.to_le_bytes();
        u64::from_le_bytes([a, b, c, d, 0, 0, 0, 0])
    };
    #[cfg(target_pointer_width = "16")]
    let wide = {
        let [a, b] = word.to_le_bytes();
        u64::from_le_bytes([a, b, 0, 0, 0, 0, 0, 0])
    };
    wide
}

#[inline(always)]
const fn wide_u16(value: u16) -> u64 {
    let [a, b] = value.to_le_bytes();
    u64::from_le_bytes([a, b, 0, 0, 0, 0, 0, 0])
}

#[inline(always)]
const fn position(value: u16) -> usize {
    low_word(wide_u16(value))
}

#[inline(always)]
const fn wide_factor(value: u64) -> u128 {
    let [a, b, c, d, e, f, g, h] = value.to_le_bytes();
    u128::from_le_bytes([a, b, c, d, e, f, g, h, 0, 0, 0, 0, 0, 0, 0, 0])
}

#[inline(always)]
const fn fold(a: u64, b: u64) -> u64 {
    let wide = wide_factor(a) * wide_factor(b);
    let [a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p] = wide.to_le_bytes();
    u64::from_le_bytes([a, b, c, d, e, f, g, h]) ^ u64::from_le_bytes([i, j, k, l, m, n, o, p])
}

/// [`name_hash`]'s multiplier.
pub const NAME_K: u64 = 0xf135_7aea_2e62_a9c5;

/// [`name_hash`]'s state before the first word: the length.
#[inline(always)]
pub const fn name_hash_start(len: usize) -> u64 {
    wide_word(len).wrapping_mul(NAME_K)
}

/// [`name_hash`]'s state after one more 8-byte word, little-endian (the last zero above the
/// name's end).
#[inline(always)]
pub const fn name_hash_word(h: u64, word: u64) -> u64 {
    (h ^ word).wrapping_mul(NAME_K).rotate_left(26)
}

/// [`name_hash`] from its state after the last word: murmur3's 64-bit finalizer, so the top
/// bits and the low ones are both well mixed.
#[inline(always)]
pub const fn name_hash_finish(mut h: u64) -> u64 {
    h ^= h >> 33;
    h = h.wrapping_mul(0xff51_afd7_ed55_8ccd);
    h ^= h >> 33;
    h = h.wrapping_mul(0xc4ce_b9fe_1a85_ec53);
    h ^ (h >> 33)
}

/// The remaining zero to seven bytes, padded with high zeroes.
#[inline(always)]
const fn tail_word(mut rest: &[u8]) -> u64 {
    let mut word = 0u64;
    while let Some((&byte, prefix)) = rest.split_last() {
        word = (word << 8) | u64::from_le_bytes([byte, 0, 0, 0, 0, 0, 0, 0]);
        rest = prefix;
    }
    word
}

/// The hash a [`Phf`] made with [`Phf::new_by_name`] keys its names by,
/// which the lexer computes while a name's bytes are in registers: FxHash's multiply-rotate over
/// 8-byte words, the length first, then [`name_hash_finish`]. A name of 1 to 8 bytes is one
/// word: `name_hash_finish(name_hash_word(name_hash_start(len), word))`.
///
/// Fixed and unseeded, and every step inverts, so anyone can make thousands of names with one
/// hash (review finding S5). A perfect hash of a fixed set costs one compare whatever the
/// collisions, so that is all it may key: a table that grows with the names a source picks
/// (`intern`'s) is placed by a keyed hash, `blaze_hash::SipKey`.
#[inline]
pub const fn name_hash(bytes: &[u8]) -> u64 {
    let mut h = name_hash_start(bytes.len());
    let mut rest = bytes;
    while let &[a, b, c, d, e, f, g, last, ref tail @ ..] = rest {
        h = name_hash_word(h, u64::from_le_bytes([a, b, c, d, e, f, g, last]));
        rest = tail;
    }
    if !rest.is_empty() {
        h = name_hash_word(h, tail_word(rest));
    }
    name_hash_finish(h)
}

/// The hash of `bytes` under `seed`: the same at compile time and at run time.
#[inline]
pub const fn hash(bytes: &[u8], seed: u64) -> u64 {
    let mut h = seed ^ K0;
    let mut rest = bytes;
    while let &[a, b, c, d, e, f, g, last, ref tail @ ..] = rest {
        h = fold(h ^ u64::from_le_bytes([a, b, c, d, e, f, g, last]), K1);
        rest = tail;
    }
    fold(fold(h ^ tail_word(rest), K1) ^ wide_word(bytes.len()), K2)
}

#[inline(always)]
const fn low_word(hash: u64) -> usize {
    #[cfg(target_pointer_width = "64")]
    let word = usize::from_le_bytes(hash.to_le_bytes());
    #[cfg(target_pointer_width = "32")]
    let word = {
        let [a, b, c, d, ..] = hash.to_le_bytes();
        usize::from_le_bytes([a, b, c, d])
    };
    #[cfg(target_pointer_width = "16")]
    let word = {
        let [a, b, ..] = hash.to_le_bytes();
        usize::from_le_bytes([a, b])
    };
    word
}

#[inline(always)]
const fn bucket(h: u64, buckets: usize) -> usize {
    low_word(((h >> 32) * wide_word(buckets)) >> 32)
}

#[inline(always)]
const fn slot(h: u64, pilot: u16, slots: usize) -> usize {
    low_word(fold(h ^ wide_u16(pilot), K2)) & (slots - 1)
}

/// Checked element lookup for const contexts where slice::get is unavailable.
#[inline(always)]
const fn element<T>(items: &[T], index: usize) -> Option<&T> {
    if index < items.len() {
        Some(&items[index])
    } else {
        None
    }
}

#[inline(always)]
const fn element_mut<T>(items: &mut [T], index: usize) -> Option<&mut T> {
    if index < items.len() {
        Some(&mut items[index])
    } else {
        None
    }
}

/// `a == b`, callable in a `const`, where slices' `==` is not.
pub const fn bytes_eq(a: &[u8], b: &[u8]) -> bool {
    if a.len() != b.len() {
        return false;
    }
    let (mut left, mut right) = (a, b);
    while let Some((&x, xs)) = left.split_first() {
        let Some((&y, ys)) = right.split_first() else {
            return false;
        };
        if x != y {
            return false;
        }
        left = xs;
        right = ys;
    }
    true
}

/// A perfect hash of a fixed set of keys, mapping each key's bytes to its index.
/// Size the table with [`slots`] and [`buckets`]. Use [`Phf::new_by_name`] when the
/// caller already has a [`name_hash`] for [`Phf::index_by_name_hash`].
pub struct Phf<const SLOTS: usize, const BUCKETS: usize, const BY_NAME: bool = false> {
    keys: &'static [&'static str],
    seed: u64,
    pilots: [u16; BUCKETS],
    /// The index in `keys` of the key in each slot, or [`EMPTY`].
    slots: [u16; SLOTS],
}

/// A fixed-size [`Phf`] table with optional [`name_hash`] lookup.
pub type PhfTable<const SLOTS: usize, const BUCKETS: usize, const BY_NAME: bool = false> =
    Phf<SLOTS, BUCKETS, BY_NAME>;

impl<const SLOTS: usize, const BUCKETS: usize> Phf<SLOTS, BUCKETS, true> {
    /// Build a table keyed by [`name_hash`] with the same sizing requirements as [`Phf::new`].
    pub const fn new_by_name(keys: &'static [&'static str]) -> Self {
        Self::new(keys)
    }
}

/// A [`name_hash`] mixed with a table's seed. A collision in the mix may separate on
/// another seed, but equal input hashes coincide under every seed.
#[inline(always)]
const fn seeded(name_hash: u64, seed: u64) -> u64 {
    fold(name_hash ^ seed ^ K0, K1)
}

impl<const SLOTS: usize, const BUCKETS: usize, const BY_NAME: bool> Phf<SLOTS, BUCKETS, BY_NAME> {
    /// The hash a key's bucket and slot are found from.
    #[inline(always)]
    const fn key_hash(bytes: &[u8], seed: u64) -> u64 {
        match BY_NAME {
            true => seeded(name_hash(bytes), seed),
            false => hash(bytes, seed),
        }
    }

    /// The table of `keys`. Panics, which in a `static` is a compile error, when a key is
    /// named twice or no seed of the first 64 gives a perfect hash.
    pub const fn new(keys: &'static [&'static str]) -> Self {
        assert!(SLOTS.is_power_of_two(), "a power of two of slots");
        assert!(keys.len() <= SLOTS / 2 || keys.is_empty(), "at most half the slots taken");
        assert!(keys.len() < position(EMPTY), "fewer than 65535 keys");
        assert!(BUCKETS > 0 && BUCKETS <= position(u16::MAX), "between 1 and 65535 buckets");
        let mut seed = 0;
        loop {
            assert!(seed < SEEDS, "no perfect hash of these keys in 64 seeds");
            if let Some(table) = Self::with_seed(keys, seed) {
                return table;
            }
            seed += 1;
        }
    }

    const fn with_seed(keys: &'static [&'static str], seed: u64) -> Option<Self> {
        let n = keys.len();
        let mut hashes = [0u64; SLOTS];
        let mut sizes = [0u16; BUCKETS];
        let mut i = 0;
        while i < n {
            let Some(&key) = element(keys, i) else { return None };
            let h = Self::key_hash(key.as_bytes(), seed);
            let Some(hash) = element_mut(&mut hashes, i) else { return None };
            *hash = h;
            let Some(size) = element_mut(&mut sizes, bucket(h, BUCKETS)) else { return None };
            *size += 1;
            i += 1;
        }
        // Each bucket occupies a contiguous run of members starting at its prefix sum.
        let mut starts = [0u16; BUCKETS];
        let mut largest = 0;
        let mut b = 0;
        let mut at = 0u16;
        while b < BUCKETS {
            let Some(start) = element_mut(&mut starts, b) else { return None };
            *start = at;
            let Some(&size) = element(&sizes, b) else { return None };
            at += size;
            if size > largest {
                largest = size;
            }
            b += 1;
        }
        let largest = position(largest);
        if largest > LARGEST {
            return None;
        }
        let mut members = [0u16; SLOTS];
        let mut filled = [0u16; BUCKETS];
        let mut index = 0u16;
        while index < at {
            let Some(&hash) = element(&hashes, position(index)) else { return None };
            let b = bucket(hash, BUCKETS);
            let Some(count) = element_mut(&mut filled, b) else { return None };
            let Some(&start) = element(&starts, b) else { return None };
            let offset = start + *count;
            let Some(member) = element_mut(&mut members, position(offset)) else { return None };
            *member = index;
            *count += 1;
            index += 1;
        }
        // Two keys of one hash are in one bucket, and no pilot parts them.
        b = 0;
        while b < BUCKETS {
            let Some(&start) = element(&starts, b) else { return None };
            let Some(&size) = element(&sizes, b) else { return None };
            let start = position(start);
            let size = position(size);
            let mut x = 0;
            while x < size {
                let Some(&p) = element(&members, start + x) else { return None };
                let p = position(p);
                let Some(&left_hash) = element(&hashes, p) else { return None };
                let mut y = x + 1;
                while y < size {
                    let Some(&q) = element(&members, start + y) else { return None };
                    let q = position(q);
                    let Some(&right_hash) = element(&hashes, q) else { return None };
                    if left_hash == right_hash {
                        let Some(&left) = element(keys, p) else { return None };
                        let Some(&right) = element(keys, q) else { return None };
                        let left = left.as_bytes();
                        let right = right.as_bytes();
                        assert!(!bytes_eq(left, right), "a key of the perfect hash is named twice");
                        assert!(
                            !BY_NAME || name_hash(left) != name_hash(right),
                            "distinct keys of the perfect hash have the same name_hash"
                        );
                        return None;
                    }
                    y += 1;
                }
                x += 1;
            }
            b += 1;
        }
        let mut slots = [EMPTY; SLOTS];
        let mut pilots = [0u16; BUCKETS];
        let mut size = largest;
        while size > 0 {
            b = 0;
            while b < BUCKETS {
                let Some(&bucket_size) = element(&sizes, b) else { return None };
                if position(bucket_size) == size {
                    let Some(&start) = element(&starts, b) else { return None };
                    let start = position(start);
                    let mut pilot = 0u16;
                    let mut placed = false;
                    while !placed {
                        if pilot == PILOTS {
                            return None;
                        }
                        let mut taken = [0usize; LARGEST];
                        let mut free = true;
                        let mut x = 0;
                        while free && x < size {
                            let Some(&member) = element(&members, start + x) else { return None };
                            let Some(&hash) = element(&hashes, position(member)) else { return None };
                            let s = slot(hash, pilot, SLOTS);
                            let Some(&entry) = element(&slots, s) else { return None };
                            free = entry == EMPTY;
                            let mut y = 0;
                            while free && y < x {
                                let Some(&previous) = element(&taken, y) else { return None };
                                free = previous != s;
                                y += 1;
                            }
                            let Some(target) = element_mut(&mut taken, x) else { return None };
                            *target = s;
                            x += 1;
                        }
                        if free {
                            x = 0;
                            while x < size {
                                let Some(&s) = element(&taken, x) else { return None };
                                let Some(target) = element_mut(&mut slots, s) else { return None };
                                let Some(&member) = element(&members, start + x) else { return None };
                                *target = member;
                                x += 1;
                            }
                            let Some(target) = element_mut(&mut pilots, b) else { return None };
                            *target = pilot;
                            placed = true;
                        } else {
                            pilot += 1;
                        }
                    }
                }
                b += 1;
            }
            size -= 1;
        }
        Some(Phf { keys, seed, pilots, slots })
    }

    #[inline(always)]
    const fn candidate(&self, bytes: &[u8]) -> Option<usize> {
        self.candidate_of(Self::key_hash(bytes, self.seed))
    }

    #[inline(always)]
    const fn candidate_of(&self, h: u64) -> Option<usize> {
        let Some(&pilot) = element(&self.pilots, bucket(h, BUCKETS)) else {
            return None;
        };
        match element(&self.slots, slot(h, pilot, SLOTS)) {
            Some(&at) => Some(position(at)),
            None => None,
        }
    }

    /// [`Phf::index`] of `bytes` whose [`name_hash`] is `name_hash`, for a table keyed by it:
    /// the bytes are read only to compare them with the one key they can be.
    #[inline]
    pub fn index_by_name_hash(&self, name_hash: u64, bytes: &[u8]) -> Option<usize> {
        const { assert!(BY_NAME, "a table keyed by name_hash (name_phf_table!)") };
        let at = self.candidate_of(seeded(name_hash, self.seed))?;
        let key = self.keys.get(at)?;
        (key.as_bytes() == bytes).then_some(at)
    }

    /// The index in the keys of `bytes`, if it is one.
    #[inline]
    pub fn index(&self, bytes: &[u8]) -> Option<usize> {
        let at = self.candidate(bytes)?;
        let key = self.keys.get(at)?;
        (key.as_bytes() == bytes).then_some(at)
    }

    /// The index in the keys of `name`, if it is one.
    #[inline]
    pub fn get(&self, name: &str) -> Option<usize> {
        self.index(name.as_bytes())
    }

    /// [`Phf::index`] in a `const`: for building other tables from this one.
    pub const fn index_const(&self, bytes: &[u8]) -> Option<usize> {
        let Some(at) = self.candidate(bytes) else {
            return None;
        };
        let Some(key) = element(self.keys, at) else {
            return None;
        };
        if bytes_eq(key.as_bytes(), bytes) {
            Some(at)
        } else {
            None
        }
    }

    /// The keys, in the order of their indices.
    pub const fn keys(&self) -> &'static [&'static str] {
        self.keys
    }
}

/// Declares `static $name`, the [`Phf`] of the keys `$keys`, sized for them: a `const` (or
/// constant expression) of type `&'static [&'static str]`.
#[macro_export]
macro_rules! phf_table {
    ($(#[$attr:meta])* $vis:vis static $name:ident = $keys:expr $(;)?) => {
        $(#[$attr])*
        $vis static $name: $crate::Phf<
            { $crate::slots($keys.len()) },
            { $crate::buckets($keys.len()) },
        > = $crate::Phf::new($keys);
    };
}

/// [`phf_table!`] keyed by [`name_hash`]: also looked up by a hash the caller already has
/// ([`Phf::index_by_name_hash`]).
#[macro_export]
macro_rules! name_phf_table {
    ($(#[$attr:meta])* $vis:vis static $name:ident = $keys:expr $(;)?) => {
        $(#[$attr])*
        $vis static $name: $crate::Phf<
            { $crate::slots($keys.len()) },
            { $crate::buckets($keys.len()) },
            true,
        > = $crate::Phf::new($keys);
    };
}

#[cfg(test)]
mod tests {
    use core::mem::replace;

    use super::{
        EMPTY, Phf, buckets, bytes_eq, hash, name_hash, name_hash_finish, name_hash_start,
        name_hash_word, slots,
    };

    const KEYWORDS: &[&str] = &[
        "as", "async", "await", "box", "break", "const", "continue", "crate", "do", "dyn", "else",
        "enum", "extern", "false", "fn", "for", "if", "impl", "in", "let", "loop", "macro",
        "match", "mod", "move", "mut", "pub", "ref", "return", "self", "Self", "static", "struct",
        "super", "trait", "true", "try", "type", "unsafe", "use", "where", "while", "yield", "gen",
    ];
    static TABLE: Phf<{ slots(KEYWORDS.len()) }, { buckets(KEYWORDS.len()) }> = Phf::new(KEYWORDS);
    const EMPTY_KEYS: &[&str] = &[];
    static NONE: Phf<{ slots(EMPTY_KEYS.len()) }, { buckets(EMPTY_KEYS.len()) }> =
        Phf::new(EMPTY_KEYS);
    const ONE_KEY: &[&str] = &[""];
    static ONE: Phf<{ slots(ONE_KEY.len()) }, { buckets(ONE_KEY.len()) }> = Phf::new(ONE_KEY);

    /// Every key lands on its own slot, and nothing else is found.
    fn check<const S: usize, const B: usize>(table: &Phf<S, B>, others: &[&str]) {
        let mut seen = [false; S];
        for (at, key) in table.keys().iter().enumerate() {
            assert_eq!(table.get(key), Some(at), "{key:?}");
            assert_eq!(table.index_const(key.as_bytes()), Some(at), "{key:?}");
            let Some(slot) = table.slots.iter().position(|&it| usize::from(it) == at) else {
                panic!("no slot for {key:?}");
            };
            assert!(!replace(&mut seen[slot], true), "two keys in slot {slot}");
        }
        assert_eq!(table.slots.iter().filter(|&&it| it != EMPTY).count(), table.keys().len());
        for other in others {
            check_other(table, other);
        }
    }

    fn check_other<const S: usize, const B: usize>(table: &Phf<S, B>, other: &str) {
        let linear = table.keys().iter().position(|&it| it == other);
        assert_eq!(table.get(other), linear, "{other:?}");
        assert_eq!(table.index_const(other.as_bytes()), linear, "{other:?}");
    }

    #[test]
    fn keywords() {
        check(
            &TABLE,
            &["", "f", "fnn", "Fn", "self_", "selfSelf", "unsafe ", "whil", "asyncawait"],
        );
        assert_eq!(TABLE.get("Self"), Some(30));
        check(&NONE, &["", "a"]);
        check(&ONE, &["", "a", "\0"]);
    }

    #[test]
    fn many_names() {
        // Each starting offset has a unique first pair. Vary the length from
        // 2 to 40 so truncation often produces another key in the table.
        const TEXT: &str = "a0a1a2a3a4a5a6a7a8a9b0b1b2b3b4b5b6b7b8b9\
                            c0c1c2c3c4c5c6c7c8c9d0d1d2d3d4d5d6d7d8d9\
                            e0e1e2e3e4e5e6e7e8e9f0f1f2f3f4f5f6f7f8f9";
        static KEYS: [&str; 3000] = {
            let mut keys = [""; 3000];
            let mut i = 0;
            while i < keys.len() {
                let (_, rest) = TEXT.split_at(i / 39);
                keys[i] = rest.split_at(2 + i % 39).0;
                i += 1;
            }
            keys
        };
        let table: Phf<{ slots(3000) }, { buckets(3000) }> = Phf::new(&KEYS);
        check(&table, &[]);
        for &name in &KEYS {
            let mut bytes = [b'_'; 41];
            let len = name.len();
            bytes[..len].copy_from_slice(name.as_bytes());
            let Ok(suffixed) = core::str::from_utf8(&bytes[..=len]) else {
                panic!("invalid UTF-8 after appending an ASCII suffix to {name:?}");
            };
            check_other(&table, suffixed);
            check_other(&table, &name[..len - 1]);
            for byte in &mut bytes[..len] {
                *byte = (*byte).to_ascii_uppercase();
            }
            let Ok(uppercase) = core::str::from_utf8(&bytes[..len]) else {
                panic!("invalid UTF-8 after uppercasing {name:?}");
            };
            check_other(&table, uppercase);
        }
    }

    #[test]
    #[should_panic(expected = "slot count overflows")]
    fn rounding_past_the_largest_power_of_two_is_refused() {
        let _ = slots((1usize << (usize::BITS - 2)) + 1);
    }

    #[test]
    #[should_panic(expected = "slot count overflows")]
    fn doubling_past_usize_is_refused() {
        let _ = slots(usize::MAX);
    }

    #[test]
    #[should_panic(expected = "named twice")]
    fn a_key_named_twice_is_refused() {
        let _: Phf<{ slots(3) }, { buckets(3) }> = Phf::new(&["a", "b", "a"]);
    }

    #[test]
    fn hash_reads_every_byte_and_the_length() {
        let base = hash(b"abcdefghijklmnop", 0);
        for i in 0..16 {
            let mut bytes = *b"abcdefghijklmnop";
            bytes[i] ^= 1;
            assert_ne!(hash(&bytes, 0), base, "byte {i}");
        }
        assert_ne!(hash(b"a", 0), hash(b"a\0", 0));
        assert_ne!(hash(b"", 0), hash(b"\0", 0));
        assert_ne!(hash(b"abc", 0), hash(b"abc", 1));
    }

    const _: () =
        assert!(bytes_eq(b"lint", b"lint") && !bytes_eq(b"lint", b"lints") && bytes_eq(b"", b""));

    static BY_NAME: Phf<{ slots(KEYWORDS.len()) }, { buckets(KEYWORDS.len()) }, true> =
        Phf::new_by_name(KEYWORDS);

    #[test]
    fn runtime_placement_matches_static_tables() {
        fn compare<const S: usize, const B: usize, const N: bool>(table: &Phf<S, B, N>) {
            let rebuilt = Phf::<S, B, N>::new(table.keys());
            assert_eq!(rebuilt.seed, table.seed);
            assert_eq!(rebuilt.pilots, table.pilots);
            assert_eq!(rebuilt.slots, table.slots);
        }
        compare(&TABLE);
        compare(&BY_NAME);
    }

    #[test]
    #[should_panic(expected = "same name_hash")]
    fn intrinsic_name_collision_is_refused_before_reseeding() {
        // The second words cancel the difference in state after the first words.
        const PAIR: &[&str] = &["abcdefghaaaaaaaa", "abcdefg0aaAbaaaa"];
        assert_eq!(name_hash(PAIR[0].as_bytes()), name_hash(PAIR[1].as_bytes()));
        let _ = Phf::<{ slots(2) }, { buckets(2) }, true>::new(PAIR);
    }

    /// `intern`'s `value_hash` as it was written before it moved here, closures and all: the
    /// hash images' symbol indices are laid out by.
    fn value_hash_as_written(bytes: &[u8]) -> u64 {
        const K: u64 = 0xf135_7aea_2e62_a9c5;
        let step = |h: u64, word: u64| (h ^ word).wrapping_mul(K).rotate_left(26);
        let Ok(len) = u64::try_from(bytes.len()) else { panic!("length exceeds u64") };
        let mut h = len.wrapping_mul(K);
        let (words, rest) = bytes.as_chunks::<8>();
        for &word in words {
            h = step(h, u64::from_le_bytes(word));
        }
        if !rest.is_empty() {
            let mut last = [0u8; 8];
            last[..rest.len()].copy_from_slice(rest);
            h = step(h, u64::from_le_bytes(last));
        }
        h ^= h >> 33;
        h = h.wrapping_mul(0xff51_afd7_ed55_8ccd);
        h ^= h >> 33;
        h = h.wrapping_mul(0xc4ce_b9fe_1a85_ec53);
        h ^ (h >> 33)
    }

    #[test]
    fn name_hash_is_the_interners() {
        let mut rng = blaze_ids::rng::SplitMix64::new(0x6e61_6d65_68);
        for len in 0..80 {
            for _ in 0..50 {
                let mut buffer = [0u8; 80];
                let bytes = &mut buffer[..len];
                rng.fill(bytes);
                assert_eq!(name_hash(bytes), value_hash_as_written(bytes), "{bytes:?}");
            }
        }
        for name in ["", "a", "self", "abcdefgh", "abcdefghi", "ünïcödé"] {
            assert_eq!(name_hash(name.as_bytes()), value_hash_as_written(name.as_bytes()));
        }
        // A name of one word is one step from the length.
        for name in ["a", "Ok", "self", "Some", "iter_mut", "abcdefgh"] {
            let mut word = [0u8; 8];
            word[..name.len()].copy_from_slice(name.as_bytes());
            let one = name_hash_finish(name_hash_word(
                name_hash_start(name.len()),
                u64::from_le_bytes(word),
            ));
            assert_eq!(one, name_hash(name.as_bytes()), "{name}");
        }
        const AT_COMPILE_TIME: u64 = name_hash(b"iter");
        assert_eq!(AT_COMPILE_TIME, value_hash_as_written(b"iter"));
    }

    #[test]
    fn a_table_by_name_hash_finds_by_either() {
        for (at, key) in KEYWORDS.iter().enumerate() {
            assert_eq!(BY_NAME.get(key), Some(at), "{key:?}");
            assert_eq!(BY_NAME.index_const(key.as_bytes()), Some(at), "{key:?}");
            assert_eq!(
                BY_NAME.index_by_name_hash(name_hash(key.as_bytes()), key.as_bytes()),
                Some(at)
            );
        }
        for other in ["", "f", "fnn", "Fn", "self_", "selfSelf", "unsafe ", "whil", "asyncawait"] {
            assert_eq!(BY_NAME.get(other), None, "{other:?}");
            assert_eq!(
                BY_NAME.index_by_name_hash(name_hash(other.as_bytes()), other.as_bytes()),
                None
            );
        }
        // A hash given for other bytes finds nothing: the key is compared.
        assert_eq!(BY_NAME.index_by_name_hash(name_hash(b"fn"), b"let"), None);
        let mut seen = [false; KEYWORDS.len()];
        for at in BY_NAME.slots.iter().filter(|&&it| it != EMPTY) {
            assert!(!replace(&mut seen[usize::from(*at)], true), "key {at} placed twice");
        }
        assert!(seen.iter().all(|&it| it), "every key placed");
    }

    #[test]
    fn bytes_eq_is_slice_eq() {
        blaze_sim::check(blaze_sim::Config::DEFAULT, |tape| {
            let mut a = [0u8; 7];
            let mut b = [0u8; 7];
            let a = &mut a[..tape.int_in(0..=7usize, "a")];
            let b = &mut b[..tape.int_in(0..=7usize, "b")];
            for byte in a.iter_mut().chain(b.iter_mut()) {
                *byte = tape.int_in(0..=3, "byte");
            }
            assert_eq!(bytes_eq(a, b), a == b);
            assert!(bytes_eq(a, a));
        });
    }
}

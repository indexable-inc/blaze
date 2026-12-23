//! Incremental, order-independent fingerprints of content IDs. The raw sum
//! counts multiplicities modulo 65536. Use the collections for unique keys,
//! and verify records independently before trusting their contents.

#![forbid(unsafe_code)]

use blaze_hash::cap::{Entry, Map, Set};
use blaze_own::{Alloc, DropWith};

use crate::{ContentId, Hasher, hashed};

const LTHASH_LANES: usize = 128;
const LTHASH_BYTES: usize = 2 * LTHASH_LANES;

/// A vector over the integers modulo 2^16. Each lane wraps independently.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[repr(transparent)]
pub struct LtHash16([u16; LTHASH_LANES]);

impl Default for LtHash16 {
    fn default() -> Self {
        Self::ZERO
    }
}

impl LtHash16 {
    pub const LANES: usize = LTHASH_LANES;
    pub const BYTE_LEN: usize = LTHASH_BYTES;
    pub const ZERO: Self = Self([0; LTHASH_LANES]);

    pub fn is_zero(&self) -> bool {
        *self == Self::ZERO
    }

    pub fn to_le_bytes(&self) -> [u8; LTHASH_BYTES] {
        let mut bytes = [0; LTHASH_BYTES];
        for (dst, lane) in bytes.chunks_exact_mut(2).zip(&self.0) {
            dst.copy_from_slice(&lane.to_le_bytes());
        }
        bytes
    }

    pub fn from_le_bytes(bytes: [u8; LTHASH_BYTES]) -> Self {
        // LTHASH_BYTES is exactly twice the lane count.
        let mut lanes = [0; LTHASH_LANES];
        for (lane, pair) in lanes.iter_mut().zip(bytes.chunks_exact(2)) {
            if let &[lo, hi] = pair {
                *lane = u16::from_le_bytes([lo, hi]);
            }
        }
        Self(lanes)
    }

    pub fn of_item(domain: &str, bytes: &[u8]) -> Self {
        Self::expand("blaze v2 lthash16 item 1", domain, &[bytes])
    }

    /// Even a single-field tuple is distinct from a bare item.
    pub fn of_parts(domain: &str, parts: &[&[u8]]) -> Self {
        Self::expand("blaze v2 lthash16 parts 1", domain, parts)
    }

    /// Frame the domain and every field with Hasher's little-endian u64 length.
    /// The workspace BLAKE3 XOF emits four consecutive root blocks.
    fn expand(context: &'static str, domain: &str, parts: &[&[u8]]) -> Self {
        let mut hash = Hasher::new(context);
        hash.part(domain.as_bytes());
        for part in parts {
            hash.part(part);
        }
        let mut bytes = [0; LTHASH_BYTES];
        hashed(0, 1);
        hash.0.finalize_xof().fill(&mut bytes);
        Self::from_le_bytes(bytes)
    }

    pub fn add_item(&mut self, item: &Self) {
        for (lane, &value) in self.0.iter_mut().zip(&item.0) {
            *lane = lane.wrapping_add(value);
        }
    }

    pub fn remove_item(&mut self, item: &Self) {
        for (lane, &value) in self.0.iter_mut().zip(&item.0) {
            *lane = lane.wrapping_sub(value);
        }
    }

    pub fn replace_item(&mut self, old: &Self, new: &Self) {
        for ((lane, &before), &after) in self.0.iter_mut().zip(&old.0).zip(&new.0) {
            *lane = lane.wrapping_sub(before).wrapping_add(after);
        }
    }

    pub fn combine(&mut self, other: &Self) {
        self.add_item(other);
    }

    pub fn subtract(&mut self, other: &Self) {
        self.remove_item(other);
    }

    pub fn finalize(&self, domain: &str) -> ContentId {
        let mut hash = Hasher::new("blaze v2 lthash16 state 1");
        hash.part(domain.as_bytes()).update(&self.to_le_bytes()).finish()
    }
}

/// A set of content IDs. Re-expand a removed ID to keep storage at one ID per member.
#[blaze::linear]
pub struct LtHashSet {
    members: Set<ContentId>,
    state: LtHash16,
}

impl LtHashSet {
    pub const fn new() -> Self {
        Self { members: Set::new(), state: LtHash16::ZERO }
    }

    fn item(id: &ContentId) -> LtHash16 {
        LtHash16::of_item("blaze v2 lthash16 member 1", &id.0)
    }

    pub fn insert(&mut self, id: ContentId) -> bool using alloc: Alloc<'_> {
        if !self.members.insert(id) {
            return false;
        }
        self.state.add_item(&Self::item(&id));
        true
    }

    pub fn remove(&mut self, id: &ContentId) -> bool {
        if !self.members.remove(id) {
            return false;
        }
        self.state.remove_item(&Self::item(id));
        true
    }

    pub fn contains(&self, id: &ContentId) -> bool {
        self.members.contains(id)
    }

    pub fn state(&self) -> &LtHash16 {
        &self.state
    }

    pub fn finalize(&self, domain: &str) -> ContentId {
        self.state.finalize(domain)
    }

    pub fn len(&self) -> usize {
        self.members.len()
    }

    pub fn is_empty(&self) -> bool {
        self.members.is_empty()
    }

    pub fn clear(&mut self) {
        self.members.clear();
        self.state = LtHash16::ZERO;
    }
}

impl<'a> DropWith<Alloc<'a>> for LtHashSet {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'a>) {
        self.members.drop_with(alloc);
    }
}

/// A content-ID map that caches each binding's contribution for replacement and removal.
#[blaze::linear]
pub struct LtHashMap {
    entries: Map<ContentId, (ContentId, LtHash16)>,
    state: LtHash16,
}

impl LtHashMap {
    pub const fn new() -> Self {
        Self { entries: Map::new(), state: LtHash16::ZERO }
    }

    /// Returns whether the binding changed. Both IDs belong to the same framed item.
    pub fn insert(&mut self, key: ContentId, value: ContentId) -> bool using alloc: Alloc<'_> {
        let item = || LtHash16::of_parts("blaze v2 lthash16 binding 1", &[&key.0, &value.0]);
        match self.entries.entry(key) {
            Entry::Occupied(entry) => {
                let (previous, old) = entry.into_mut();
                if *previous == value {
                    return false;
                }
                let new = item();
                self.state.replace_item(old, &new);
                *previous = value;
                *old = new;
            }
            Entry::Vacant(entry) => {
                let new = item();
                entry.insert((value, new));
                self.state.add_item(&new);
            }
        }
        true
    }

    pub fn remove(&mut self, key: &ContentId) -> bool {
        let Some((_, old)) = self.entries.remove(key) else { return false };
        self.state.remove_item(&old);
        true
    }

    pub fn contains_key(&self, key: &ContentId) -> bool {
        self.entries.contains_key(key)
    }

    pub fn state(&self) -> &LtHash16 {
        &self.state
    }

    pub fn finalize(&self, domain: &str) -> ContentId {
        self.state.finalize(domain)
    }

    pub fn len(&self) -> usize {
        self.entries.len()
    }

    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    pub fn clear(&mut self) {
        self.entries.clear();
        self.state = LtHash16::ZERO;
    }
}

impl<'a> DropWith<Alloc<'a>> for LtHashMap {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'a>) {
        self.entries.drop_with(alloc);
    }
}

#[cfg(all(test, not(blaze_check)))]
mod tests {
    use blaze_own::{DropWith, testing::heap};

    use super::{ContentId, LtHash16, LtHashMap, LtHashSet};

    #[test]
    fn lane_encoding_and_wraparound() {
        assert_eq!(core::mem::size_of::<LtHash16>(), 256);
        let mut bytes = [0; LtHash16::BYTE_LEN];
        bytes[..4].copy_from_slice(&[255, 0, 255, 255]);
        let mut state = LtHash16::from_le_bytes(bytes);
        assert_eq!(state.to_le_bytes(), bytes);
        let mut ones = [0; LtHash16::BYTE_LEN];
        ones[..4].copy_from_slice(&[1, 0, 1, 0]);
        let step = LtHash16::from_le_bytes(ones);
        state.add_item(&step);
        assert_eq!(&state.to_le_bytes()[..6], &[0, 1, 0, 0, 0, 0]);
        state.remove_item(&step);
        assert_eq!(state.to_le_bytes(), bytes);
    }

    #[test]
    fn additive_group_and_fused_replacement() {
        let a = LtHash16::of_item("item", b"a");
        let b = LtHash16::of_item("item", b"b");
        let c = LtHash16::of_item("item", b"c");
        let mut ab = LtHash16::ZERO;
        ab.add_item(&a);
        ab.remove_item(&a);
        assert_eq!(ab, LtHash16::ZERO);
        ab.add_item(&a);
        ab.add_item(&b);
        let mut ba = b;
        ba.add_item(&a);
        assert_eq!(ab, ba);
        ba.remove_item(&a);
        ba.remove_item(&b);
        assert_eq!(ba, LtHash16::ZERO);

        let mut bc = b;
        bc.combine(&c);
        let mut right = a;
        right.combine(&bc);
        let mut left = ab;
        left.combine(&c);
        assert_eq!(left, right);
        left.subtract(&bc);
        assert_eq!(left, a);
        ab.replace_item(&a, &c);
        assert_eq!(ab, bc);
    }

    #[test]
    fn shuffled_thousand_items() {
        let mut order: [u64; 1000] = core::array::from_fn(|i| u64::try_from(i).unwrap());
        let digest = |items: &[u64]| {
            let mut state = LtHash16::ZERO;
            for item in items {
                state.add_item(&LtHash16::of_item("item", &item.to_le_bytes()));
            }
            state
        };
        let expected = digest(&order);
        let mut seed = 0x394b_7752_ddca_0123u64;
        for _ in 0..4 {
            for i in (1..order.len()).rev() {
                seed ^= seed << 13;
                seed ^= seed >> 7;
                seed ^= seed << 17;
                let j = seed % u64::try_from(i + 1).unwrap();
                order.swap(i, usize::try_from(j).unwrap());
            }
            assert_eq!(digest(&order), expected);
        }
    }

    #[test]
    fn domain_and_part_boundaries() {
        let a = LtHash16::of_item("a", b"bc");
        assert_ne!(a, LtHash16::of_item("b", b"bc"));
        assert_ne!(a, LtHash16::of_item("ab", b"c"));
        let tuple = LtHash16::of_parts("a", &[b"bc"]);
        assert_ne!(a, tuple);
        assert_ne!(tuple, LtHash16::of_parts("ab", &[b"c"]));
        assert_ne!(tuple, LtHash16::of_parts("a", &[b"b", b"c"]));
        assert_ne!(tuple, LtHash16::of_parts("a", &[b"bc", b""]));
        assert_ne!(LtHash16::of_parts("a", &[]), LtHash16::of_parts("a", &[b""]));
        assert_ne!(a.finalize("a"), a.finalize("b"));
    }

    #[test]
    fn single_bit_edits_change_half_the_digest_on_average() {
        let original = LtHash16::of_item("item", &[0; 32]);
        let base = original.finalize("set").0;
        let mut raw_total = 0u32;
        let mut total = 0u32;
        for bit in 0..256 {
            let mut input = [0u8; 32];
            input[bit / 8] ^= 1 << (bit % 8);
            let item = LtHash16::of_item("item", &input);
            for i in 0..LtHash16::LANES {
                raw_total += (original.0[i] ^ item.0[i]).count_ones();
            }
            let edited = item.finalize("set").0;
            assert_ne!(edited, base);
            for i in 0..32 {
                total += (base[i] ^ edited[i]).count_ones();
            }
        }
        assert!((992 * 256..=1056 * 256).contains(&raw_total), "raw changed bits {raw_total}");
        assert!((124 * 256..=132 * 256).contains(&total), "total changed bits {total}");
    }

    #[test]
    fn set_edits_match_rebuild() {
        let a = ContentId([1; 32]);
        let b = ContentId([2; 32]);
        let alloc = heap().alloc();
        with alloc = alloc {
            let mut set = LtHashSet::new();
            assert!(set.insert(a));
            assert!(set.insert(b));
            assert!(!set.insert(a));
            assert!(set.remove(&a));
            assert!(!set.remove(&a));
            assert_eq!(set.len(), 1);
            assert!(set.contains(&b));
            assert!(!set.contains(&a));
            let mut fresh = LtHashSet::new();
            assert!(fresh.insert(b));
            assert_eq!(set.state(), fresh.state());
            assert_eq!(set.finalize("set"), fresh.finalize("set"));
            set.clear();
            assert!(set.is_empty());
            assert!(set.state().is_zero());
            fresh.drop_with(alloc);
            set.drop_with(alloc);
        }
    }

    #[test]
    fn map_edits_match_rebuild_and_bind_values_to_keys() {
        let a = ContentId([1; 32]);
        let b = ContentId([2; 32]);
        let c = ContentId([3; 32]);
        let alloc = heap().alloc();
        with alloc = alloc {
            let mut map = LtHashMap::new();
            assert!(map.insert(a, b));
            assert!(map.insert(b, c));
            assert!(map.insert(c, a));
            assert!(map.insert(a, a));
            assert!(!map.insert(a, a));
            assert!(map.remove(&c));
            assert!(!map.remove(&c));
            assert_eq!(map.len(), 2);
            assert!(map.contains_key(&a));
            assert!(!map.contains_key(&c));
            let mut fresh = LtHashMap::new();
            assert!(fresh.insert(b, c));
            assert!(fresh.insert(a, a));
            assert_eq!(map.state(), fresh.state());
            assert_eq!(map.finalize("map"), fresh.finalize("map"));
            assert!(map.insert(a, c));
            assert!(map.insert(b, a));
            assert_ne!(map.state(), fresh.state());
            map.clear();
            assert!(map.is_empty());
            assert!(map.state().is_zero());
            fresh.drop_with(alloc);
            map.drop_with(alloc);
        }
    }
}

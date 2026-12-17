//! Live Stage-1 generic monomorphization exercise crate (zero `-D` hacks).
//!
//! Compiled by `mblaze` alongside all Stage-1 workspace crates in `stage1-live`
//! so generic data structures from `blaze-swiss`, `blaze-hash`, `blaze-own`,
//! `blaze-ids`, `blaze-id`, and `blaze-code` are monomorphized, linked with 0
//! symbol collisions, and executed live under ASan + UBSan.

use alloc::alloc::Global;
use blaze_code::datum::{Datum, DatumView, Place};
use blaze_hash::{FixedState, KeyHash, Map, MapOpts, SipKey};
use blaze_hash::cap::{Map as CapMap, Set as CapSet};
use blaze_ids::Domain;
use blaze_ids::bits::Bits;
use blaze_ids::key::{Field, KeyWriter};
use blaze_own::Alloc;
use blaze_own::cap::{Box as CapBox, String as CapString, Vec as CapVec};
use blaze_swiss::{Ctrl, DEAD, find, find_or_vacant, live_tag};

/// Instantiate both iterator directions here so the C driver needs no private
/// slice iterator layout or demand-generated generic symbols.
pub fn exercise_bits() -> bool {
    let words = [1u64 | (1u64 << 63), 1u64 << 5, 1u64 << 10];
    let bits: Bits<&[u64], usize> = Bits::from_words(&words[..]);
    let mut forward = bits.iter();
    let mut reverse = bits.iter();
    let expected = [0usize, 63, 69, 138];
    for i in 0..4usize {
        if forward.next() != Some(expected[i]) || reverse.next_back() != Some(expected[3 - i]) {
            return false;
        }
    }
    bits.words().len() == 3 && forward.next().is_none() && reverse.next_back().is_none()
}

static KEY_DOMAIN: Domain = Domain::new("blaze v2 key-writer 1");

/// Only a completed field may be followed by another field or a finish.
pub fn exercise_key_writer() -> bool {
    let mut a = KeyWriter::new(&KEY_DOMAIN);
    let mut b = KeyWriter::new(&KEY_DOMAIN);
    a.field(Field::new(1), "item-a");
    b.field(Field::new(1), "item-b");
    a.field(Field::new(2), "shared");
    b.field(Field::new(2), "shared");
    a.finish() != b.finish()
}

/// The live harness checks Stage 0's host selection against the native C compiler.
pub fn host_is_windows_arm64() -> bool {
    cfg!(all(windows, target_arch = "aarch64"))
}

#[derive(Clone, Copy)]
pub struct SipU64(pub SipKey);

impl KeyHash<u64> for SipU64 {
    fn hash_key(&self, key: &u64) -> u64 {
        let bytes = key.to_le_bytes();
        self.0.hash(&bytes)
    }
}

/// Exercise string and vector growth and box ownership under the same caller-provided
/// allocator. The C harness checks that all three owners release their backing slabs.
pub fn exercise_own_cap_vec_box() -> u64 using alloc: Alloc<'_> {
    let mut text = CapString::new();
    text.push_str("blaze");
    text.push_str("-own");
    let valid = text.as_str() == "blaze-own";
    text.free();
    if !valid {
        return 2;
    }
    let mut v: CapVec<u64> = CapVec::new();
    let mut i: u64 = 0;
    while i < 64 {
        v.push(i * 3 + 1);
        i += 1;
    }
    if v.len() != 64 {
        v.free();
        return 1;
    }
    let mut sum: u64 = 0;
    let mut j: usize = 0;
    while j < v.len() {
        sum += v[j];
        j += 1;
    }
    let boxed: CapBox<u64> = CapBox::new(sum);
    let out: u64 = *boxed;
    boxed.free();
    v.free();
    out
}

/// Exercise `blaze_swiss::{Ctrl<8>, find, find_or_vacant, live_tag, DEAD}`:
/// 8-slot control-word SWAR table insert, lookup, tombstone deletion (`DEAD`),
/// probe-past-tombstone verification, and re-insert into a 64-slot table.
pub fn exercise_swiss_ctrl8_probe(seed: u64) -> u64 {
    let mut ctrls = [Ctrl::<8>(0); 8];
    let mut keys = [0u64; 64];
    let mut vals = [0u64; 64];
    let groups: usize = 8;

    // Insert 40 distinct keys across 8 groups.
    let mut i: u64 = 0;
    while i < 40 {
        let k = seed ^ (i.wrapping_mul(0x9e3779b97f4a7c15));
        let h = blaze_hash::hash_plain(&k);
        let t = live_tag(h);
        match find_or_vacant::<8, usize>(
            h,
            t,
            groups,
            |g| ctrls[g],
            |at| {
                let idx = at.index();
                if keys[idx] == k { Some(idx) } else { None }
            },
        ) {
            Ok(_) => return 1,
            Err(at) => {
                let idx = at.index();
                keys[idx] = k;
                vals[idx] = i * 10 + 3;
                ctrls[at.group] = at.tagged(t);
            }
        }
        i += 1;
    }

    // Tombstone even keys with DEAD (0x80) so probes must skip past tombstones.
    i = 0;
    while i < 40 {
        if i % 2 == 0 {
            let k = seed ^ (i.wrapping_mul(0x9e3779b97f4a7c15));
            let h = blaze_hash::hash_plain(&k);
            let t = live_tag(h);
            match find::<8, (usize, usize)>(
                h,
                t,
                groups,
                |g| ctrls[g],
                |at| {
                    let idx = at.index();
                    if keys[idx] == k { Some((at.group, at.slot)) } else { None }
                },
            ) {
                Some((g, slot)) => {
                    ctrls[g] = ctrls[g].with(slot, DEAD);
                }
                None => return 2,
            }
        }
        i += 1;
    }

    // Verify all 20 deleted even keys miss and all 20 surviving odd keys hit.
    let mut sum: u64 = 0;
    i = 0;
    while i < 40 {
        let k = seed ^ (i.wrapping_mul(0x9e3779b97f4a7c15));
        let h = blaze_hash::hash_plain(&k);
        let t = live_tag(h);
        let found = find::<8, usize>(
            h,
            t,
            groups,
            |g| ctrls[g],
            |at| {
                let idx = at.index();
                if keys[idx] == k { Some(idx) } else { None }
            },
        );
        if i % 2 == 0 {
            if found.is_some() {
                return 3;
            }
        } else {
            match found {
                Some(idx) => {
                    if vals[idx] != i * 10 + 3 {
                        return 4;
                    }
                    sum += vals[idx];
                }
                None => return 5,
            }
        }
        i += 1;
    }
    sum
}

/// Exercise real heap-allocating SwissTable (`blaze_hash::cap::Map<u64, u64, FixedState>`):
/// insert 200 entries across multiple table doublings/rehashes, verify every lookup,
/// overwrite 100 entries, delete 67 entries (tombstones), insert 100 more forcing
/// rehash over tombstones, and verify all 300 keys (returns 233 on success).
pub fn exercise_swiss_cap_map() -> u64 using alloc: Alloc<'_> {
    let mut m: CapMap<u64, u64, FixedState> = CapMap::with_hasher(FixedState);

    let mut i: u64 = 0;
    while i < 200 {
        if m.insert(i, i * 10 + 7).is_some() {
            m.free();
            return 1;
        }
        i += 1;
    }
    if m.len() != 200 {
        m.free();
        return 2;
    }
    i = 0;
    while i < 200 {
        match m.get(&i) {
            Some(v) if *v == i * 10 + 7 => {}
            _ => {
                m.free();
                return 3;
            }
        }
        i += 1;
    }
    // Overwrite evens.
    i = 0;
    while i < 200 {
        if i % 2 == 0 {
            match m.insert(i, i * 100 + 1) {
                Some(old) if old == i * 10 + 7 => {}
                _ => {
                    m.free();
                    return 4;
                }
            }
        }
        i += 1;
    }
    // Delete multiples of 3.
    i = 0;
    while i < 200 {
        if i % 3 == 0 {
            if m.remove(&i).is_none() {
                m.free();
                return 5;
            }
        }
        i += 1;
    }
    // Insert 200..300 forcing growth/rehash over tombstones.
    i = 200;
    while i < 300 {
        if m.insert(i, i * 10 + 7).is_some() {
            m.free();
            return 6;
        }
        i += 1;
    }
    // Verify all 0..300.
    i = 0;
    while i < 300 {
        if i < 200 && i % 3 == 0 {
            if m.get(&i).is_some() {
                m.free();
                return 7;
            }
        } else {
            let want = if i < 200 && i % 2 == 0 { i * 100 + 1 } else { i * 10 + 7 };
            match m.get(&i) {
                Some(v) if *v == want => {}
                _ => {
                    m.free();
                    return 8;
                }
            }
        }
        i += 1;
    }
    let len = m.len() as u64;
    m.free();
    len
}

/// Exercise real SwissTable hash-set (`blaze_hash::cap::Set<u64, SipU64>`):
/// insert 120 keys, reject duplicate, remove 60 keys, verify membership (returns 60).
pub fn exercise_swiss_cap_set() -> u64 using alloc: Alloc<'_> {
    let hasher = SipU64(SipKey::new(0x1122334455667788, 0x99aabbccddeeff00));
    let mut s: CapSet<u64, SipU64> = CapSet::with_hasher(hasher);
    let mut i: u64 = 0;
    while i < 120 {
        if !s.insert(i * 17) {
            s.free();
            return 1;
        }
        i += 1;
    }
    if s.insert(17) {
        s.free();
        return 2;
    }
    i = 0;
    while i < 60 {
        if !s.remove(&(i * 34)) {
            s.free();
            return 3;
        }
        i += 1;
    }
    i = 0;
    while i < 120 {
        let key = i * 17;
        let expected = !(i % 2 == 0 && (i / 2) < 60);
        if s.contains(&key) != expected {
            s.free();
            return 4;
        }
        i += 1;
    }
    let len = s.len() as u64;
    s.free();
    len
}

/// Exercise `blaze_code::datum::{Datum, SealedDatum, DatumView}` end-to-end:
/// construct a ReadOnly datum, add bytes + an outside symbol, seal, encode into
/// a `blaze_own::Vec<u8, Alloc>`, parse back with `DatumView::read`, and verify
/// length, alignment, payload bytes, target count, and symbol name lookup.
pub fn exercise_code_datum_roundtrip() -> u64 using alloc: Alloc<'_> {
    let mut d = Datum::new_in(Place::ReadOnly, 3, alloc);
    d.bytes.push(0xde);
    d.bytes.push(0xad);
    d.bytes.push(0xbe);
    d.bytes.push(0xef);
    let _idx = d.outside("blaze_live_sym");
    let sealed = match d.seal() {
        Ok(s) => s,
        Err(_) => return 1,
    };
    let mut encoded: blaze_own::Vec<u8, Alloc<'_>> = blaze_own::Vec::new_in(alloc);
    sealed.encode(&mut encoded);
    let view = match DatumView::read(encoded.as_slice()) {
        Ok(v) => v,
        Err(_) => return 2,
    };
    if view.len() != 4 {
        return 3;
    }
    if view.align() != 8 {
        return 4;
    }
    if view.targets() != 1 {
        return 5;
    }
    let payload = view.bytes();
    if payload.len() != 4 || payload[0] != 0xde || payload[1] != 0xad || payload[2] != 0xbe || payload[3] != 0xef {
        return 6;
    }
    let sym = blaze_code::record::Symbol::of_name("blaze_live_sym");
    match view.name(sym) {
        Some(name) if name == "blaze_live_sym" => 42,
        _ => 7,
    }
}

/// Check owning types release their backing allocations on scope exit.
pub fn exercise_owning_box_map() -> bool {
    let boxed: blaze_own::Box<u64, Global> = blaze_own::Box::new_in(42u64, Global);
    let mut map: Map<u64, u64, FixedState, Global> =
        Map::new(MapOpts { hasher: FixedState, alloc: Global, capacity: None });
    if *boxed != 42 || map.insert(7u64, *boxed).is_some() {
        return false;
    }
    match map.get(&7u64) {
        Some(value) if *value == 42 => {}
        _ => return false,
    }
    match map.remove(&7u64) {
        Some(42) => map.get(&7u64).is_none(),
        _ => false,
    }
}

pub fn exercise_sip_hash_one() -> bool {
    let key = SipKey::new(0x0706050403020100, 0x0f0e0d0c0b0a0908);
    let hash = key.hash_one(&42u64);
    hash != 0 && hash == key.hash_one(&42u64)
}

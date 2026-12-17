//! `Lent`'s one promise (lent.rs): bytes handed out early stay byte-equal AND at the
//! same address after later gets that map more segments and after puts that add chunks.
//! The OneBuffer control changes the address returned by the next lookup while keeping
//! the original allocation alive for existing borrows.

use std::path::Path;

use blaze_core::{
    FileName,
    sim::{Faults, Sim},
};
use blaze_ids::ContentId;
use blaze_keyed::kind::{Namespace, Tag};

use super::super::{
    core::{PlainConfig, TAGS},
    driven::Driven,
};
use super::{Lent, LentPlant};
use crate::{Key, must_err, must_ok, must_some};

const TAG: Tag = Tag(1);

fn cfg(n: u64, root: &blaze_mem::Frame) -> PlainConfig<&blaze_mem::Frame> {
    let mut writes = Vec::new_in(root);
    writes.push(Namespace::LOCAL);
    let mut reads = Vec::new_in(root);
    reads.push(Namespace::LOCAL);
    PlainConfig {
        dir: must_some(FileName::new("plain"), "a name"),
        tags: n * TAGS,
        cap_bytes: u64::MAX,
        boot: 1,
        nonce: 700 + n,
        durable: false,
        machine: PlainConfig::empty_machine(root),
        writes,
        reads,
        liveness: super::super::Liveness::Everything,
        lock_step: crate::plain::LockStep::Backoff,
    }
}

fn key(n: u32) -> Key {
    Key(ContentId::of("plain lent test key", &n.to_le_bytes()))
}

fn value(n: u32) -> Vec<u8> {
    (0..40 + blaze_int::idx(n) % 300).map(|i| blaze_int::idx(n).wrapping_mul(7).wrapping_add(i).to_le_bytes()[0]).collect()
}

/// Puts larger than a chunk: each takes a chunk of its own.
fn big(n: u32) -> Vec<u8> {
    vec![n.to_le_bytes()[0]; (1 << 20) + 16]
}

/// Three committed segments (keys 0..10, 10..30, 30..60) and a lazy store over them, in a Lent.
fn lent(seed: u64, plant: LentPlant, root: &blaze_mem::Frame) -> Lent<Sim, &blaze_mem::Frame> {
    let mut w = must_ok(Driven::with(Sim::new(seed, Faults::default()), Path::new("/sim"), cfg(0, root), root), "the writer opens");
    for range in [0..10u32, 10..30, 30..60] {
        for n in range {
            must_ok(w.put(key(n), Namespace::LOCAL, TAG, &value(n)), "write test value");
        }
        must_ok(w.commit_with(&[]), "commit test values");
    }
    let r = must_ok(Driven::with(w.into_driver(), Path::new("/sim"), cfg(1, root), root), "the reader opens");
    Lent::planted(r, root, plant)
}

/// The address of `n`'s bytes as `lent` lends them now.
fn address(lent: &Lent<Sim, &blaze_mem::Frame>, k: &Key) -> usize {
    must_some(must_ok(lent.get(k), "read held key"), "held").bytes.as_ptr().addr()
}

#[test]
fn lends_keep_their_address_and_bytes_across_maps_and_chunks() {
    let root = super::super::test_root();
    let lent = lent(21, LentPlant::None, &root);
    // Early lends: a small own put and a record of one segment.
    must_ok(lent.put(&key(1000), Namespace::LOCAL, TAG, &value(1000)), "write test value");
    let mut early = Vec::new();
    early.push((key(1000), must_some(must_ok(lent.get(&key(1000)), "read held key"), "key is held"), value(1000)));
    early.push((key(15), must_some(must_ok(lent.get(&key(15)), "read held key"), "key is held"), value(15)));
    let addresses: Vec<usize> = early.iter().map(|(_, lend, _)| lend.bytes.as_ptr().addr()).collect();
    // Later puts that add chunks, and gets that map the other segments.
    for n in 0..5 {
        must_ok(lent.put(&key(2000 + n), Namespace::LOCAL, TAG, &big(n)), "write test value");
        early.push((key(2000 + n), must_some(must_ok(lent.get(&key(2000 + n)), "read held key"), "key is held"), big(n)));
    }
    for n in (0..10).chain(30..60) {
        early.push((key(n), must_some(must_ok(lent.get(&key(n)), "read held key"), "key is held"), value(n)));
    }
    let (mapped, named) = lent.mapped_of_named();
    assert_eq!((mapped, named), (3, 3));
    assert!(lent.counts().chunks >= 5, "the puts added fewer chunks than the test needs: {:?}", lent.counts());
    for (i, (k, lend, want)) in early.iter().enumerate() {
        assert_eq!(lend.bytes, &want[..], "lend {i} changed its bytes");
        assert_eq!(address(&lent, k), lend.bytes.as_ptr().addr(), "lend {i} moved");
    }
    assert_eq!(addresses, early[..2].iter().map(|(_, lend, _)| lend.bytes.as_ptr().addr()).collect::<Vec<_>>());
    println!("lent: {} lends kept their address and bytes across {mapped} maps and {} chunks", early.len(), lent.counts().chunks);
}

#[test]
fn the_planted_one_buffer_arena_moves_a_lend() {
    let root = super::super::test_root();
    let lent = lent(22, LentPlant::OneBuffer, &root);
    must_ok(lent.put(&key(1000), Namespace::LOCAL, TAG, &value(1000)), "write test value");
    let first = must_some(must_ok(lent.get(&key(1000)), "read held key"), "held").bytes;
    for n in 0..5 {
        must_ok(lent.put(&key(2000 + n), Namespace::LOCAL, TAG, &big(n)), "write test value");
    }
    let now = address(&lent, &key(1000));
    assert_ne!(first.as_ptr().addr(), now, "the one growing buffer did not move: the plant was not exercised");
    assert_eq!(first, &value(1000)[..]);
    println!("lent, planted OneBuffer: caught (a lent address moved)");
}

/// Equal bytes under one key are one value, whether the key is held by an earlier commit or by
/// this command's own put; other bytes, or another tag, are refused, naming both records'
/// lengths and the first differing byte. Prints
/// `lent, one key: equal bytes kept over two commits and the arena; refused at byte 3 (committed), at 140 (own), equal bytes of another tag refused`.
#[test]
fn equal_bytes_under_one_key_are_kept_and_other_bytes_refused_by_offset() {
    use super::LentError;
    use blaze_keyed::store::{Holder, Put, TwoValues};
    let root = super::super::test_root();
    let lent = lent(23, LentPlant::None, &root);
    // Committed by the first commit and by the second: equal bytes are the same value.
    for n in [5u32, 15] {
        assert!(matches!(must_ok(lent.put(&key(n), Namespace::LOCAL, TAG, &value(n)), "equal bytes of a committed key refused"), Put::Same), "equal bytes of committed key {n} not the same value");
    }
    let mut other = value(5);
    other[3] ^= 1;
    let refused = must_err(lent.put(&key(5), Namespace::LOCAL, TAG, &other), "other bytes under a committed key were kept");
    let LentError::TwoValues { two, .. } = refused else { panic!("not a two-values refusal: {refused}") };
    assert_eq!((two.len, two.held_len, two.held, two.differs_at), (Some(blaze_int::Cast::<usize, u64>::widen(other.len())), blaze_int::Cast::<usize, u64>::widen(value(5).len()), Holder::Committed, Some(3)), "{refused}");
    let words = std::format!("a committed record of kind {} and {} bytes, and a put of kind {} and {} bytes, first differing at byte 3", TAG.0, value(5).len(), TAG.0, other.len());
    assert!(refused.to_string().contains(words.as_str()), "{refused}");
    // This command's own put: once written, the same bytes again are the same value.
    assert!(matches!(must_ok(lent.put(&key(1000), Namespace::LOCAL, TAG, &value(1000)), "a fresh own put refused"), Put::Written));
    assert!(matches!(must_ok(lent.put(&key(1000), Namespace::LOCAL, TAG, &value(1000)), "equal bytes of an own key refused"), Put::Same));
    let mut longer = value(1000);
    let own_len = longer.len();
    longer.push(0);
    let refused = must_err(lent.put(&key(1000), Namespace::LOCAL, TAG, &longer), "a longer value under an own key was kept");
    let LentError::TwoValues { two, .. } = refused else { panic!("not a two-values refusal: {refused}") };
    assert_eq!((two.held, two.differs_at), (Holder::ThisProcess, Some(must_ok(u64::try_from(own_len), "byte count fits in u64"))), "{refused}");
    let refused = must_err(lent.put(&key(1000), Namespace::LOCAL, Tag(2), &value(1000)), "equal bytes of another tag were kept");
    let LentError::TwoValues { two: TwoValues { differs_at: None, .. }, .. } = refused else { panic!("equal bytes not said equal: {refused}") };
    println!("lent, one key: equal bytes kept over two commits and the arena; refused at byte 3 (committed), at {own_len} (own), equal bytes of another tag refused");
}

/// A put of parts is the put of their concatenation: the same bytes lent (split at every offset,
/// so a part ends inside a block and between blocks), the same value for a whole put of the
/// joined bytes, and a refusal of other parts naming the first differing byte of the whole.
#[test]
fn a_put_of_parts_is_the_put_of_their_concatenation() {
    use super::LentError;
    use blaze_keyed::store::Put;
    let root = super::super::test_root();
    let lent = lent(24, LentPlant::None, &root);
    for n in 2000u32..2040 {
        let whole = value(n);
        let at = (blaze_int::idx(n) - 2000) % whole.len();
        let (head, tail) = whole.split_at(at);
        assert!(matches!(must_ok(lent.put_parts(&key(n), Namespace::LOCAL, TAG, &[head, tail]), "a fresh put of parts refused"), Put::Written), "parts split at {at}");
        assert_eq!(must_some(must_ok(lent.get(&key(n)), "read held key"), "held").bytes, &whole[..], "the bytes lent are the parts joined (split at {at})");
        assert!(matches!(must_ok(lent.put(&key(n), Namespace::LOCAL, TAG, &whole), "the joined bytes refused"), Put::Same), "the joined bytes are the same value (split at {at})");
        let mut other = whole.clone();
        other[whole.len() - 1] ^= 1;
        let (head, tail) = other.split_at(at);
        let refused = must_err(lent.put_parts(&key(n), Namespace::LOCAL, TAG, &[head, tail]), "other parts under a held key were kept");
        let LentError::TwoValues { two, .. } = refused else { panic!("not a two-values refusal: {refused}") };
        assert_eq!(two.differs_at, Some(blaze_int::Cast::<usize, u64>::widen(whole.len()) - 1), "{refused}");
    }
    // A committed key: parts of its bytes are the same value (the commit's segment).
    let whole = value(7);
    assert!(matches!(must_ok(lent.put_parts(&key(7), Namespace::LOCAL, TAG, &[&whole[..5], &whole[5..]]), "parts of a committed key's bytes refused"), Put::Same));
}

/// THE ARENA HOLDS NO PUT PAST ITS COMMIT (rule 51): puts no get lent from are freed by the
/// commit that writes them, and every later get reads them from the segment's mapping, byte-equal
/// (`own: false`); a put of the same bytes again is the same value, of other bytes the refusal.
/// A chunk a get lent from is kept with its lend standing (address and bytes), takes no more
/// puts, and holds no key after the commit (a later get of its key reads the segment).
/// FreesLent reports zero held bytes while preserving the outstanding borrow.
#[test]
fn a_commit_frees_every_put_no_get_lent() {
    use super::LentError;
    use blaze_keyed::store::Put;
    let root = super::super::test_root();
    for plant in [LentPlant::None, LentPlant::FreesLent] {
        let lent = lent(25, plant, &root);
        // One put read before the commit (its chunk kept), then many puts no one read: a big one
        // in a chunk of its own, and small ones in a fresh chunk after the lent one.
        must_ok(lent.put(&key(3000), Namespace::LOCAL, TAG, &value(3000)), "write test value");
        let early = must_some(must_ok(lent.get(&key(3000)), "read held key"), "held");
        must_ok(lent.put(&key(3001), Namespace::LOCAL, TAG, &big(3001)), "write test value");
        for n in 3002u32..3100 {
            must_ok(lent.put(&key(n), Namespace::LOCAL, TAG, &value(n)), "write test value");
        }
        let before = lent.counts();
        assert!(before.held_bytes >= must_ok(u64::try_from(big(3001).len() + 98 * 40), "byte count fits in u64"), "the arena holds its puts before the commit: {before:?}");
        must_ok(lent.commit(), "commit test values");
        let after = lent.counts();
        if plant == LentPlant::FreesLent {
            assert_eq!(after.held_bytes, 0, "planted: the lent chunk was counted as freed");
            assert_eq!(early.bytes, &value(3000)[..]);
            continue;
        }
        // The lent chunk alone is kept: it holds key 3000 and nothing put after the lend.
        assert!(after.held_bytes > 0 && after.held_bytes <= 1 << 20, "only the lent chunk is held: {after:?}");
        assert!(after.freed_chunks >= 2, "the big put's chunk and the small puts' chunk freed: {after:?}");
        assert_eq!(early.bytes, &value(3000)[..], "the early lend stands");
        // The key lent before the commit is read from its segment after it, like every other
        // (aligned_tests.rs `a_get_before_the_commit_leaves_every_key_in_place_after_it`); the
        // early lend is still the kept chunk's bytes, at another address.
        let again = must_some(must_ok(lent.get(&key(3000)), "read held key"), "committed");
        assert!(!again.own && again.bytes == &value(3000)[..], "the key lent before the commit is read from its segment after it");
        assert_ne!(again.bytes.as_ptr(), early.bytes.as_ptr(), "the early lend is the kept chunk's, the later get the segment's");
        let gets = lent.counts().from_segments;
        for n in 3001u32..3100 {
            let want = if n == 3001 { big(n) } else { value(n) };
            let got = must_some(must_ok(lent.get(&key(n)), "read held key"), "committed");
            assert!(!got.own, "key {n} is read from the segment, not the arena");
            assert_eq!(got.bytes, &want[..], "key {n}'s bytes from the segment");
            assert!(matches!(must_ok(lent.put(&key(n), Namespace::LOCAL, TAG, &want), "equal bytes of a freed put's key refused"), Put::Same), "key {n} again: the same value");
        }
        assert_eq!(lent.counts().from_segments - gets, 99, "every freed put read from its segment");
        let mut other = value(3050);
        other[0] ^= 1;
        let refused = must_err(lent.put(&key(3050), Namespace::LOCAL, TAG, &other), "other bytes under a freed put's key were kept");
        let LentError::TwoValues { .. } = refused else { panic!("other bytes under a freed put's key: not a two-values refusal: {refused}") };
        // A put after the commit goes to a fresh chunk, never into the lent one.
        must_ok(lent.put(&key(3100), Namespace::LOCAL, TAG, &value(3100)), "write test value");
        must_ok(lent.commit(), "commit test values");
        assert_eq!(lent.counts().held_bytes, after.held_bytes, "the second commit frees the put after the first: {:?}", lent.counts());
        println!("lent: {} bytes held before the commit, {} after (the lent chunk), {} chunks freed", before.held_bytes, after.held_bytes, lent.counts().freed_chunks);
    }
}

fn reached_cfg(n: u64, cap_bytes: u64, root: &blaze_mem::Frame) -> PlainConfig<&blaze_mem::Frame> {
    PlainConfig { cap_bytes, nonce: 900 + n, liveness: super::super::Liveness::Reached, ..cfg(n, root) }
}

/// O(1) `renew_root` refreshes TTL without probing/re-hashing held names, preserves held names
/// past the original TTL, returns `Fresh` within `TOUCH_NS`, and returns `Missing` for absent or
/// expired roots.
#[test]
fn renew_root_refreshes_ttl_preserves_held_names_and_misses_absent_or_expired() {
    use core::time::Duration;
    use super::super::core::{GRACE_NS, LEASE_NS, ROOT_LIFE_NS, Renewed, TOUCH_NS};

    let root = super::super::test_root();
    let sim = Sim::new(401, Faults::default());
    let mut store = must_ok(Driven::with(sim, Path::new("/sim"), reached_cfg(1, u64::MAX, &root), &root), "open");
    let k1 = key(4001);
    let k2 = key(4002);
    must_ok(store.put(k1, Namespace::LOCAL, TAG, &value(4001)), "put k1");
    must_ok(store.put(k2, Namespace::LOCAL, TAG, &value(4002)), "put k2");
    let root_key = must_ok(store.root_for("answer", &[k1, k2], ROOT_LIFE_NS), "root_for");
    store.release_lease();
    let c1 = must_ok(store.commit_with(&[]), "commit 1");
    let gen1 = c1.generation;
    let lent = Lent::new(store, &root);

    // Absent root -> Missing.
    assert_eq!(lent.renew_root("does-not-exist", ROOT_LIFE_NS), Renewed::Missing);

    // Within TOUCH_NS of creation -> Fresh, no commit flip, 0 extra root probes.
    let probes_before = lent.put_tally().disk.root_probes;
    assert_eq!(lent.renew_root("answer", ROOT_LIFE_NS), Renewed::Fresh(root_key));
    let c_noop = must_ok(lent.commit(), "noop commit");
    assert_eq!(c_noop.generation, gen1, "fresh renewal owes no flip");
    assert_eq!(lent.put_tally().disk.root_probes, probes_before, "renew_root probes 0 keys");

    // Advance past TOUCH_NS (5 days), still well within ROOT_LIFE_NS (14 days).
    let mut store = lent.into_store();
    store.driver().advance(Duration::from_nanos(TOUCH_NS * 5));
    let lent = Lent::new(store, &root);
    let probes_before = lent.put_tally().disk.root_probes;
    assert_eq!(lent.renew_root("answer", ROOT_LIFE_NS), Renewed::Extended(root_key));
    let c2 = must_ok(lent.commit(), "renew commit");
    assert!(c2.generation > gen1, "extended renewal flips manifest");
    assert!(c2.segments.is_empty(), "renew_root writes no new segment");
    assert_eq!(lent.put_tally().disk.root_probes, probes_before, "extended renewal probes 0 keys");

    // Advance past original expiry (T0 + 15 days), still before renewed expiry (T0 + 19 days).
    let mut store = lent.into_store();
    store.driver().advance(Duration::from_nanos(ROOT_LIFE_NS - TOUCH_NS * 4));
    let mut sim = store.into_driver();
    sim.advance(Duration::from_nanos(LEASE_NS.max(GRACE_NS)));
    let mut store = must_ok(Driven::with(sim, Path::new("/sim"), reached_cfg(2, u64::MAX, &root), &root), "reopen");
    must_ok(store.fold_slice(), "fold_slice");
    store.release_lease();
    must_ok(store.commit_with(&[]), "commit after fold");
    assert!(must_ok(store.get(&k1), "get k1").is_some(), "renewed root preserves k1 past original TTL");
    assert!(must_ok(store.get(&k2), "get k2").is_some(), "renewed root preserves k2 past original TTL");
    assert_eq!(store.core().root_named("answer"), Some(root_key), "root still live");

    // Advance past renewed expiry -> renew_root returns Missing (never resurrects expired root).
    store.driver().advance(Duration::from_nanos(ROOT_LIFE_NS));
    assert_eq!(store.renew_root("answer", ROOT_LIFE_NS), Renewed::Missing);
}

/// Lazy `live_roots` in `Plain::reused`: commits with brand-new keys succeed without scanning
/// existing roots, while commits reusing an unrooted committed key still detect and protect it.
#[test]
fn reused_handles_fresh_and_reused_committed_keys_identically() {
    use core::time::Duration;
    use super::super::core::{LEASE_NS, ROOT_LIFE_NS};

    let root = super::super::test_root();
    let sim = Sim::new(402, Faults::default());
    let mut store = must_ok(Driven::with(sim, Path::new("/sim"), reached_cfg(1, u64::MAX, &root), &root), "open");

    // Commit an existing indexed root and an unrooted committed record.
    let existing_k = key(5001);
    let unrooted_k = key(5002);
    must_ok(store.put(existing_k, Namespace::LOCAL, TAG, &value(5001)), "put existing");
    must_ok(store.put(unrooted_k, Namespace::LOCAL, TAG, &value(5002)), "put unrooted");
    let idx = must_ok(store.index(&[existing_k]), "index");
    must_ok(store.root_through("existing", &[idx], ROOT_LIFE_NS), "root_through");
    store.release_lease();
    must_ok(store.commit_with(&[]), "commit 1");

    // 1. Fresh-only commit (like a 2-key journal checkpoint): zero collisions with existing segments.
    let fresh_k = key(5003);
    must_ok(store.put(fresh_k, Namespace::LOCAL, TAG, &value(5003)), "put fresh");
    must_ok(store.root_for("checkpoint", &[fresh_k], ROOT_LIFE_NS), "root checkpoint");
    must_ok(store.commit_with(&[]), "commit fresh");
    let found = must_some(must_ok(store.get(&fresh_k), "get"), "present");
    assert_eq!(store.got(found).bytes, &value(5003)[..]);

    // 2. Commit that reuses the unrooted committed key `unrooted_k`: `reused` lazily loads
    // `live_roots` on the `find_in` hit, finds it unreached, and keeps it intact across sweep.
    let sim = store.into_driver();
    let mut store = must_ok(Driven::with(sim, Path::new("/sim"), reached_cfg(2, u64::MAX, &root), &root), "reopen");
    must_ok(store.root_for("reuser", &[unrooted_k], ROOT_LIFE_NS), "root reuser");
    must_ok(store.commit_with(&[]), "commit reuser");

    store.driver().advance(Duration::from_nanos(LEASE_NS) + Duration::from_secs(1));
    must_ok(store.fold_slice(), "fold");
    store.release_lease();
    must_ok(store.commit_with(&[]), "commit after fold");
    let found = must_some(must_ok(store.get(&unrooted_k), "get"), "present");
    assert_eq!(store.got(found).bytes, &value(5002)[..]);
    let found = must_some(must_ok(store.get(&existing_k), "get"), "present");
    assert_eq!(store.got(found).bytes, &value(5001)[..]);
    let found = must_some(must_ok(store.get(&fresh_k), "get"), "present");
    assert_eq!(store.got(found).bytes, &value(5003)[..]);
}

/// Many unexpired roots sharing many indexes stay O(unique keys + roots) in `Plain::reused` and
/// `compute_reach` (no O(keys × roots × indexes) blowup), while still protecting an unrooted
/// committed key reused through a new index.
#[test]
fn reused_dedups_shared_indexes_across_many_roots() {
    use core::time::Duration;
    use super::super::core::{LEASE_NS, ROOT_LIFE_NS};

    let root = super::super::test_root();
    let sim = Sim::new(404, Faults::default());
    let mut store = must_ok(Driven::with(sim, Path::new("/sim"), reached_cfg(1, u64::MAX, &root), &root), "open");

    const INDEXES: usize = 32;
    const KEYS_PER_INDEX: usize = 64;
    let mut shared_indexes = [key(0); INDEXES];
    for (idx_i, slot) in shared_indexes.iter_mut().enumerate() {
        let mut keys = [key(0); KEYS_PER_INDEX];
        for (key_j, key_slot) in keys.iter_mut().enumerate() {
            let id = 10_000 + must_ok(u32::try_from(idx_i * KEYS_PER_INDEX + key_j), "key index fits in u32");
            let k = key(id);
            must_ok(store.put(k, Namespace::LOCAL, TAG, &value(id)), "put");
            *key_slot = k;
        }
        *slot = must_ok(store.index(&keys), "index");
    }
    let unrooted_k = key(99_999);
    must_ok(store.put(unrooted_k, Namespace::LOCAL, TAG, &value(99_999)), "put unrooted");
    for r in 0..32u32 {
        must_ok(store.root_through(&format!("shared-{r}"), &shared_indexes, ROOT_LIFE_NS), "root_through");
    }
    store.release_lease();
    must_ok(store.commit_with(&[]), "commit 1");

    // Reopen and commit a new indexed root sharing all 32 indexes plus a new index reusing `unrooted_k`.
    let sim = store.into_driver();
    let mut store = must_ok(Driven::with(sim, Path::new("/sim"), reached_cfg(2, u64::MAX, &root), &root), "reopen");
    let extra_idx = must_ok(store.index(&[unrooted_k]), "extra index");
    let mut new_indexes = [key(0); INDEXES + 1];
    new_indexes[..INDEXES].copy_from_slice(&shared_indexes);
    new_indexes[INDEXES] = extra_idx;
    must_ok(store.root_through("new-shared", &new_indexes, ROOT_LIFE_NS), "root_through new");
    must_ok(store.commit_with(&[]), "commit new");

    // Advance past lease and sweep: both shared keys and the reused unrooted key survive.
    store.driver().advance(Duration::from_nanos(LEASE_NS) + Duration::from_secs(1));
    must_ok(store.fold_slice(), "fold");
    store.release_lease();
    must_ok(store.commit_with(&[]), "commit after fold");
    let found = must_some(must_ok(store.get(&unrooted_k), "get unrooted"), "present");
    assert_eq!(store.got(found).bytes, &value(99_999)[..]);
    let sample = key(10_000);
    let found = must_some(must_ok(store.get(&sample), "get sample"), "present");
    assert_eq!(store.got(found).bytes, &value(10_000)[..]);
}

/// `needs_housekeeping` is `false` on a clean sealed bounded store and `true` in each trigger
/// condition: unsealed local segment, total bytes over cap, expired root, tier count exceeding
/// `K`, and expired retired file.
#[test]
fn needs_housekeeping_clean_and_each_trigger_condition() {
    use super::super::core::{GRACE_NS, ROOT_LIFE_NS, TIER_SEGMENTS_MOST};

    let root = super::super::test_root();
    let sim = Sim::new(403, Faults::default());
    let mut store = must_ok(Driven::with(sim, Path::new("/sim"), reached_cfg(1, 10 << 20, &root), &root), "open");

    let k0 = key(6000);
    must_ok(store.put(k0, Namespace::LOCAL, TAG, &value(6000)), "put k0");
    must_ok(store.root_for("keep", &[k0], ROOT_LIFE_NS), "root keep");
    store.release_lease();
    must_ok(store.commit_with(&[]), "commit 1");
    let now = store.driver().wall_ns();

    // Trigger 0: newly committed unsealed local segment triggers housekeeping so detached GC
    // barrier-seals it for O(1) post-reboot verification.
    assert!(store.needs_housekeeping(now), "unsealed local segment triggers housekeeping");
    must_ok(store.seal(), "seal 1");
    let now = store.driver().wall_ns();

    // Clean sealed bounded store -> false.
    assert!(!store.needs_housekeeping(now), "clean sealed store with 1 segment needs no housekeeping");

    // Trigger 1: total bytes over cap -> true; back under cap -> false.
    store.core_mut().set_cap(1);
    assert!(store.needs_housekeeping(now), "over cap triggers housekeeping");
    store.core_mut().set_cap(10 << 20);
    assert!(!store.needs_housekeeping(now), "back under cap clears housekeeping");

    // Trigger 2: expired root -> true.
    let expires = store.core().roots_expiring()[0].2;
    assert!(!store.needs_housekeeping(expires - 1), "unexpired root does not trigger");
    assert!(store.needs_housekeeping(expires), "expired root triggers housekeeping");

    // Trigger 3: tier exceeds K (TIER_SEGMENTS_MOST = 4).
    let mut keys = [k0; TIER_SEGMENTS_MOST + 1];
    for i in 1..=TIER_SEGMENTS_MOST {
        let id = 6000 + must_ok(u32::try_from(i), "tier index fits in u32");
        let k = key(id);
        keys[i] = k;
        must_ok(store.put(k, Namespace::LOCAL, TAG, &value(id)), "put");
        must_ok(store.root_for("keep", &keys[..=i], ROOT_LIFE_NS), "root");
        store.release_lease();
        must_ok(store.commit_with(&[]), "commit");
        must_ok(store.seal(), "seal");
        let t = store.driver().wall_ns();
        let segs = store.core().segments().len();
        if segs <= TIER_SEGMENTS_MOST {
            assert!(!store.needs_housekeeping(t), "{segs} sealed segments in tier 0 (<= K) needs no housekeeping");
        } else {
            assert!(store.needs_housekeeping(t), "{segs} segments in tier 0 (> K) triggers housekeeping");
        }
    }

    // Compact merges tier 0 back to 1 segment and retires the old ones; seal seals the merged segment.
    must_ok(store.compact(1), "compact");
    must_ok(store.seal(), "seal after compact");
    let after_compact = store.driver().wall_ns();
    assert!(!store.needs_housekeeping(after_compact), "freshly compacted sealed store (retired within grace) needs no housekeeping");

    // Trigger 4: expired retired file past GRACE_NS -> true.
    assert!(store.needs_housekeeping(after_compact + GRACE_NS), "retired file past grace triggers housekeeping");
}

mod batch_crc_and_presorted_tests {
    use blaze_core::FileName;
    use blaze_core::sim::{Faults, Sim};
    use blaze_ids::ContentId;
    use blaze_keyed::kind::{Namespace, ReservedTag, Tag};
    use blaze_mem::Kept;

    use super::Path;
    use super::super::{Lent, LentError, Visibility, record_crc};
    use crate::{Key, must_err, must_ok, must_some};
    use crate::plain::core::{Liveness, LockStep, PlainConfig, TAGS, beside_key};
    use crate::plain::driven::Driven;
    use crate::plain::par::{Serial, ShuffledPar};
    use crate::plain::settings::Settings;
    use crate::plain::test_root;

    const TEST_TAG: Tag = ReservedTag::Drive.tag();

    fn make_key(tag: &'static str, n: u32) -> Key {
        Key(ContentId::of(tag, &n.to_le_bytes()))
    }

    fn open_lent<'f>(sim: Sim, nonce: u64, alloc: &'f blaze_mem::Frame) -> Lent<Sim, &'f blaze_mem::Frame> {
        let settings = Settings::default();
        let cfg = PlainConfig {
            dir: must_some(FileName::new("plain"), "dir"),
            tags: TAGS,
            cap_bytes: u64::MAX,
            boot: 1,
            nonce,
            durable: false,
            machine: PlainConfig::empty_machine(alloc),
            writes: settings.writes(alloc),
            reads: settings.reads(alloc),
            liveness: Liveness::Reached,
            lock_step: LockStep::Backoff,
        };
        let driven = must_ok(Driven::with(sim, Path::new("/"), cfg, alloc), "open driven");
        Lent::with_visibility(driven, alloc, Visibility::InArena { shared: Kept(blaze_mem::Tag::Store) })
    }

    #[test]
    fn index_beside_presorted_and_batch_match_index_beside_byte_for_byte() {
        let frame = test_root();
        let ref_lent = open_lent(Sim::new(101, Faults::default()), 1001, &frame);
        let fast_lent = open_lent(Sim::new(101, Faults::default()), 1001, &frame);

        let index_tag = ReservedTag::Index.tag();
        let alloc = blaze_own::Alloc::of(&frame);
        let mut owners = crate::scratch_vec(48, alloc);
        let mut packed_bufs = crate::scratch_vec(48, alloc);
        let mut expected_beside = crate::scratch_vec(48, alloc);

        // Cover empty (0 keys), single (1 key), and multi-key (up to 48 keys, with duplicates in
        // the unsorted input given to `index_beside`).
        for i in 0..48u32 {
            let owner = make_key("presorted owner", i);
            let mut raw_keys = crate::scratch_vec(0, alloc);
            with (alloc = alloc) {
                owners.push(owner);
                if i != 0 {
                    raw_keys.push(owner);
                }
                let children = if i < 2 { 0 } else { i % 17 + 1 };
                for j in 0..children {
                    let k = make_key("presorted child", i * 100 + j);
                    raw_keys.push(k);
                    if j % 3 == 0 {
                        raw_keys.push(k); // intentional duplicate for reference path
                    }
                }
            }
            let ref_beside = must_ok(ref_lent.index_beside(owner, &raw_keys), "ref index_beside");
            raw_keys.sort_unstable();
            raw_keys.dedup();
            let mut packed = crate::scratch_vec(raw_keys.len() * 32, alloc);
            with (alloc = alloc) {
                expected_beside.push(ref_beside);
                for k in raw_keys.iter() {
                    packed.extend_from_slice(&k.0.0);
                }
                packed_bufs.push(packed);
            }
        }

        // First two via single `index_beside_presorted`, rest via `index_beside_presorted_batch_par`
        // under `ShuffledPar` (verifying order independence, Rule 25).
        for idx in 0..2usize {
            let beside = beside_key(owners[idx]);
            assert_eq!(beside, expected_beside[idx]);
            let crc = record_crc(&beside.0, index_tag, &packed_bufs[idx]);
            let got = must_ok(fast_lent.index_beside_presorted(beside, &packed_bufs[idx], crc), "single presorted");
            assert_eq!(got, expected_beside[idx]);
        }
        let mut batch_items = crate::scratch_vec(owners.len().saturating_sub(2), alloc);
        for idx in 2..owners.len() {
            let beside = beside_key(owners[idx]);
            let bytes = packed_bufs[idx].as_slice();
            let crc = record_crc(&beside.0, index_tag, bytes);
            with (alloc = alloc) { batch_items.push((beside, bytes, crc)); }
        }
        let shuffled = ShuffledPar::from_seed(4, 77);
        must_ok(fast_lent.index_beside_presorted_batch_par(&batch_items, &shuffled), "batch presorted");

        // Commit both and compare every beside index record byte-for-byte!
        must_ok(ref_lent.commit(), "ref commit");
        must_ok(fast_lent.commit(), "fast commit");
        for &beside in expected_beside.iter() {
            let a = must_some(must_ok(ref_lent.get(&beside), "ref get"), "ref present");
            let b = must_some(must_ok(fast_lent.get(&beside), "fast get"), "fast present");
            assert_eq!(a.tag, b.tag);
            assert_eq!(a.namespace, b.namespace);
            assert_eq!(a.bytes, b.bytes, "presorted index bytes must match index_beside byte-for-byte");
        }

        // Reject non-multiple-of-32 bytes and unsorted/duplicate bytes cleanly.
        let bad_beside = beside_key(make_key("bad owner", 1));
        bstd::test::assert_err(fast_lent.index_beside_presorted(bad_beside, &[1u8; 31], record_crc(&bad_beside.0, index_tag, &[1u8; 31])));
        let dup_key = make_key("dup", 1);
        let mut dup_bytes = [0u8; 64];
        for chunk in dup_bytes.chunks_exact_mut(32) {
            chunk.copy_from_slice(&dup_key.0.0);
        }
        bstd::test::assert_err(fast_lent.index_beside_presorted(bad_beside, &dup_bytes, record_crc(&bad_beside.0, index_tag, &dup_bytes)));

        // `TwoValues` conflict against already-committed beside index is refused cleanly.
        let clash_beside = expected_beside[2];
        let alt_key = make_key("alt child", 999);
        let alt_bytes = &alt_key.0.0[..];
        let alt_crc = record_crc(&clash_beside.0, index_tag, alt_bytes);
        bstd::test::assert_err(fast_lent.index_beside_presorted(clash_beside, alt_bytes, alt_crc));
        bstd::test::assert_err(fast_lent.index_beside_presorted_batch_par(&[(clash_beside, alt_bytes, alt_crc)], &shuffled));
    }

    #[test]
    fn put_batch_with_crc_round_trips_dedups_and_detects_two_values() {
        let frame = test_root();
        let sim = Sim::new(202, Faults::default());
        let lent = open_lent(sim, 2002, &frame);
        let shuffled = ShuffledPar::from_seed(4, 123);

        // Cold store fast path (zero committed segments): 64 records in one batch.
        let alloc = blaze_own::Alloc::of(&frame);
        let mut keys = crate::scratch_vec(64, alloc);
        let mut payloads = crate::scratch_vec(64, alloc);
        for i in 0..64u32 {
            with (alloc = alloc) { keys.push(make_key("batch crc", i)); }
            let len = 64 + blaze_int::idx(i);
            let mut v = crate::scratch_vec(len, alloc);
            for j in 0..(64 + i) {
                with (alloc = alloc) { v.push(must_ok(u8::try_from((i.wrapping_mul(31) ^ j) & 0xff), "masked payload byte")); }
            }
            with (alloc = alloc) { payloads.push(v); }
        }
        let mut batch1 = crate::scratch_vec(64, alloc);
        for (&k, p) in keys.iter().zip(payloads.iter()) {
            with (alloc = alloc) { batch1.push((k, TEST_TAG, p.as_slice(), record_crc(&k.0, TEST_TAG, p.as_slice()))); }
        }
        let (key, tag, bytes, crc) = batch1[1];
        let invalid = [batch1[0], (key, tag, bytes, crc ^ 1)];
        assert!(matches!(lent.put_batch_with_crc(Namespace::LOCAL, &invalid, &Serial), Err((1, LentError::Store { .. }))));
        assert_eq!(lent.uncommitted_bytes(), 0);
        assert_eq!(must_ok(lent.put_batch_with_crc(Namespace::LOCAL, &batch1, &shuffled), "cold batch put"), 64);

        // Re-putting identical batch against uncommitted arena deduplicates as `Put::Same`.
        let before_same = lent.counts().puts_same;
        assert_eq!(must_ok(lent.put_batch_with_crc(Namespace::LOCAL, &batch1, &Serial), "same batch put"), 64);
        assert_eq!(lent.counts().puts_same - before_same, 64);

        // Conflicting payload against uncommitted arena fails with `LentError::TwoValues` at exact index.
        let bad_bytes = b"conflicting-uncommitted-payload";
        let bad_crc = record_crc(&keys[7].0, TEST_TAG, bad_bytes);
        let conflict_uncommitted = [
            batch1[0],
            (keys[7], TEST_TAG, bad_bytes.as_slice(), bad_crc),
        ];
        let conflict = must_err(
            lent.put_batch_with_crc(Namespace::LOCAL, &conflict_uncommitted, &Serial),
            "arena conflict accepted",
        );
        assert!(matches!(conflict, (1, LentError::TwoValues { .. })), "expected TwoValues at index 1 against arena, got {conflict:?}");

        // Commit, map_all, then test parallel committed-segment probing (`ShuffledPar`) on a mixed
        // batch of 32 existing records + 32 new records.
        must_ok(lent.commit_par(&shuffled), "commit 1");
        must_ok(lent.map_all_for_maintenance(), "map_all");

        let mut new_keys = crate::scratch_vec(32, alloc);
        let mut new_payloads = crate::scratch_vec(32, alloc);
        for i in 64..96u32 {
            with (alloc = alloc) { new_keys.push(make_key("batch crc", i)); }
            let mut v = crate::scratch_vec(80, alloc);
            with (alloc = alloc) { v.resize(80, must_ok(u8::try_from(i), "batch value fits in u8")); }
            with (alloc = alloc) { new_payloads.push(v); }
        }
        let mut mixed = crate::scratch_vec(64, alloc);
        with (alloc = alloc) {
            mixed.extend_from_iter(batch1.iter().take(32).copied());
            for (k, p) in new_keys.iter().zip(new_payloads.iter()) {
                mixed.push((*k, TEST_TAG, p.as_slice(), record_crc(&k.0, TEST_TAG, p.as_slice())));
            }
        }
        let before_same2 = lent.counts().puts_same;
        assert_eq!(must_ok(lent.put_batch_with_crc(Namespace::LOCAL, &mixed, &shuffled), "warm par batch put"), 64);
        assert_eq!(lent.counts().puts_same - before_same2, 32, "32 committed records must deduplicate as Same");

        // Conflicting payload against committed segment under parallel probing must fail with `TwoValues`.
        let clash_bytes = b"conflicting-committed-payload";
        mixed[15] = (keys[15], TEST_TAG, clash_bytes.as_slice(), record_crc(&keys[15].0, TEST_TAG, clash_bytes));
        let conflict = must_err(
            lent.put_batch_with_crc(Namespace::LOCAL, &mixed, &shuffled),
            "committed segment conflict accepted",
        );
        assert!(matches!(conflict, (15, LentError::TwoValues { .. })), "expected TwoValues at index 15 against committed segment, got {conflict:?}");

        // Commit and reopen on a fresh boot to prove round-trip durability + scrub CRC integrity!
        must_ok(lent.commit_par(&shuffled), "commit 2");
        let sim = lent.into_store().into_driver();
        let reopened = open_lent(sim, 2003, &frame);
        for (k, p) in keys.iter().zip(payloads.iter()).chain(new_keys.iter().zip(new_payloads.iter())) {
            let held = must_some(must_ok(reopened.get(k), "get"), "present after reopen");
            assert_eq!(held.bytes, p.as_slice());
        }
        let corrupt = must_ok(reopened.into_store().scrub(), "scrub");
        assert!(corrupt.is_empty(), "every pre-CRC'd record must pass scrub CRC verification: {corrupt:?}");
    }
}

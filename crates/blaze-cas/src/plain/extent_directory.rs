//! Generation-local extent locations. The reverse slot is updated on a swap
//! so moving a key never scans either its old or its new segment.

#![blaze::sans_io]
#![deny(blaze::sans_io_core)]

use core::alloc::Allocator;

use blaze_hash::{BuildKeyHasher, Map, MapOpts};
use blaze_ids::ContentId;
use blaze_own::{DropWith, Erased, cap};

use super::{
    extent::ExtentLoc,
    extent_frames,
    format::{Manifest, Segment, segment_id},
};
use crate::Key;

#[derive(Clone, Copy)]
pub(super) struct Location {
    pub(super) loc: ExtentLoc,
    /// This process has checked the actual envelope in its proved mapping.
    pub(super) checked: bool,
}

pub(crate) struct ExtentDirectory<A: Allocator + Clone> {
    by_key: Map<[u8; 32], (Location, usize), BuildKeyHasher, A>,
    by_segment: Map<[u8; 32], cap::Vec<Key>, BuildKeyHasher, A>,
    positions: Map<u64, (ContentId, usize), BuildKeyHasher, A>,
    /// A negative lookup proves absence only for an entirely indexed generation.
    /// A non-tail edit can leave stale slots before retirement catches up.
    complete_positions: bool,
    pub(super) bytes: usize,
    pub(super) synced_head: Option<(u64, [u8; 32])>,
    pub(super) repair: bool,
}

impl<A: Allocator + Clone> Drop for ExtentDirectory<A> {
    fn drop(&mut self) {
        self.clear_segments();
    }
}

impl<A: Allocator + Clone> ExtentDirectory<A> {
    pub(super) fn new(alloc: A) -> Self {
        let opts = |alloc| MapOpts { hasher: BuildKeyHasher::default(), alloc, capacity: None };
        Self {
            by_key: Map::new(opts(alloc.clone())),
            by_segment: Map::new(opts(alloc.clone())),
            positions: Map::new(opts(alloc)),
            complete_positions: true,
            bytes: 0,
            synced_head: None,
            repair: false,
        }
    }

    pub(super) fn position_from(&mut self, manifest: &Manifest, start: usize) {
        if start == 0 {
            self.positions.clear();
            self.complete_positions = true;
        } else if start != self.positions.len() {
            self.complete_positions = false;
        }
        for (row, seg) in manifest.segments.iter().enumerate().skip(start) {
            self.position(seg, row);
        }
        self.complete_positions &= self.positions.len() == manifest.segments.len();
    }

    pub(super) fn covers(&self, manifest: &Manifest) -> bool {
        self.complete_positions && self.positions.len() == manifest.segments.len()
    }

    pub(super) fn named_row(&self, manifest: &Manifest, id: u64) -> Option<usize> {
        let &(digest, row) = self.positions.get(&id)?;
        let seg = manifest.segments.get(row)?;
        (seg.id == id && seg.digest == digest).then_some(row)
    }

    fn position(&mut self, seg: &Segment, row: usize) {
        if seg.local && self.positions.get(&seg.id) != Some(&(seg.digest, row)) {
            self.positions.insert(seg.id, (seg.digest, row));
        }
    }

    /// A stale row or a reused file name can only cause a miss. A mapping may
    /// outlive retirement, so its existence alone is never evidence of liveness.
    pub(super) fn row(&self, manifest: &Manifest, loc: ExtentLoc) -> Option<usize> {
        self.local_row(manifest, loc.segment, loc.segment_digest)
    }

    pub(super) fn local_row(&self, manifest: &Manifest, id: u64, digest: ContentId) -> Option<usize> {
        let &(position_digest, row) = self.positions.get(&id)?;
        let seg = manifest.segments.get(row)?;
        (seg.local && seg.id == id && seg.digest == digest && digest == position_digest
            && seg.generation <= manifest.generation).then_some(row)
    }

    pub(super) fn lookup(&self, manifest: &Manifest, key: Key) -> Option<(usize, Location)> {
        let &(location, _) = self.by_key.get(&key.0.0)?;
        Some((self.row(manifest, location.loc)?, location))
    }

    pub(super) fn entries(&self) -> impl Iterator<Item = (Key, ExtentLoc)> + '_ {
        // The returned iterator owns its buffer, including when a caller stops early.
        let mut keys = Vec::new_in(self.by_key.allocator().clone());
        keys.extend(self.by_key.iter().map(|(&key, _)| Key(ContentId(key))));
        keys.sort_unstable();
        keys.into_iter().filter_map(move |key| self.by_key.get(&key.0.0).map(|(location, _)| (key, location.loc)))
    }

    // Map drops its entries in place. Release each reverse list with the same
    // allocator borrowed for growth before the directory loses the lists.
    fn clear_segments(&mut self) {
        let owner = Erased::new(self.by_key.allocator());
        for (_, keys) in self.by_segment.drain() {
            keys.drop_with(owner.handle());
        }
    }

    pub(super) fn insert(&mut self, key: Key, loc: ExtentLoc, checked: bool) {
        if let Some((old, slot)) = self.by_key.get_mut(&key.0.0) {
            if old.loc.segment_digest == loc.segment_digest {
                *old = Location { loc, checked: checked || (old.checked && old.loc == loc) };
                return;
            }
            let digest = old.loc.segment_digest.0;
            let slot = *slot;
            // An inconsistent reverse index cannot safely drive retirement.
            // Discard the hints and rebuild from canonical lookups.
            let removed = self.by_segment.get_mut(&digest).and_then(|keys| {
                if keys.get(slot) != Some(&key) {
                    return None;
                }
                keys.remove_swap(slot);
                if let Some(moved) = keys.get(slot) {
                    self.by_key.get_mut(&moved.0.0)?.1 = slot;
                }
                Some(keys.is_empty())
            });
            match removed {
                Some(true) => self.remove_segment_keys(&digest),
                Some(false) => {}
                None => {
                    self.by_key.clear();
                    self.clear_segments();
                    self.synced_head = None;
                    self.repair = true;
                }
            }
        }
        let keys = self.by_segment.entry(loc.segment_digest.0).or_insert_with(cap::Vec::new);
        self.by_key.insert(key.0.0, (Location { loc, checked }, keys.len()));
        let owner = Erased::new(self.by_key.allocator());
        with alloc = owner.handle() { keys.push(key); }
    }

    pub(super) fn retire(&mut self, digest: ContentId) {
        let id = segment_id(&digest);
        if self.positions.get(&id).is_some_and(|&(current, _)| current == digest) {
            self.positions.remove(&id);
            self.complete_positions = false;
        }
        self.remove_segment_keys(&digest.0);
    }

    fn remove_segment_keys(&mut self, digest: &[u8; 32]) {
        if let Some(keys) = self.by_segment.remove(digest) {
            for key in keys.iter() {
                self.by_key.remove(&key.0.0);
            }
            keys.drop_with(Erased::new(self.by_key.allocator()).handle());
        }
    }

    fn restore_location(&mut self, manifest: &Manifest, key: Key, loc: ExtentLoc) {
        // Retired segments and out-of-bounds hints must not displace a
        // usable location or survive into the next directory checkpoint.
        if self.row(manifest, loc).and_then(|row| manifest.segments.get(row))
            .and_then(|seg| loc.record_len_in(seg)).is_some()
        {
            self.insert(key, loc, false);
        }
    }

    pub(super) fn restore_delta(&mut self, manifest: &Manifest, delta: &[u8]) -> bool {
        let Some(prev) = self.synced_head else {
            return false;
        };
        let checksum = manifest.segment_set_checksum();
        let ok = extent_frames::replay_delta(delta, prev, manifest.generation, checksum, |key, loc| {
            self.restore_location(manifest, key, loc);
        });
        if ok {
            self.synced_head = Some((manifest.generation, checksum));
            self.repair = false;
        }
        ok
    }

    pub(super) fn restore(&mut self, manifest: &Manifest, bytes: &[u8]) {
        self.bytes = bytes.len();
        let checksum = manifest.segment_set_checksum();
        let ok = extent_frames::replay(bytes, manifest.generation, checksum, |key, loc| {
            self.restore_location(manifest, key, loc);
        });
        self.repair = !ok;
        self.synced_head = if ok { Some((manifest.generation, checksum)) } else { None };
    }

    pub(super) fn checkpoint_due(&self) -> bool {
        self.repair || self.bytes > 16384usize.saturating_add(self.by_key.len().saturating_mul(512))
    }

    pub(super) fn active(&self) -> bool {
        !self.by_key.is_empty() || self.bytes != 0
    }
}

#[cfg(test)]
#[test]
fn moved_keys_survive_retirement_but_a_matching_file_name_is_not_a_proof() {
    use blaze_ids::extent::{ExtentRef, STORE_EXTENT_ALIGNMENT};
    use super::{Described, ExtentFamily, ExtentSpec, Namespace, test_root};

    let root = test_root();
    let mut directory = ExtentDirectory::new(&root);
    let mut manifest = Manifest::default();
    let segment = |digest| Segment::of(&Described {
        namespace: Namespace::LOCAL, count: 2, index_at: 32896, digest,
    }, 33040);
    let old = segment(ContentId([1; 32]));
    let new = segment(ContentId([2; 32]));
    for (row, seg) in [old, new].into_iter().enumerate() {
        directory.position(&seg, row);
        manifest.push_segment(seg);
    }
    let mut keys = [Key(ContentId([0; 32])); 2];
    for (i, key) in keys.iter_mut().enumerate() {
        let family = ExtentFamily::ApiShard;
        let spec = ExtentSpec {
            family, schema: old.digest, logical: new.digest,
            extent: ExtentRef::new(family.kind(), STORE_EXTENT_ALIGNMENT, &[crate::must_ok(u8::try_from(i), "row byte")]),
        };
        *key = crate::must_ok(spec.key(), "extent key");
        let base = crate::must_ok(u64::try_from(i), "row number") * STORE_EXTENT_ALIGNMENT;
        directory.insert(*key, ExtentLoc {
            segment: old.id, segment_digest: old.digest, record_at: base + 128,
            payload_at: base + STORE_EXTENT_ALIGNMENT, payload_len: 1, spec,
        }, true);
    }
    for key in keys {
        let (_, hit) = crate::must_some(directory.lookup(&manifest, key), "original extent");
        directory.insert(key, ExtentLoc { segment: new.id, segment_digest: new.digest, ..hit.loc }, true);
    }
    directory.retire(old.digest);
    assert!(keys.iter().all(|&key| directory.lookup(&manifest, key).is_some()));
    let mut collision = new.digest;
    collision.0[31] ^= 1;
    manifest.replace_segment(1, segment(collision));
    assert!(keys.iter().all(|&key| directory.lookup(&manifest, key).is_none()));
    assert_eq!(directory.local_row(&manifest, new.id, collision), None);
    manifest.replace_segment(1, Segment { generation: 1, ..new });
    assert_eq!(directory.local_row(&manifest, new.id, new.digest), None);
    directory.retire(new.digest);
    assert!(!directory.active());
}

#[cfg(test)]
#[test]
fn directory_replay_cannot_replace_a_live_extent_with_an_out_of_bounds_stride() {
    use blaze_ids::extent::{ExtentRef, STORE_EXTENT_ALIGNMENT};
    use super::{Described, ExtentFamily, ExtentSpec, Namespace, test_root};

    let root = test_root();
    let mut directory = ExtentDirectory::new(&root);
    let mut manifest = Manifest::default();
    manifest.generation = 1;
    let seg = Segment::of(&Described {
        namespace: Namespace::LOCAL, count: 2, index_at: 32896, digest: ContentId([1; 32]),
    }, 33040);
    manifest.push_segment(seg);
    directory.position_from(&manifest, 0);
    let family = ExtentFamily::ApiShard;
    let spec = ExtentSpec {
        family, schema: seg.digest, logical: seg.digest,
        extent: ExtentRef::new(family.kind(), STORE_EXTENT_ALIGNMENT, b"x"),
    };
    let key = crate::must_ok(spec.key(), "extent key");
    let loc = ExtentLoc {
        segment: seg.id, segment_digest: seg.digest, record_at: 128,
        payload_at: STORE_EXTENT_ALIGNMENT, payload_len: 1, spec,
    };
    let checksum = manifest.segment_set_checksum();
    let mut log = extent_frames::encode(1, checksum, core::iter::once((key, loc)));
    directory.restore(&manifest, &log);
    assert_eq!(directory.lookup(&manifest, key).map(|(_, hit)| hit.loc), Some(loc));

    manifest.generation = 2;
    let bad = ExtentLoc { record_at: seg.index_at, payload_at: 3 * STORE_EXTENT_ALIGNMENT, ..loc };
    let delta = crate::must_ok(extent_frames::try_encode_delta(
        2, manifest.segment_set_checksum(), Some((1, checksum)), core::iter::once((key, bad)),
    ), "encode out-of-bounds delta");
    assert!(directory.restore_delta(&manifest, &delta));
    assert_eq!(directory.lookup(&manifest, key).map(|(_, hit)| hit.loc), Some(loc));
    log.extend(delta);
    directory.restore(&manifest, &log);
    assert_eq!(directory.lookup(&manifest, key).map(|(_, hit)| hit.loc), Some(loc));

    // A two-stride record fits the body alone, but overlaps the second record.
    let extent = ExtentRef::new(family.kind(), STORE_EXTENT_ALIGNMENT, &[0; 129]);
    let wide = ExtentLoc { payload_len: extent.len, spec: ExtentSpec { extent, ..spec }, ..loc };
    assert_eq!(wide.record_len_in(&seg), None);
}

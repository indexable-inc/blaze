//! Feed a producer's ordered, private BLPS file through the normal payload flip.
#![blaze::sans_io]
#![deny(blaze::sans_io_core)]

use core::alloc::Allocator;

use blaze_core::FileName;
use blaze_int::Int;
use blaze_keyed::{kind::Namespace, store::StoreError};

use super::{Change, CommitScope, EffectList, Liveness, Plain, PutError, ReadySegment, RootEdit, Segment, Serial, SidecarBuilder, Width};
use crate::{Key, plain::extent::{EXTENT_TAG, ExtentError, ExtentLoc}};

impl<A: Allocator + Clone> Plain<A> {
    pub(in crate::plain) fn reserve_extent(&mut self, namespace: Namespace, len: u64) -> Result<FileName, ExtentError> {
        self.check_ready_for_map()?;
        // A payload flip consumes staged segments. Never publish a different transaction.
        if !self.staged_segments.is_empty() {
            return Err(ExtentError::Conflict);
        }
        if !self.cfg.writes.contains(&namespace) {
            return Err(StoreError::NotWritable { namespace }.into());
        }
        if len > self.cfg.cap_bytes {
            return Err(StoreError::OverCap { request_bytes: len, cap_bytes: self.cfg.cap_bytes }.into());
        }
        Ok(self.private_segment_file()?)
    }

    pub(in crate::plain) fn check_extent_write(
        &self, seg: &Segment, key: Key, prefix: &[u8], payload: &[u8],
    ) -> Result<(), ExtentError> {
        if self.dropped.contains(&seg.id)
            || self.by_id.get(&seg.id).is_some_and(|&i| self.maps.get(i).map(|m| m.seg().digest) != Some(seg.digest))
        {
            return Err(ExtentError::Conflict);
        }
        if seg.namespace != Namespace::LOCAL {
            // Scan across the split too, even for a spelling containing NULs.
            let overlap = self.needles().iter().map(<[u8]>::len).max().unwrap_or(0).saturating_sub(1);
            let start = prefix.len().saturating_sub(overlap);
            let mut boundary = self.alloc_vec();
            boundary.extend_from_slice(prefix.get(start..).ok_or(ExtentError::LengthOverflow)?);
            boundary.extend_from_slice(payload.get(..payload.len().min(overlap)).ok_or(ExtentError::LengthOverflow)?);
            let parts = [(0, prefix), (start, boundary.as_slice()), (prefix.len(), payload)];
            let first = parts.into_iter().filter_map(|(base, part)| {
                self.machine_at(part).map(|(at, needle)| (base.widen_to::<u64>() + at, needle))
            }).min();
            if let Some((at, needle)) = first {
                return Err(PutError::Machine { key, namespace: seg.namespace, at, needle }.into_store(EXTENT_TAG).into());
            }
        }
        Ok(())
    }

    /// Only the locked flip may install the private inode. As with a payload flush,
    /// the lease covers this generation until the caller roots or releases it.
    pub(in crate::plain) fn publish_extent(
        &mut self, mut seg: Segment, key: Key, loc: ExtentLoc, temp: FileName, started_ns: u64, effects: &mut EffectList,
    ) {
        seg.boot = self.cfg.boot;
        self.put_path.segments_written += 1;
        self.put_path.syncs += 1;
        self.put_path.digested_bytes += seg.len - 32;
        let ribbon = SidecarBuilder::build_par_from(1, |_| key.0.0, Width::Eight, &seg.digest, &Serial);
        self.record_pending_sidecar(seg.digest, ribbon);

        self.reset_commit();
        self.direct_extent = Some((key, loc));
        if self.cfg.reads.contains(&seg.namespace) {
            let store_alloc = blaze_own::Erased::new(&self.alloc);
            with (alloc = store_alloc.handle()) {
                self.committed_in_commit.push((seg.namespace, key.0));
            }
        }

        let mut roots = self.alloc_vec();
        if self.cfg.liveness == Liveness::Reached {
            roots.push(RootEdit::Lease { since: self.opened_generation.saturating_add(1), opened_ns: self.opened_ns });
        }
        let mut segs = self.alloc_vec();
        segs.push(ReadySegment { seg, file: self.segment_file(seg.id), written: true, staged: Some(temp) });
        self.pending_extents.push((key, loc));
        self.start_flip(Change::Commit { scope: CommitScope::PayloadsOnly, segs, started_ns, roots }, effects);
    }
}

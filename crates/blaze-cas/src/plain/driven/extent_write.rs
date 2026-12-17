//! Producers fill a private mapping. Borrowed bytes use disjoint positional
//! writes, concurrent with sealing for large payloads. Both sync before the flip.
use core::alloc::Allocator;

use blaze_core::{Done, Driver, Effect, FileName, Tag as EffectTag};
use blaze_ids::extent::STORE_EXTENT_ALIGNMENT;
use blaze_int::Int;
use blaze_keyed::{
    kind::Namespace,
    store::{HEADER, StoreError, StoreFile},
};
use blaze_own::Share;

use super::{Driven, Probe, Segment, format};
use crate::Key;
use crate::plain::extent::{
    AdmittedExtent, EXTENT_TAG, ExtentError, ExtentLoc, ExtentSpec, record_len, seal_segment_in_place,
    seal_segment_parts, segment_len,
};

impl<D: Driver, A: Allocator + Clone> Driven<D, A> {
    /// The private inode is never a reader-visible segment name. Each writer
    /// drives its own effects, taking the store flip lock only after sync.
    pub fn admit_extent(&mut self, ns: Namespace, spec: ExtentSpec, bytes: &[u8]) -> Result<AdmittedExtent, ExtentError> {
        spec.validate()?;
        if bytes.len().widen_to::<u64>() != spec.extent.len {
            return Err(ExtentError::DigestMismatch);
        }
        let len = segment_len(spec)?;
        let temp = self.core.reserve_extent(ns, len.widen_to::<u64>())?;
        let staged = self.stage_borrowed(&temp, len, ns, spec, bytes);
        self.finish_extent(temp, spec, staged)
    }

    fn stage_borrowed(
        &mut self, temp: &FileName, len: usize, ns: Namespace, spec: ExtentSpec, data: &[u8],
    ) -> Result<(Key, Segment), ExtentError> {
        let total = len.widen_to::<u64>();
        let range = spec.extent.checked_range(STORE_EXTENT_ALIGNMENT, total).ok_or_else(|| ExtentError::LengthOverflow)?;
        let large = spec.extent.len >= STORE_EXTENT_ALIGNMENT;
        // Allocate never shrinks a stale inode. Reset before preallocation on
        // Linux, macOS and Sim. Otherwise size the file exactly for WriteAt.
        let preallocate = large && cfg!(any(test, target_os = "macos", target_os = "linux"));
        let doing = "resetting a private extent";
        let initial = if preallocate { 0 } else { total };
        let done = self.extent_effect(doing, |tag| Effect::Truncate { file: temp.share(), len: initial, tag })?;
        if !matches!(done, Done::Truncated) {
            return Err(extent_io(doing, temp, done).into());
        }
        if preallocate {
            let doing = "preallocating a private extent";
            let done = self.extent_effect(doing, |tag| Effect::Allocate { file: temp.share(), len: total, tag })?;
            if !matches!(done, Done::Allocated) {
                return Err(extent_io(doing, temp, done).into());
            }
        }
        let mut head = vec![0; range.start];
        // A small payload travels with the footer, keeping both writes
        // nonempty even for an empty extent.
        let second = if large { range.end } else { range.start };
        let mut tail = vec![0; len - second];
        let (key, desc) = if large {
            let (left, right) = data.split_at(crate::round_up(crate::ceil_ratio(data.len(), 2), 4096));
            let pieces = [
                (STORE_EXTENT_ALIGNMENT, left.to_vec()),
                (STORE_EXTENT_ALIGNMENT + left.len().widen_to::<u64>(), right.to_vec()),
            ];
            self.write_pair(temp, pieces, || seal_segment_parts(ns, spec, &mut head, data, &mut tail))??
        } else {
            let (payload, footer) = tail.split_at_mut(data.len());
            payload.copy_from_slice(data);
            seal_segment_parts(ns, spec, &mut head, payload, footer)?
        };
        let mut seg = Segment::of(&desc, total);
        seg.temperature = format::temperature(&tail).ok_or(ExtentError::CorruptEnvelope)?;
        self.check_record(&seg, key, head.get(HEADER..).ok_or(ExtentError::CorruptEnvelope)?, data)?;
        self.write_pair(temp, [(0, head), (second.widen_to::<u64>(), tail)], || ())?;
        Ok((key, seg))
    }

    /// Driver WriteAt completes only after the entire range (including retries
    /// for short writes and EINTR). Drain both completions even on seal failure.
    fn write_pair<R>(
        &mut self, temp: &FileName, pieces: [(u64, Vec<u8>); 2], while_writing: impl FnOnce() -> R,
    ) -> Result<R, StoreError> {
        let what = "writing private extent ranges";
        if self.driver.in_flight() != 0 || !self.own.is_empty() || !self.effects.is_empty() {
            return Err(StoreError::Busy { phase: what });
        }
        let first = self.driver_tags() + 3;
        for (tag, (at, bytes)) in [EffectTag(first), EffectTag(first + 1)].into_iter().zip(pieces) {
            self.effects.push(Effect::WriteAt { file: temp.share(), at, bytes, tag });
        }
        self.driver.submit(&mut self.effects);
        let result = while_writing();
        self.run(what)?;
        let mut pending = [true; 2];
        for completion in self.own.drain(..) {
            let slot = usize::from(completion.tag.0 == first + 1);
            let outstanding = pending.get_mut(slot).ok_or(StoreError::Unfinished { what })?;
            if completion.tag.0 != first + slot.widen_to::<u64>() || !*outstanding {
                return Err(StoreError::Unfinished { what });
            }
            *outstanding = false;
            if !matches!(completion.done, Done::Written) {
                return Err(extent_io(what, temp, completion.done));
            }
        }
        if pending.contains(&true) {
            return Err(StoreError::Unfinished { what });
        }
        Ok(result)
    }

    /// Fill the payload in its final location. No part of the file is published
    /// before the producer returns, the identity matches and the mapping closes.
    pub fn write_extent<F>(&mut self, ns: Namespace, spec: ExtentSpec, fill: F) -> Result<AdmittedExtent, ExtentError>
    where
        F: FnOnce(&mut [u8]) -> Result<(), ExtentError>,
    {
        let len = segment_len(spec)?.widen_to::<u64>();
        let temp = self.core.reserve_extent(ns, len)?;
        let staged = self.stage_extent(&temp, len, ns, spec, fill);
        self.finish_extent(temp, spec, staged)
    }

    fn finish_extent(
        &mut self, temp: FileName, spec: ExtentSpec, staged: Result<(Key, Segment), ExtentError>,
    ) -> Result<AdmittedExtent, ExtentError> {
        let (key, seg) = match staged {
            Ok(staged) => staged,
            Err(why) => return self.abandon_extent(temp, why),
        };
        let doing = "syncing a private extent";
        match self.extent_effect(doing, |tag| Effect::Sync { file: temp.share(), tag }) {
            Ok(Done::Synced) => {}
            Ok(done) => {
                let why = extent_io(doing, &temp, done);
                return self.abandon_extent(temp, why.into());
            }
            Err(why) => return self.abandon_extent(temp, why.into()),
        }
        let loc = ExtentLoc {
            segment: seg.id,
            segment_digest: seg.digest,
            record_at: HEADER.widen_to::<u64>(),
            payload_at: STORE_EXTENT_ALIGNMENT,
            payload_len: spec.extent.len,
            spec,
        };
        self.core.publish_extent(seg, key, loc, temp.share(), self.driver.wall_ns(), &mut self.effects);
        if let Err(why) = self.run("publishing a mapped extent") {
            return self.abandon_extent(temp, why.into());
        }
        match self.core.take_committed() {
            Some(Ok(_)) => Ok(loc.admitted(key)),
            Some(Err(why)) => self.abandon_extent(temp, why.into()),
            None => self.abandon_extent(temp, StoreError::Unfinished { what: "publishing a mapped extent" }.into()),
        }
    }

    fn stage_extent(
        &mut self, temp: &FileName, len: u64, ns: Namespace, spec: ExtentSpec,
        fill: impl FnOnce(&mut [u8]) -> Result<(), ExtentError>,
    ) -> Result<(Key, Segment), ExtentError> {
        let done = self.extent_effect("mapping a private extent", |tag| Effect::MapWrite { file: temp.share(), len, tag })?;
        let mut map = match done {
            Done::MappedWrite(map) => map,
            other => return Err(extent_io("mapping a private extent", temp, other).into()),
        };
        let bytes = map.bytes_mut();
        if bytes.len().widen_to::<u64>() != len {
            return Err(ExtentError::CorruptEnvelope);
        }
        let range = spec.extent.checked_range(STORE_EXTENT_ALIGNMENT, len).ok_or_else(|| ExtentError::LengthOverflow)?;
        fill(bytes.get_mut(range.clone()).ok_or(ExtentError::CorruptEnvelope)?)?;
        let (key, described) = seal_segment_in_place(ns, spec, bytes)?;
        let mut seg = Segment::of(&described, len);
        seg.temperature = format::temperature(bytes).ok_or(ExtentError::CorruptEnvelope)?;
        let prefix = bytes.get(HEADER..range.start).ok_or(ExtentError::CorruptEnvelope)?;
        let payload = bytes.get(range).ok_or(ExtentError::CorruptEnvelope)?;
        self.check_record(&seg, key, prefix, payload)?;
        drop(map);
        Ok((key, seg))
    }

    fn check_record(&mut self, seg: &Segment, key: Key, prefix: &[u8], payload: &[u8]) -> Result<(), ExtentError> {
        let ns = seg.namespace;
        // Plain admits ordinary records under arbitrary keys too. Never publish
        // a second value for one, even if its key is a valid BZEX01 root.
        loop {
            match self.core.find(&[ns], &key, self.driver.wall_ns(), &mut self.effects)? {
                Probe::Absent => break,
                Probe::Map => self.run("checking for an extent key conflict")?,
                Probe::Hit(found) => {
                    let held = self.core.got(found);
                    // A merged record may include exactly one alignment pad.
                    let len = prefix.len().checked_add(payload.len()).ok_or(ExtentError::LengthOverflow)?;
                    let padded = record_len(payload.len().widen_to::<u64>(), true).map(|n| n.widen_to::<usize>());
                    if held.tag != EXTENT_TAG || self.core.placed(found).is_none()
                        || (held.bytes.len() != len && Some(held.bytes.len()) != padded)
                        || !held.bytes.strip_prefix(prefix).and_then(|rest| rest.strip_prefix(payload))
                            .is_some_and(|pad| pad.iter().all(|&b| b == 0))
                    {
                        return Err(ExtentError::Conflict);
                    }
                    break;
                }
            }
        }
        self.core.check_extent_write(seg, key, prefix, payload)
    }

    fn abandon_extent(&mut self, temp: FileName, why: ExtentError) -> Result<AdmittedExtent, ExtentError> {
        // A stalled driver might still own the mapping. A dead owner's private
        // inode is also recoverable by Plain's normal staging sweep.
        if self.driver.in_flight() != 0 {
            return Err(why);
        }
        #[cfg(test)]
        if matches!(self.cut, Some(super::Cut::After(0))) && matches!(&why, ExtentError::Store(StoreError::Unfinished { .. })) {
            // The simulated process has stopped. A removal would run after the cut.
            return Err(why);
        }
        let doing = "removing a private extent";
        let cleanup = match self.extent_effect(doing, |tag| Effect::Remove { file: temp.share(), tag }) {
            Ok(Done::Removed) => return Err(why),
            Ok(other) => extent_io(doing, &temp, other),
            Err(error) => error,
        };
        blaze_trace::warn!(target: "blaze_cas::plain", file = %temp, "extent admission failed ({why}), staging cleanup failed: {cleanup}");
        Err(why)
    }

    /// One driver-owned request at a time, disjoint from Plain's completion tags.
    pub(super) fn extent_effect(&mut self, what: &'static str, ask: impl FnOnce(EffectTag) -> Effect) -> Result<Done, StoreError> {
        let tag = EffectTag(self.driver_tags() + 2);
        // A stalled request can still deliver its mapping. Never accept that
        // mapping as the writable file for a subsequent admission.
        if self.driver.in_flight() != 0 || self.own.iter().any(|c| c.tag == tag) {
            return Err(StoreError::Busy { phase: "waiting for a previous extent request" });
        }
        let cleaning_broken_store = self.core.broken().is_some();
        self.effects.push(ask(tag));
        let result = self.run(what);
        let done = self.own.iter().position(|c| c.tag == tag).map(|at| self.own.swap_remove(at).done);
        // run reports a pre-existing store failure even after completing
        // Remove. The caller already holds that failure and needs Remove's
        // actual result to diagnose a second failure during cleanup.
        if let Err(error) = result {
            if !(cleaning_broken_store && done.is_some() && self.core.broken() == Some(&error)) {
                return Err(error);
            }
        }
        done.ok_or(StoreError::Unfinished { what })
    }
}

pub(super) fn extent_io(doing: &'static str, file: &FileName, done: Done) -> StoreError {
    let error = match done {
        Done::Failed(error) | Done::Broken { error, .. } => format!("{file}: {error}"),
        other => format!("{file}: unexpected completion {}", other.kind()),
    };
    StoreError::Io { doing, file: StoreFile::Directory, error }
}

//! Direct producer admission. The only writable mapping lives inside `stage_extent`.
use core::alloc::Allocator;

use blaze_core::{Done, Driver, Effect, FileName, Tag as EffectTag};
use blaze_ids::extent::STORE_EXTENT_ALIGNMENT;
use blaze_int::Int;
use blaze_keyed::{
    kind::Namespace,
    store::{HEADER, StoreError, StoreFile},
};
use blaze_own::Share;

use super::{Driven, OWN_TAGS, Probe, Segment, format};
use crate::Key;
use crate::plain::extent::{
    AdmittedExtent, EXTENT_TAG, ExtentError, ExtentLoc, ExtentSpec, record_len, seal_segment_in_place, segment_len,
};

impl<D: Driver, A: Allocator + Clone> Driven<D, A> {
    /// Admit an immutable extent with one copy straight into its final file.
    pub fn admit_extent(&mut self, ns: Namespace, spec: ExtentSpec, bytes: &[u8]) -> Result<AdmittedExtent, ExtentError> {
        spec.validate()?;
        if bytes.len().widen_to::<u64>() != spec.extent.len {
            return Err(ExtentError::DigestMismatch);
        }
        self.write_extent(ns, spec, |payload| {
            payload.copy_from_slice(bytes);
            Ok(())
        })
    }

    /// Fill the payload in its final location. No part of the file is published
    /// before the producer returns, the identity matches and the mapping closes.
    pub fn write_extent<F>(&mut self, ns: Namespace, spec: ExtentSpec, fill: F) -> Result<AdmittedExtent, ExtentError>
    where
        F: FnOnce(&mut [u8]) -> Result<(), ExtentError>,
    {
        let len = segment_len(spec)?.widen_to::<u64>();
        let temp = self.core.reserve_extent(ns, len)?;
        let (key, seg) = match self.stage_extent(&temp, len, ns, spec, fill) {
            Ok(staged) => staged,
            Err(why) => return self.abandon_extent(temp, why),
        };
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
            Done::Failed(error) => {
                blaze_trace::warn!(target: "blaze_cas::plain", file = %temp, "writable mapping refused: {error}");
                return Err(ExtentError::UnsupportedDirectMapping);
            }
            other => return Err(extent_io("mapping a private extent", temp, other).into()),
        };
        let bytes = map.bytes_mut();
        if bytes.len().widen_to::<u64>() != len {
            return Err(ExtentError::CorruptEnvelope);
        }
        let range = spec.extent.checked_range(STORE_EXTENT_ALIGNMENT, len).ok_or(ExtentError::LengthOverflow)?;
        fill(&mut bytes[range.start..range.end])?;
        let (key, described) = seal_segment_in_place(ns, spec, bytes)?;
        let mut seg = Segment::of(&described, len);
        seg.temperature = format::temperature(bytes);
        let record = &bytes[HEADER..range.end];
        // Plain admits ordinary records under arbitrary keys too. Never publish
        // a second value for one, even if its key is a valid BZEX01 root.
        loop {
            match self.core.find(&[ns], &key, self.driver.wall_ns(), &mut self.effects)? {
                Probe::Absent => break,
                Probe::Map => self.run("checking for an extent key conflict")?,
                Probe::Hit(found) => {
                    let held = self.core.got(found);
                    // A merged record may include exactly one alignment pad.
                    let padded = record_len(spec.extent.len, true).map(|len| len.widen_to::<usize>());
                    if held.tag != EXTENT_TAG || self.core.placed(found).is_none()
                        || (held.bytes.len() != record.len() && Some(held.bytes.len()) != padded)
                        || !held.bytes.starts_with(record) || held.bytes[record.len()..].iter().any(|&b| b != 0)
                    {
                        return Err(ExtentError::Conflict);
                    }
                    break;
                }
            }
        }
        self.core.check_extent_write(&seg, key, record)?;
        drop(map);
        let done = self.extent_effect("syncing a private extent", |tag| Effect::Sync { file: temp.share(), tag })?;
        if !matches!(done, Done::Synced) {
            return Err(extent_io("syncing a private extent", temp, done).into());
        }
        Ok((key, seg))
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
        let mut tag = EffectTag(OWN_TAGS + 2);
        if self.core.owns(tag) {
            // A custom PlainConfig may relocate Plain's entire tag range.
            tag = EffectTag(0);
        }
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
        if let Err(error) = result
            && !(cleaning_broken_store && done.is_some() && self.core.broken() == Some(&error))
        {
            return Err(error);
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

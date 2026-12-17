//! Discover live Blaze commands and reap stale slots.

use blaze_own::Alloc;
use blaze_screen::{LiveSlot, MAX_TOP_PROCS, SLOT_BYTES};
use blaze_tool_rt::entry::CliError;
use blaze_tool_rt::guarded::Scratch;
use blaze_tool_rt::monitor::{LIVE_SLOT_LOCK, LiveDirectory, valid_slot_name, valid_slot_text};
use bstd::Cx;
use bstd::fs::{EntryKind, FsKind};
use bstd::mem::{Bytes, Frame};
use bstd::path::Path;

/// Maximum entries besides the permanent lock in `<blaze_home>/v2/live` per poll.
const MAX_SCAN_ENTRIES: usize = 256;

/// Scans `<blaze_home>/v2/live/*.slot`, decodes each 512-byte record, verifies OS process liveness
/// + `start_time_ns` identity via `blaze-sys`, automatically reaps stale dead `.slot` files, and
/// returns all verified live slots.
pub(crate) fn scan_and_reap_live_slots<'f>(
    cx: &Cx,
    directory: &LiveDirectory<'_>,
    frame: &Frame,
    alloc: Alloc<'f>,
) -> Result<(Scratch<'f, LiveSlot>, usize), CliError> {
    // Fs::open_dir also returns a handle before the first publisher creates the directory.
    let dir = directory.dir();
    let name = dir.name().name().ok_or(CliError::Text { what: "blaze top: missing live directory name" })?;
    let folder = Path::new(name.as_str())?;
    let Some(entries) = dir.world().need_fs()?.root().entries_confined(cx, &folder)? else {
        return Ok((with alloc = alloc { Scratch::new() }, 0));
    };
    let limit = MAX_SCAN_ENTRIES + usize::from(entries.find(LIVE_SLOT_LOCK).is_some());
    if entries.len() > limit {
        return Err(CliError::Text { what: "blaze top: live directory exceeds scan limit" });
    }
    let mut live = with alloc = alloc { Scratch::with_capacity(entries.len().min(MAX_TOP_PROCS)) };
    let mut reaped = 0usize;
    let mut raw = Bytes::new_in(frame, "live slot read");

    for (name, kind) in entries.iter() {
        if !name.ends_with(".slot") {
            continue;
        }
        // Never try to open a FIFO or device as a slot. The confined read
        // still verifies the opened file if it changed after the listing.
        match kind {
            EntryKind::File => {}
            EntryKind::Gone => continue,
            EntryKind::Dir | EntryKind::Other | EntryKind::Link | EntryKind::Unknown => {
                return Err(CliError::Text { what: "blaze top: expected a regular live slot file" });
            }
        }
        let rel = Path::new(name)?;
        // Publishers atomically replace the record. Read a single generation,
        // plus one byte so an oversized file cannot pass as a valid prefix.
        raw.clear();
        if let Err(err) = dir.read_range_confined(cx, &rel, 0, SLOT_BYTES + 1, &mut raw) {
            if err.kind == FsKind::NotFound {
                continue; // The command exited after the directory listing.
            }
            return Err(err.into());
        }
        let record = <&[u8; SLOT_BYTES]>::try_from(raw.as_slice())
            .map_err(|err| CliError::context("blaze top: invalid live slot length", err))?;
        let slot = LiveSlot::decode(record)
            .ok_or(CliError::Text { what: "blaze top: invalid live slot record" })?;
        if !valid_slot_name(name, slot.pid) {
            return Err(CliError::Text { what: "blaze top: invalid live slot PID or filename" });
        }
        if !valid_slot_text(&slot) {
            return Err(CliError::Text { what: "blaze top: control character in live slot" });
        }
        if blaze_sys::process_identity_matches(slot.pid, slot.start_time_ns) {
            if live.len() == MAX_TOP_PROCS {
                return Err(CliError::Text { what: "blaze top: too many live processes for snapshot" });
            }
            with alloc = alloc { live.push(slot); }
        } else {
            // Recheck before unlinking. A reused PID can already have
            // published a new record while we queried the old identity.
            let original = *record;
            if directory.reap_if_unchanged(cx, &rel, &original, &mut raw)? {
                reaped += 1;
            }
        }
    }
    live.as_mut_slice().sort_unstable_by_key(|slot| slot.pid);
    Ok((live, reaped))
}

#[cfg(test)]
mod tests {
    use super::{Bytes, Frame, LiveDirectory, LiveSlot, Path, SLOT_BYTES, scan_and_reap_live_slots};
    use core::fmt::Write as _;
    use blaze_screen::{LIVE_FLAG_JIT, LiveKind};
    use blaze_tool_rt::monitor::{with_live_slot_lock, write_slot_file};
    use bstd::fs::{Content, Unsynced};
    use bstd::io::{Io, Limits, SimWorld};

    #[test]
    fn scan_and_reap_keeps_live_self_and_reaps_dead_and_mismatched_slots() {
        let io = Io::simulated(SimWorld::new(71, Limits::USUAL));
        let Ok(cx) = io.cx(bstd::test::BUDGET, bstd::mem::TASK_FRAME) else { panic!("root context") };
        let Ok(fs) = io.need_fs() else { panic!("fs") };
        let vars = bstd::env::Vars::from_pairs_in(
            &[("BLAZE_HOME", "/blaze-home")],
            blaze_own::testing::heap().shared(),
        );
        let env = bstd::env::Env::from_vars(vars);
        let Ok(directory) = LiveDirectory::open(&cx, &fs, Some(&env)) else { panic!("live dir") };
        let dir = directory.dir();
        let Ok(frame) = Frame::with_reserve(1 << 20, bstd::mem::Tag::Other) else { panic!("frame") };
        let erased = blaze_own::Erased::new(&frame);
        let scan = || scan_and_reap_live_slots(&cx, &directory, &frame, erased.handle());
        let Ok((initial, reaped)) = scan() else { panic!("initial scan") };
        assert!(initial.is_empty());
        assert_eq!(reaped, 0);

        let (self_pid, self_ppid) = blaze_sys::current_pid_ppid();
        let self_start = blaze_sys::process_start_time_ns(self_pid).unwrap_or(0);

        // 1. Live self slot -> must be kept.
        let mut live_slot = LiveSlot {
            pid: self_pid,
            ppid: self_ppid,
            start_time_ns: self_start,
            started_ms: 1_000,
            updated_ms: 2_000,
            kind: LiveKind::Build,
            flags: LIVE_FLAG_JIT,
            ..LiveSlot::EMPTY
        };
        live_slot.set_target("blaze-cli");
        live_slot.set_phase("emit");
        let mut self_name = blaze_screen::LineBuf::<32>::new();
        assert!(write!(self_name, "{self_pid}.slot").is_ok(), "PID fits");
        for (invalid, pid) in [
            ("nested/1.slot", 1), ("0.slot", 0), ("+1.slot", 1), ("01.slot", 1),
            ("2147483648.slot", 2_147_483_648), ("1.slot", 2),
        ] {
            let invalid_slot = LiveSlot { pid, ..live_slot };
            assert!(write_slot_file(&cx, dir, invalid, &invalid_slot).is_err());
        }
        let mut invalid = live_slot;
        invalid.set_target("bad\x1b[31m");
        assert!(write_slot_file(&cx, dir, self_name.as_str(), &invalid).is_err());
        assert!(write_slot_file(&cx, dir, self_name.as_str(), &live_slot).is_ok(), "write self slot");

        // A new publisher won the race after the scan read the old bytes.
        // The reaper must leave the replacement available for the next scan.
        let mut old = live_slot;
        old.started_ms = 999;
        let mut original = [0u8; SLOT_BYTES];
        old.encode(&mut original);
        let Ok(rel) = Path::new(self_name.as_str()) else { panic!("slot path") };
        let mut raw = Bytes::new_in(&frame, "slot recheck");
        assert!(matches!(directory.reap_if_unchanged(&cx, &rel, &original, &mut raw), Ok(false)));
        let Ok(()) = with_live_slot_lock(&cx, dir, |_| {
            assert!(write_slot_file(&cx, dir, self_name.as_str(), &old).is_err());
            Ok(())
        }) else { panic!("reaper excludes publisher") };

        // 2. Dead / impossible PID slot -> must be reaped.
        let dead_slot = LiveSlot {
            pid: 2_147_483_647,
            kind: LiveKind::Check,
            ..LiveSlot::EMPTY
        };
        assert!(write_slot_file(&cx, dir, "2147483647.slot", &dead_slot).is_ok(), "write dead slot");

        let Ok((found, reaped)) = scan() else { panic!("scan") };
        assert!(matches!(found.as_slice(), [slot] if slot.pid == self_pid && slot.target_str() == "blaze-cli"));
        assert_eq!(reaped, 1);

        // Second scan sees zero stale slots left to reap.
        let Ok((found2, reaped2)) = scan() else { panic!("scan") };
        assert_eq!(found2.len(), 1);
        assert_eq!(reaped2, 0);

        if self_start != 0 {
            live_slot.start_time_ns = if self_start == 1 { 2 } else { 1 };
            assert!(write_slot_file(&cx, dir, self_name.as_str(), &live_slot).is_ok(), "write reused slot");
            let Ok((remaining, count)) = scan() else { panic!("scan") };
            assert!(remaining.is_empty());
            assert_eq!(count, 1);
        }

        let Ok(corrupt) = Path::new("2147483647.slot") else { panic!("path") };
        let mut encoded = [0u8; SLOT_BYTES];
        dead_slot.encode(&mut encoded);
        let mut oversized = [0u8; SLOT_BYTES + 1];
        oversized[..SLOT_BYTES].copy_from_slice(&encoded);
        for bytes in [&b"bad"[..], oversized.as_slice()] {
            assert!(dir.publish_unsynced(&cx, &corrupt, Content::bytes(bytes), Unsynced::No).is_ok(),
                "write corrupt slot");
            assert!(scan().is_err());
            assert!(scan().is_err());
        }
    }
}

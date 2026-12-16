//! Discover live Blaze commands and reap stale slots.

use blaze_own::Vec;
use blaze_screen::{LiveSlot, MAX_TOP_PROCS, SLOT_BYTES};
use blaze_tool_rt::entry::CliError;
use bstd::Cx;
use bstd::fs::{Dir, FsKind, ReadWrite, Unsynced};
use bstd::mem::{Bytes, Frame};
use bstd::path::Path;

/// Maximum directory entries scanned in `<blaze_home>/v2/live` per poll (Rule 18 bound).
const MAX_SCAN_ENTRIES: usize = 256;

/// Scans `<blaze_home>/v2/live/*.slot`, decodes each 512-byte record, verifies OS process liveness
/// + `start_time_ns` identity via `blaze-sys`, automatically reaps stale dead `.slot` files, and
/// returns all verified live slots.
pub(crate) fn scan_and_reap_live_slots<'f>(
    cx: &Cx,
    dir: &Dir<ReadWrite>,
    frame: &'f Frame,
) -> Result<(Vec<LiveSlot, &'f Frame>, usize), CliError> {
    // Fs::open_dir also returns a handle before the first publisher creates the directory.
    let Some(entries) = dir.own_entries_if_there(cx)? else {
        return Ok((Vec::new_in(frame), 0));
    };
    if entries.len() > MAX_SCAN_ENTRIES {
        return Err(CliError::Text { what: "blaze top: live directory exceeds scan limit" });
    }
    let mut live = Vec::with_capacity_in(entries.len().min(MAX_TOP_PROCS), frame);
    let mut reaped = 0usize;
    let mut raw = Bytes::new_in(frame, "live slot read");

    for i in 0..entries.len() {
        let name = entries.name(i);
        let Some(stem) = name.strip_suffix(".slot") else {
            continue;
        };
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
        if raw.as_slice().len() != SLOT_BYTES {
            return Err(CliError::Text { what: "blaze top: invalid live slot length" });
        }
        let slot = LiveSlot::decode(raw.as_slice())
            .ok_or(CliError::Text { what: "blaze top: invalid live slot record" })?;
        if stem.starts_with('0') || stem.starts_with('+') || stem.parse::<u32>() != Ok(slot.pid)
            || i32::try_from(slot.pid).is_err()
        {
            return Err(CliError::Text { what: "blaze top: invalid live slot PID or filename" });
        }
        if [slot.phase_str(), slot.target_str(), slot.workspace_str()]
            .iter().any(|text| text.chars().any(char::is_control))
        {
            return Err(CliError::Text { what: "blaze top: control character in live slot" });
        }
        if blaze_sys::process_identity_matches(slot.pid, slot.start_time_ns) {
            if live.len() == MAX_TOP_PROCS {
                return Err(CliError::Text { what: "blaze top: too many live processes for snapshot" });
            }
            live.push(slot);
        } else {
            // Recheck before unlinking. A reused PID can already have
            // published a new record while we queried the old identity.
            let mut original = [0u8; SLOT_BYTES];
            original.copy_from_slice(raw.as_slice());
            raw.clear();
            if let Err(err) = dir.read_range_confined(cx, &rel, 0, SLOT_BYTES + 1, &mut raw) {
                if err.kind == FsKind::NotFound {
                    continue;
                }
                return Err(err.into());
            }
            if raw.as_slice() != original.as_slice() {
                return Err(CliError::Text { what: "blaze top: stale slot changed during scan" });
            }
            match dir.remove_unsynced(cx, &rel, Unsynced::No) {
                Ok(()) => reaped += 1,
                Err(err) if err.kind == FsKind::NotFound => {}
                Err(err) => return Err(err.into()),
            }
        }
    }
    live.sort_unstable_by_key(|slot| slot.pid);
    Ok((live, reaped))
}

#[cfg(test)]
mod tests {
    use super::*;
    use core::fmt::Write as _;
    use blaze_screen::{LIVE_FLAG_JIT, LiveKind};
    use blaze_tool_rt::monitor::write_slot_file;
    use bstd::fs::Content;
    use bstd::io::{Io, Limits, SimWorld};

    #[test]
    fn scan_and_reap_keeps_live_self_and_reaps_dead_and_mismatched_slots() {
        let io = Io::simulated(SimWorld::new(71, Limits::USUAL));
        let cx = io.cx(bstd::test::BUDGET, bstd::mem::TASK_FRAME).expect("root context");
        let fs = io.need_fs().expect("fs");
        let dir = fs.open_dir(&cx, &Path::new("live").unwrap()).expect("live dir");
        let frame = Frame::with_reserve(1 << 20, bstd::mem::Tag::Other).expect("frame");
        let (initial, reaped) = scan_and_reap_live_slots(&cx, &dir, &frame).expect("initial scan");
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
        write!(self_name, "{self_pid}.slot").expect("PID fits");
        write_slot_file(&cx, &dir, self_name.as_str(), &live_slot).expect("write self slot");

        // 2. Dead / impossible PID slot -> must be reaped.
        let dead_slot = LiveSlot {
            pid: 2_147_483_647,
            kind: LiveKind::Check,
            ..LiveSlot::EMPTY
        };
        write_slot_file(&cx, &dir, "2147483647.slot", &dead_slot).expect("write dead slot");

        let (found, reaped) = scan_and_reap_live_slots(&cx, &dir, &frame).expect("scan");
        assert_eq!(found.len(), 1);
        assert_eq!(found[0].pid, self_pid);
        assert_eq!(found[0].target_str(), "blaze-cli");
        assert_eq!(reaped, 1);

        // Second scan sees zero stale slots left to reap.
        let (found2, reaped2) = scan_and_reap_live_slots(&cx, &dir, &frame).expect("scan");
        assert_eq!(found2.len(), 1);
        assert_eq!(reaped2, 0);

        if self_start != 0 {
            live_slot.start_time_ns = if self_start == 1 { 2 } else { 1 };
            write_slot_file(&cx, &dir, self_name.as_str(), &live_slot).expect("write reused slot");
            let (remaining, count) = scan_and_reap_live_slots(&cx, &dir, &frame).expect("scan");
            assert!(remaining.is_empty());
            assert_eq!(count, 1);
        }

        let corrupt = Path::new("2147483647.slot").expect("path");
        let mut encoded = [0u8; SLOT_BYTES];
        dead_slot.encode(&mut encoded);
        let mut oversized = [0u8; SLOT_BYTES + 1];
        oversized[..SLOT_BYTES].copy_from_slice(&encoded);
        for bytes in [&b"bad"[..], oversized.as_slice()] {
            dir.publish_unsynced(&cx, &corrupt, Content::bytes(bytes), Unsynced::No)
                .expect("write corrupt slot");
            assert!(scan_and_reap_live_slots(&cx, &dir, &frame).is_err());
            assert!(scan_and_reap_live_slots(&cx, &dir, &frame).is_err());
        }
    }
}

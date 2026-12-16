//! Discover live Blaze commands and reap stale slots.

use blaze_own::{String, Vec};
use blaze_screen::LiveSlot;
use bstd::Cx;
use bstd::fs::{Dir, ReadWrite, Unsynced};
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
) -> (Vec<LiveSlot, &'f Frame>, usize) {
    let mut live = Vec::new_in(frame);
    let mut reaped = 0usize;

    let Ok(entries) = dir.own_entries(cx) else {
        return (live, reaped);
    };

    let limit = entries.len().min(MAX_SCAN_ENTRIES);
    let mut names: Vec<String<&'f Frame>, &'f Frame> = Vec::with_capacity_in(limit, frame);
    for i in 0..limit {
        let name = entries.name(i);
        if name.ends_with(".slot") {
            names.push(String::from_str_in(name, frame));
        }
    }

    for name in names.iter() {
        let Ok(rel) = Path::new(name.as_str()) else {
            continue;
        };
        let mut raw = Bytes::new_in(frame, "live slot read");
        if dir.read_all(cx, &rel, &mut raw).is_err() {
            continue;
        }
        match LiveSlot::decode(raw.as_slice()) {
            Some(slot) if blaze_sys::process_identity_matches(slot.pid, slot.start_time_ns) => {
                live.push(slot);
            }
            Some(_) | None => {
                if dir.remove_unsynced(cx, &rel, Unsynced::No).is_ok() {
                    reaped += 1;
                }
            }
        }
    }

    (live, reaped)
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
        let _ = write!(self_name, "{self_pid}.slot");
        write_slot_file(&cx, &dir, self_name.as_str(), &live_slot).expect("write self slot");

        // 2. Dead / impossible PID slot -> must be reaped.
        let dead_slot = LiveSlot {
            pid: 999_998,
            kind: LiveKind::Check,
            ..LiveSlot::EMPTY
        };
        write_slot_file(&cx, &dir, "999998.slot", &dead_slot).expect("write dead slot");

        // 3. Corrupt truncated slot -> must be reaped.
        dir.publish_unsynced(&cx, &Path::new("corrupt.slot").unwrap(), Content::bytes(b"bad"), Unsynced::No)
            .expect("write corrupt slot");

        // 4. Reused PID with mismatched start_time_ns -> must be reaped (when OS reports start time).
        if self_start != 0 {
            let reused = LiveSlot {
                pid: self_pid,
                start_time_ns: self_start ^ 0x5555,
                kind: LiveKind::Test,
                ..LiveSlot::EMPTY
            };
            write_slot_file(&cx, &dir, "reused.slot", &reused).expect("write reused slot");
        }

        let frame = Frame::with_reserve(1 << 20, bstd::mem::Tag::Other).expect("frame");
        let (found, reaped) = scan_and_reap_live_slots(&cx, &dir, &frame);
        assert_eq!(found.len(), 1);
        assert_eq!(found[0].pid, self_pid);
        assert_eq!(found[0].target_str(), "blaze-cli");
        let expected_reaped = if self_start != 0 { 3 } else { 2 };
        assert_eq!(reaped, expected_reaped);

        // Second scan sees zero stale slots left to reap.
        let (found2, reaped2) = scan_and_reap_live_slots(&cx, &dir, &frame);
        assert_eq!(found2.len(), 1);
        assert_eq!(reaped2, 0);
    }
}

//! Thin host driver for stateless `<blaze_home>/v2/live/<pid>.slot` process discovery.
//!
//! Every running Blaze command (`check`, `build`, `run`, `test`) registers a 512-byte
//! [`blaze_screen::LiveSlot`] via [`LiveSlotGuard`] on entry and removes it on [`Drop`]. Non-fatal
//! directory/write issues return an inert guard (`Option`) so live-slot registration never breaks a
//! build. When `blaze top` calls [`scan_and_reap_live_slots`], every `.slot` file is decoded and
//! verified against live OS process identity (`pid` + `start_time_ns`), automatically reaping stale
//! slots from crashed or `SIGKILL`ed builds.

use core::fmt::Write as _;

use blaze_own::{String, Vec};
use blaze_screen::{
    LIVE_FLAG_AOT, LIVE_FLAG_JIT, LIVE_FLAG_LIVE_RELOAD, LiveKind, LiveSlot, SLOT_BYTES,
};
use bstd::Cx;
use bstd::args::Args;
use bstd::env::Env;
use bstd::fs::{Content, Dir, Fs, ReadWrite, Unsynced};
use bstd::mem::{Bytes, Frame};
use bstd::path::Path;

/// Relative path inside an explicit `BLAZE_HOME` override directory.
const REL_V2_LIVE: &str = "v2/live";
/// Maximum directory entries scanned in `<blaze_home>/v2/live` per poll (Rule 18 bound).
const MAX_SCAN_ENTRIES: usize = 256;
/// Maximum byte length of a NUL-terminated host path stored inline for drop cleanup.
const MAX_HOST_PATH_BYTES: usize = 512;

/// Why live_slot.rs ignores optional telemetry registration errors without failing a build.
#[derive(Clone, Copy)]
enum Ignore {
    EnvReadOptional,
}

impl bstd::error::Why for Ignore {
    fn id(self) -> &'static str {
        match self {
            Ignore::EnvReadOptional => "live-slot-env-optional: live-slot registration is best-effort telemetry and never aborts a build when an env var is restricted or unavailable",
        }
    }
}

fn read_opt_env<'e>(env: Option<&'e Env>, name: &str) -> Option<&'e str> {
    match crate::env_var(env, name) {
        Ok(val) => val,
        Err(err) => {
            bstd::error::ignored(err, Ignore::EnvReadOptional);
            None
        }
    }
}

fn read_opt_user_home<'e>(env: Option<&'e Env>) -> Option<&'e str> {
    match crate::user_home(env) {
        Ok(val) => val,
        Err(err) => {
            bstd::error::ignored(err, Ignore::EnvReadOptional);
            None
        }
    }
}

/// Opens or creates `<blaze_home>/v2/live` through `bstd::fs::Fs`.
///
/// Honors `BLAZE_HOME` first (`<BLAZE_HOME>/v2/live`), falling back to `<user_home>/.blaze/v2/live`.
/// Returns `None` if neither home is configured or the directory cannot be opened.
pub(crate) fn open_live_dir(cx: &Cx, fs: &Fs, env: Option<&Env>) -> Option<Dir<ReadWrite>> {
    if let Some(blaze_home) = read_opt_env(env, blaze_paths::env_vars::BLAZE_HOME)
        && !blaze_home.is_empty()
    {
        let rel = Path::new(REL_V2_LIVE).ok()?;
        return fs.home(cx, blaze_home, &rel).ok();
    }
    let home = read_opt_user_home(env)?;
    if home.is_empty() {
        return None;
    }
    let rel = Path::new(blaze_paths::home::V2_LIVE).ok()?;
    fs.home(cx, home, &rel).ok()
}

/// Computes the host-filesystem NUL-terminated path of `<blaze_home>/v2/live/<pid>.slot` for
/// async/unwind-safe `unlink_at` cleanup in [`LiveSlotGuard::drop`].
fn format_host_slot_path(
    env: Option<&Env>,
    pid: u32,
    buf: &mut [u8; MAX_HOST_PATH_BYTES],
) -> Option<usize> {
    let (base, mid) = if let Some(bh) = read_opt_env(env, blaze_paths::env_vars::BLAZE_HOME)
        && !bh.is_empty()
    {
        (bh.trim_end_matches('/'), REL_V2_LIVE)
    } else if let Some(h) = read_opt_user_home(env)
        && !h.is_empty()
    {
        (h.trim_end_matches('/'), blaze_paths::home::V2_LIVE)
    } else {
        return None;
    };

    let mut name = blaze_screen::LineBuf::<32>::new();
    let _ = write!(name, "{pid}.slot");
    let parts: [&[u8]; 5] = [base.as_bytes(), b"/", mid.as_bytes(), b"/", name.as_str().as_bytes()];
    let total: usize = parts.iter().map(|p| p.len()).sum::<usize>() + 1;
    if total > buf.len() {
        return None;
    }
    let mut rest = &mut buf[..];
    for part in parts {
        let (head, tail) = rest.split_at_mut(part.len());
        head.copy_from_slice(part);
        rest = tail;
    }
    if let Some(nul) = rest.first_mut() {
        *nul = 0;
    }
    Some(total)
}

/// RAII guard that publishes `<blaze_home>/v2/live/<pid>.slot` on entry and removes it on drop.
///
/// If slot creation cannot proceed (e.g. unset `HOME` or read-only directory), holds `None` and
/// becomes a zero-cost no-op so it never interferes with a build.
pub(crate) struct LiveSlotGuard {
    active: Option<ActiveSlot>,
}

struct ActiveSlot {
    #[cfg(unix)]
    host_path_nul: [u8; MAX_HOST_PATH_BYTES],
    #[cfg(unix)]
    host_path_len: usize,
    dir: Dir<ReadWrite>,
    slot_file: [u8; 32],
    slot_file_len: usize,
    slot: LiveSlot,
}

impl LiveSlotGuard {
    /// Inert guard that writes and deletes nothing.
    pub(crate) fn inert() -> LiveSlotGuard {
        LiveSlotGuard { active: None }
    }

    /// Registers a live slot for `subcommand` (`check`, `build`, `run`, `test`, `jit-exec`),
    /// extracting target/flags/workspace directly from `args` and `env`.
    pub(crate) fn from_command_args(
        cx: &Cx,
        fs: &Fs,
        env: Option<&Env>,
        subcommand: &str,
        args: &Args,
    ) -> LiveSlotGuard {
        let kind = match subcommand {
            "check" => LiveKind::Check,
            "build" => LiveKind::Build,
            "run" | "jit-exec" => LiveKind::Run,
            "test" => LiveKind::Test,
            _ => return LiveSlotGuard::inert(),
        };
        let (flags, target, phase) = summarize_args(kind, args);
        let workspace = read_opt_env(env, "PWD")
            .filter(|s| !s.is_empty())
            .unwrap_or(".");
        Self::enter(cx, fs, env, kind, flags, target, workspace, phase)
    }

    /// Publishes a live slot for the current process inside `<blaze_home>/v2/live/<pid>.slot`.
    #[expect(clippy::too_many_arguments, reason = "explicit capability-passing live slot registration")]
    pub(crate) fn enter(
        cx: &Cx,
        fs: &Fs,
        env: Option<&Env>,
        kind: LiveKind,
        flags: u8,
        target: &str,
        workspace: &str,
        phase: &str,
    ) -> LiveSlotGuard {
        let Some(dir) = open_live_dir(cx, fs, env) else {
            return LiveSlotGuard::inert();
        };
        let (pid, ppid) = blaze_sys::current_pid_ppid();
        if pid == 0 {
            return LiveSlotGuard::inert();
        }
        let start_time_ns = blaze_sys::process_start_time_ns(pid).unwrap_or(0);
        let now_ms = blaze_sys::wall_clock_ms();

        let mut slot = LiveSlot {
            pid,
            ppid,
            start_time_ns,
            started_ms: now_ms,
            updated_ms: now_ms,
            kind,
            flags,
            ..LiveSlot::EMPTY
        };
        slot.set_phase(phase);
        slot.set_target(target);
        slot.set_workspace(workspace);

        if let Ok(proc_tel) = blaze_sys::sample_proc_telemetry(pid as i32) {
            slot.footprint_bytes = proc_tel.phys_footprint_bytes;
            slot.rss_bytes = proc_tel.rss_bytes;
            slot.read_bytes = proc_tel.disk_read_bytes;
            slot.write_bytes = proc_tel.disk_write_bytes;
            slot.threads = proc_tel.threads;
        }

        let mut name_buf = blaze_screen::LineBuf::<32>::new();
        let _ = write!(name_buf, "{pid}.slot");
        let name_bytes = name_buf.as_str().as_bytes();
        let mut slot_file = [0u8; 32];
        if let Some(dst) = slot_file.get_mut(..name_bytes.len()) {
            dst.copy_from_slice(name_bytes);
        }

        if write_slot_file(cx, &dir, name_buf.as_str(), &slot).is_err() {
            return LiveSlotGuard::inert();
        }

        #[cfg(unix)]
        let mut host_path_nul = [0u8; MAX_HOST_PATH_BYTES];
        #[cfg(unix)]
        let host_path_len = format_host_slot_path(env, pid, &mut host_path_nul).unwrap_or(0);

        LiveSlotGuard {
            active: Some(ActiveSlot {
                #[cfg(unix)]
                host_path_nul,
                #[cfg(unix)]
                host_path_len,
                dir,
                slot_file,
                slot_file_len: name_bytes.len(),
                slot,
            }),
        }
    }

    /// Updates phase and task progress in the published `.slot` record (no-op if inert).
    #[allow(dead_code, reason = "available for incremental engine phase/progress publishing")]
    pub(crate) fn update(&mut self, cx: &Cx, phase: &str, tasks_done: u32, tasks_total: u32) {
        let Some(active) = self.active.as_mut() else {
            return;
        };
        active.slot.updated_ms = blaze_sys::wall_clock_ms();
        active.slot.tasks_done = tasks_done;
        active.slot.tasks_total = tasks_total;
        active.slot.set_phase(phase);
        if let Some(name) = active
            .slot_file
            .get(..active.slot_file_len)
            .and_then(|b| core::str::from_utf8(b).ok())
        {
            let _ = write_slot_file(cx, &active.dir, name, &active.slot);
        }
    }
}

impl Drop for LiveSlotGuard {
    fn drop(&mut self) {
        let Some(active) = self.active.take() else {
            return;
        };
        #[cfg(unix)]
        if active.host_path_len > 1
            && let Some(slice) = active.host_path_nul.get(..active.host_path_len)
            && let Some(sys_path) = blaze_sys::Path::from_bytes_with_nul(slice)
        {
            let _ = blaze_sys::posix::proc::unlink_at(
                blaze_sys::posix::io::CWD,
                sys_path,
                blaze_sys::posix::proc::Unlink::File,
            );
        }
    }
}

fn write_slot_file(cx: &Cx, dir: &Dir<ReadWrite>, file_name: &str, slot: &LiveSlot) -> Result<(), ()> {
    let rel = Path::new(file_name).map_err(|_| ())?;
    let mut encoded = [0u8; SLOT_BYTES];
    slot.encode(&mut encoded);
    dir.publish_unsynced(cx, &rel, Content::bytes(&encoded), Unsynced::No)
        .map(|_| ())
        .map_err(|_| ())
}

fn summarize_args<'a>(kind: LiveKind, args: &'a Args) -> (u8, &'a str, &'static str) {
    let mut flags = 0u8;
    let mut pkg: Option<&'a str> = None;
    let mut bin: Option<&'a str> = None;
    let mut dir_pos: Option<&'a str> = None;

    let mut iter = args.each().skip(2).take_while(|a| *a != "--");
    while let Some(arg) = iter.next() {
        match arg {
            "-p" | "--package" => {
                if let Some(v) = iter.next() {
                    pkg = Some(v);
                }
            }
            "--bin" => {
                if let Some(v) = iter.next() {
                    bin = Some(v);
                }
            }
            "--jit" => flags |= LIVE_FLAG_JIT,
            "--aot-experimental" => flags |= LIVE_FLAG_AOT,
            "--live" | "--hot" => flags |= LIVE_FLAG_LIVE_RELOAD,
            other if other.starts_with("--package=") => {
                pkg = other.strip_prefix("--package=");
            }
            other if other.starts_with("--bin=") => {
                bin = other.strip_prefix("--bin=");
            }
            other if !other.starts_with('-') && dir_pos.is_none() => {
                dir_pos = Some(other);
            }
            _ => {}
        }
    }

    if matches!(kind, LiveKind::Run) && (flags & LIVE_FLAG_AOT) == 0 {
        flags |= LIVE_FLAG_JIT;
    } else if matches!(kind, LiveKind::Build) && (flags & LIVE_FLAG_AOT) == 0 {
        flags |= LIVE_FLAG_JIT;
    }

    let target = bin.or(pkg).or(dir_pos).unwrap_or("workspace");
    let phase = match kind {
        LiveKind::Check => "checking",
        LiveKind::Build => "building",
        LiveKind::Run => "running",
        LiveKind::Test => "testing",
        LiveKind::Top => "monitoring",
        LiveKind::Unknown => "active",
    };
    (flags, target, phase)
}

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
            _ => {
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

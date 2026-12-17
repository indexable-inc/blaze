//! Thin host driver for stateless `<blaze_home>/v2/live/<pid>.slot` process discovery.
//!
//! Every running Blaze command (`check`, `build`, `run`, `test`) registers a 512-byte
//! [`blaze_screen::LiveSlot`] via [`LiveSlotGuard`] on entry and removes it on [`Drop`]. Non-fatal
//! directory/write issues return an inert guard (`Option`) so live-slot registration never breaks a
//! build.

#![blaze::host_glue]

use core::fmt::Write as _;

use crate::entry::CliError;
use crate::home::HomeRoot;

use blaze_own::fixed::TextHead;
use blaze_screen::{Theme, ThemePreset};
#[cfg(unix)]
use blaze_sys::{Errno, Fd};
use blaze_screen::{
    LIVE_FLAG_AOT, LIVE_FLAG_JIT, LIVE_FLAG_LIVE_RELOAD, LiveKind, LiveSlot, SLOT_BYTES,
};
use bstd::Cx;
use bstd::args::Args;
use bstd::env::Env;
use bstd::fs::{Dir, FileLock, Fs, ReadWrite};
use bstd::path::Path;

/// Maximum byte length of a NUL-terminated host path stored inline for drop cleanup.
#[cfg(unix)]
const MAX_HOST_PATH_BYTES: usize = 512;

/// Why the monitor ignores optional telemetry registration errors without failing a build.
#[derive(Clone, Copy)]
enum Ignore {
    EnvReadOptional,
    SlotOptional,
    #[cfg(unix)]
    ThemeOptional,
    #[cfg(unix)]
    TerminalOptional,
}

impl bstd::error::Why for Ignore {
    fn id(self) -> &'static str {
        match self {
            Ignore::SlotOptional => "live-slot-optional: telemetry failures must not abort a command",
            #[cfg(unix)]
            Ignore::ThemeOptional => "monitor-theme-optional: keep defaults when the file cannot be read in full",
            #[cfg(unix)]
            Ignore::TerminalOptional => "monitor-output-optional: terminal redraw and restoration are best effort",
            Ignore::EnvReadOptional => "live-slot-env-optional: live-slot registration is best-effort telemetry and never aborts a build when an env var is restricted or unavailable",
        }
    }
}

fn read_opt_env<'e>(env: Option<&'e Env>, name: &str) -> Option<&'e str> {
    match crate::cli_util::env_var(env, name) {
        Ok(val) => val,
        Err(err) => {
            bstd::error::ignored(err, Ignore::EnvReadOptional);
            None
        }
    }
}

fn live_home<'e>(env: Option<&'e Env>) -> Option<HomeRoot<'e>> {
    match HomeRoot::from_env(env) {
        Ok(home) => home,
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
pub fn open_live_dir(cx: &Cx, fs: &Fs, env: Option<&Env>) -> Option<Dir<ReadWrite>> {
    match live_home(env)?.open_subpath(cx, fs, blaze_paths::home::V2_LIVE, cx.frame()) {
        Ok(dir) => Some(dir),
        Err(err) => {
            bstd::error::ignored(err, Ignore::SlotOptional);
            None
        }
    }
}

/// Computes the host-filesystem NUL-terminated path of `<blaze_home>/v2/live/<pid>.slot` for
/// async/unwind-safe `unlink_at` cleanup in [`LiveSlotGuard::drop`].
#[cfg(unix)]
fn format_host_slot_path(
    cx: &Cx,
    env: Option<&Env>,
    name: &str,
    buf: &mut [u8; MAX_HOST_PATH_BYTES],
) -> Option<usize> {
    let base = live_home(env)?.format_subpath(blaze_paths::home::V2_LIVE, cx.frame());
    // Cleanup must use the exact path, even if a display buffer would truncate it.
    let start = base.len().checked_add(1)?;
    let end = start.checked_add(name.len())?;
    if end >= buf.len() || base.as_bytes().contains(&0) || name.as_bytes().contains(&0) {
        return None;
    }
    buf.get_mut(..base.len())?.copy_from_slice(base.as_bytes());
    *buf.get_mut(base.len())? = b'/';
    buf.get_mut(start..end)?.copy_from_slice(name.as_bytes());
    *buf.get_mut(end)? = 0;
    end.checked_add(1)
}

/// RAII guard that publishes `<blaze_home>/v2/live/<pid>.slot` on entry and removes it on drop.
///
/// If slot creation cannot proceed (e.g. unset `HOME` or read-only directory), holds `None` and
/// becomes a zero-cost no-op so it never interferes with a build.
pub struct LiveSlotGuard {
    active: Option<ActiveSlot>,
}

struct ActiveSlot {
    #[cfg(unix)]
    host_path_nul: [u8; MAX_HOST_PATH_BYTES],
    #[cfg(unix)]
    host_path_len: usize,
}

impl LiveSlotGuard {
    /// Inert guard that writes and deletes nothing.
    fn inert() -> LiveSlotGuard {
        LiveSlotGuard { active: None }
    }

    /// Registers a live slot for `subcommand` (`check`, `build`, `run`, `test`, `jit-exec`),
    /// extracting target/flags/workspace directly from `args` and `env`.
    pub fn from_command_args(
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
            _other => return LiveSlotGuard::inert(),
        };
        let (flags, target, phase) = summarize_args(kind, args);
        let workspace = read_opt_env(env, "PWD")
            .filter(|s| !s.is_empty())
            .unwrap_or(".");
        Self::enter(cx, fs, env, kind, flags, target, workspace, phase)
    }

    /// Publishes a live slot for the current process inside `<blaze_home>/v2/live/<pid>.slot`.
    pub fn enter(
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

        let Ok(raw_pid) = i32::try_from(pid) else {
            return Self::inert();
        };
        match blaze_sys::sample_proc_telemetry(raw_pid) {
            Ok(proc_tel) => {
                slot.footprint_bytes = proc_tel.phys_footprint_bytes;
                slot.rss_bytes = proc_tel.rss_bytes;
                slot.read_bytes = proc_tel.disk_read_bytes;
                slot.write_bytes = proc_tel.disk_write_bytes;
                slot.threads = proc_tel.threads;
            }
            Err(err) => bstd::error::ignored(err, Ignore::SlotOptional),
        }

        let mut name_buf = blaze_screen::LineBuf::<32>::new();
        if let Err(err) = write!(name_buf, "{pid}.slot") {
            bstd::error::ignored(err, Ignore::SlotOptional);
            return LiveSlotGuard::inert();
        }

        #[cfg(unix)]
        let mut host_path_nul = [0u8; MAX_HOST_PATH_BYTES];
        #[cfg(unix)]
        let host_path_len = if cx.is_simulated() {
            // Simulated files must never cause host filesystem cleanup.
            0
        } else {
            // Never publish a host slot that the guard cannot name during cleanup.
            let Some(len) = format_host_slot_path(cx, env, name_buf.as_str(), &mut host_path_nul) else {
                return Self::inert();
            };
            len
        };

        if write_slot_file(cx, &dir, name_buf.as_str(), &slot).is_err() {
            return Self::inert();
        }

        LiveSlotGuard {
            active: Some(ActiveSlot {
                #[cfg(unix)]
                host_path_nul,
                #[cfg(unix)]
                host_path_len,
            }),
        }
    }
}

impl Drop for LiveSlotGuard {
    fn drop(&mut self) {
        let Some(active) = self.active.take() else {
            return;
        };
        #[cfg(not(unix))]
        let ActiveSlot {} = active;
        #[cfg(unix)]
        if let Some(sys_path) = active.host_path_nul.get(..active.host_path_len)
            .filter(|slice| slice.len() > 1)
            .and_then(blaze_sys::Path::from_bytes_with_nul)
        {
            if let Err(err) = blaze_sys::posix::proc::unlink_at(
                blaze_sys::posix::io::CWD,
                sys_path,
                blaze_sys::posix::proc::Unlink::File,
            ) {
                bstd::error::ignored(err, Ignore::SlotOptional);
            }
        }
    }
}

/// Permanent directory entry excluded from the live slot scan budget.
pub const LIVE_SLOT_LOCK: &str = "slots.lock";

/// Serialize publication with the reaper's final comparison and unlink. Slot
/// inodes change on every publish, so lock a permanent sibling instead.
pub fn with_live_slot_lock<T>(
    cx: &Cx,
    dir: &Dir<ReadWrite>,
    action: impl FnOnce(&FileLock) -> Result<T, CliError>,
) -> Result<T, CliError> {
    // A stalled monitor must not indefinitely delay optional registration.
    let path = Path::new(LIVE_SLOT_LOCK)?;
    let acquired = cx.with_timeout(core::time::Duration::from_millis(250), |child| {
        Ok(dir.lock_exclusive(child, &path))
    }).map_err(|err| CliError::UsageText(crate::cli_util::format_usage_text(&err)))?;
    let lock = acquired?;
    let result = action(&lock);
    match (result, lock.unlock(cx)) {
        (result, Ok(())) => result,
        (Ok(_), Err(err)) => Err(err.into()),
        (Err(err), Err(unlock)) => Err(CliError::UsageText(crate::cli_util::format_usage_text(
            // Reserve space for both failures in the 160-byte diagnostic.
            &format_args!("live slots: {}, unlock failed: {}",
                TextHead::<62>::shown(&err), TextHead::<62>::shown(&unlock)),
        ))),
    }
}

/// Only a canonical, positive host PID can name a slot in this directory.
pub fn valid_slot_name(file_name: &str, pid: u32) -> bool {
    let Some(stem) = file_name.strip_suffix(".slot") else {
        return false;
    };
    !stem.starts_with('0') && !stem.starts_with('+')
        && stem.parse::<u32>() == Ok(pid) && i32::try_from(pid).is_ok()
}

/// Publishes a live slot under its PID filename.
pub fn write_slot_file(cx: &Cx, dir: &Dir<ReadWrite>, file_name: &str, slot: &LiveSlot) -> Result<(), ()> {
    if !valid_slot_name(file_name, slot.pid) {
        return Err(());
    }
    let rel = Path::new(file_name).map_err(|err| bstd::error::ignored(err, Ignore::SlotOptional))?;
    let mut encoded = [0u8; SLOT_BYTES];
    slot.encode(&mut encoded);
    with_live_slot_lock(cx, dir, |lock| {
        lock.publish_unsynced(cx, &rel, &encoded)?;
        Ok(())
    }).map_err(|err| bstd::error::ignored(err, Ignore::SlotOptional))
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
            _other => {}
        }
    }

    if matches!(kind, LiveKind::Run | LiveKind::Build) && (flags & LIVE_FLAG_AOT) == 0 {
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

/// Bounded `EINTR`/`EAGAIN` write retries when flushing output to the host terminal (Rule 18).
#[cfg(unix)]
const MAX_WRITE_SPINS: usize = 256;
/// Maximum byte length read from `~/.config/blaze/theme.toml` (Rule 18 bounded read).
#[cfg(unix)]
const MAX_THEME_TOML_BYTES: usize = 8192;

/// Resolves a user [`Theme`] and [`ThemePreset`] via `blaze_screen::Theme::load` (Rule 30: one
/// theme-loading path shared by `blaze run` split-pane HUD and `blaze top`):
/// 1. Starts from [`Theme::GRUVBOX`].
/// 2. Applies optional `~/.config/blaze/theme.toml` (or `$XDG_CONFIG_HOME/blaze/theme.toml`).
/// 3. Applies `BLAZE_THEME=<preset>` if set.
/// 4. Applies optional CLI `--theme <preset>` override.
pub fn load_user_theme<'a>(
    var: impl Fn(&str) -> Option<&'a str>,
    cli_override: Option<&str>,
) -> Result<(Theme, ThemePreset), blaze_screen::ThemeParseError> {
    #[cfg(unix)]
    let mut raw = [0u8; MAX_THEME_TOML_BYTES + 1];
    #[cfg(unix)]
    let toml_text: Option<&str> = {
        let mut path_buf = [0u8; 512];
        build_theme_config_path(&var, &mut path_buf)
            .and_then(|path| read_bounded_file(path, &mut raw))
            .and_then(|len| raw.get(..len))
            .map(|bytes| {
                core::str::from_utf8(bytes).map_err(|err| blaze_screen::ThemeParseError {
                    line: 1 + bytes.iter().take(err.valid_up_to()).filter(|&&b| b == b'\n').count(),
                    kind: blaze_screen::ThemeParseErrorKind::InvalidValue,
                })
            })
            .transpose()?
    };
    #[cfg(not(unix))]
    let toml_text: Option<&str> = None;

    Theme::load(toml_text, var("BLAZE_THEME"), cli_override)
}

#[cfg(unix)]
fn build_theme_config_path<'a, 'b>(
    var: &impl Fn(&str) -> Option<&'a str>,
    buf: &'b mut [u8; 512],
) -> Option<blaze_sys::Path<'b>> {
    let (base, suffix) = if let Some(xdg) = var("XDG_CONFIG_HOME").filter(|s| !s.is_empty()) {
        (xdg.as_bytes(), b"/blaze/theme.toml" as &[u8])
    } else if let Some(home) = var("HOME").filter(|s| !s.is_empty()) {
        (home.as_bytes(), b"/.config/blaze/theme.toml" as &[u8])
    } else {
        return None;
    };
    let end = base.len().checked_add(suffix.len())?;
    let path = buf.get_mut(..=end)?;
    path.get_mut(..base.len())?.copy_from_slice(base);
    path.get_mut(base.len()..end)?.copy_from_slice(suffix);
    *path.get_mut(end)? = 0;
    blaze_sys::Path::from_bytes_with_nul(path)
}

#[cfg(unix)]
fn read_bounded_file(path: blaze_sys::Path<'_>, buf: &mut [u8]) -> Option<usize> {
    use blaze_sys::posix::io::{OpenFlags, open, read};
    let flags = OpenFlags::READ.with(OpenFlags::CLOSE_ON_EXEC).with(OpenFlags::NONBLOCK);
    let fd = match open(path, flags, 0) {
        Ok(fd) => fd,
        Err(Errno::NoEnt) => return None,
        Err(err) => {
            bstd::error::ignored(err, Ignore::ThemeOptional);
            return None;
        }
    };
    match read_complete(buf, |bytes| read(fd.fd(), bytes)) {
        Ok(len) => Some(len),
        Err(err) => {
            bstd::error::ignored(err, Ignore::ThemeOptional);
            None
        }
    }
}

/// Reserve the last byte for an overflow probe. Only EOF proves the file is complete.
#[cfg(unix)]
fn read_complete(
    buf: &mut [u8],
    mut read: impl FnMut(&mut [u8]) -> Result<usize, Errno>,
) -> Result<usize, Errno> {
    let mut len = 0usize;
    let mut interrupts = 0;
    while len < buf.len() {
        match read(buf.get_mut(len..).ok_or(Errno::Overflow)?) {
            Ok(0) => return Ok(len),
            Ok(n) => len = len.checked_add(n).ok_or(Errno::Overflow)?,
            Err(Errno::Intr) if interrupts < 16 => interrupts += 1,
            Err(err) => return Err(err),
        }
    }
    Err(Errno::FBig)
}

/// Bounded write-all helper over `blaze_sys::posix::io::write` (Rule 18, zero `std::io` panic).
#[cfg(unix)]
pub fn write_all_fd(fd: Fd, mut bytes: &[u8]) {
    let mut spins = 0usize;
    while !bytes.is_empty() {
        match blaze_sys::posix::io::write(fd, bytes) {
            Ok(0) => return bstd::error::ignored(Errno::Io, Ignore::TerminalOptional),
            Ok(n) => {
                let Some(rest) = bytes.get(n..) else {
                    return bstd::error::ignored(Errno::Overflow, Ignore::TerminalOptional);
                };
                bytes = rest;
                spins = 0;
            }
            Err(Errno::Intr | Errno::Again) if spins < MAX_WRITE_SPINS => {
                spins += 1;
            }
            Err(err) => return bstd::error::ignored(err, Ignore::TerminalOptional),
        }
    }
}

#[cfg(all(test, unix))]
mod tests {
    use super::{Errno, read_complete};

    #[test]
    fn theme_needs_eof_even_after_many_short_reads() {
        let mut buf = [0u8; 33];
        let mut remaining = 32usize;
        let result = read_complete(&mut buf, |out| {
            if remaining == 0 {
                return Ok(0);
            }
            remaining -= 1;
            out[0] = b' ';
            Ok(1)
        });
        assert_eq!(result, Ok(32));
        assert_eq!(read_complete(&mut buf, |out| Ok(out.len())), Err(Errno::FBig));
        assert_eq!(read_complete(&mut buf, |_| Err(Errno::Intr)), Err(Errno::Intr));
    }
}

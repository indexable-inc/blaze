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
#[cfg(unix)]
use blaze_sys::posix::io::{OpenFlags, OwnedFd, open, openat, read};
use blaze_screen::{
    LIVE_FLAG_AOT, LIVE_FLAG_JIT, LIVE_FLAG_LIVE_RELOAD, LiveKind, LiveSlot, SLOT_BYTES,
};
use bstd::Cx;
use bstd::args::Args;
use bstd::env::Env;
use bstd::fs::{Dir, FileLock, Fs, ReadWrite};
use bstd::path::Path;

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

/// Best-effort directory access for callers that only publish telemetry.
pub fn open_live_dir(cx: &Cx, fs: &Fs, env: Option<&Env>) -> Option<Dir<ReadWrite>> {
    match LiveDirectory::open(cx, fs, env) {
        Ok(live) => Some(live.dir),
        Err(err) => {
            bstd::error::ignored(err, Ignore::SlotOptional);
            None
        }
    }
}

/// Keep the validated home and the directory capability together for reaping.
pub struct LiveDirectory<'e> {
    dir: Dir<ReadWrite>,
    #[cfg(unix)]
    home: HomeRoot<'e>,
    #[cfg(not(unix))]
    lifetime: core::marker::PhantomData<&'e Env>,
}

impl<'e> LiveDirectory<'e> {
    pub fn open(cx: &Cx, fs: &Fs, env: Option<&'e Env>) -> Result<Self, CliError> {
        let home = HomeRoot::from_env(env)?
            .ok_or(CliError::Text { what: "missing BLAZE_HOME or HOME for live slots" })?;
        let dir = home.open_subpath(cx, fs, blaze_paths::home::V2_LIVE, cx.frame())
            .map_err(|err| CliError::UsageText(crate::cli_util::format_usage_text(&err)))?;
        Ok(Self {
            dir,
            #[cfg(unix)]
            home,
            #[cfg(not(unix))]
            lifetime: core::marker::PhantomData,
        })
    }

    pub fn dir(&self) -> &Dir<ReadWrite> {
        &self.dir
    }

    #[cfg(unix)]
    fn pin(&self) -> Result<OwnedFd, CliError> {
        use blaze_paths::home::names::{V2, V2_LIVE};
        let (base, folder) = self.home.split_for_fs()
            .map_err(|err| CliError::UsageText(crate::cli_util::format_usage_text(&err)))?;
        pin_directory(base, &[folder, V2, V2_LIVE])
            .map_err(|err| CliError::UsageText(crate::cli_util::format_usage_text(&err)))
    }

    /// Compare and unlink through the same pinned parent. A replaced parent
    /// cannot redirect the unlink between the final read and removal.
    pub fn reap_if_unchanged(
        &self,
        cx: &Cx,
        rel: &Path,
        original: &[u8; SLOT_BYTES],
        raw: &mut bstd::mem::Bytes<'_>,
    ) -> Result<bool, CliError> {
        use bstd::fs::{FsKind, Unsynced};
        let slot = LiveSlot::decode(original)
            .ok_or(CliError::Text { what: "invalid live slot record" })?;
        if !valid_slot_name(rel.as_str(), slot.pid) {
            return Err(CliError::Text { what: "invalid live slot filename" });
        }
        with_live_slot_lock(cx, &self.dir, |_| {
            #[cfg(unix)]
            if !cx.is_simulated() {
                let parent = self.pin()?;
                let reap = || -> Result<bool, Errno> {
                    let mut buf = [0u8; 32];
                    let name = blaze_sys::Path::in_buffer(rel.as_str().as_bytes(), &mut buf)?;
                    let fd = open_regular(parent.fd(), name)?;
                    let mut bytes = [0u8; SLOT_BYTES + 1];
                    let len = read_complete(&mut bytes, |out| read(fd.fd(), out))?;
                    if bytes.get(..len) != Some(original.as_slice()) {
                        return Ok(false);
                    }
                    blaze_sys::posix::proc::unlink_at(parent.fd(), name, blaze_sys::posix::proc::Unlink::File)?;
                    Ok(true)
                };
                return match reap() {
                    Ok(removed) => Ok(removed),
                    Err(Errno::NoEnt | Errno::FBig) => Ok(false),
                    Err(err) => Err(CliError::UsageText(crate::cli_util::format_usage_text(
                        &format_args!("cannot reap {rel}: {err}"),
                    ))),
                };
            }
            raw.clear();
            match self.dir.read_range_confined(cx, rel, 0, SLOT_BYTES + 1, raw) {
                Ok(_) if raw.as_slice() != original.as_slice() => return Ok(false),
                Ok(_) => {}
                Err(err) if err.kind == FsKind::NotFound => return Ok(false),
                Err(err) => return Err(err.into()),
            }
            self.dir.remove_unsynced(cx, rel, Unsynced::No)?;
            Ok(true)
        })
    }
}

/// Pin the configured root and walk only direct, non-symlink children.
/// Keep the descriptor for cleanup so renaming a parent cannot redirect unlink.
#[cfg(unix)]
fn pin_directory(root: &str, children: &[&str]) -> Result<OwnedFd, Errno> {
    if !root.starts_with('/') || root.split('/').any(|part| part == "." || part == "..") {
        return Err(Errno::Inval);
    }
    let mut buf = [0u8; 4096];
    let flags = OpenFlags::READ.with(OpenFlags::DIRECTORY).with(OpenFlags::CLOSE_ON_EXEC);
    let mut dir = open(blaze_sys::Path::in_buffer(root.as_bytes(), &mut buf)?, flags, 0)?;
    for &child in children {
        if ["", ".", ".."].contains(&child) || child.contains('/') {
            return Err(Errno::Inval);
        }
        let path = blaze_sys::Path::in_buffer(child.as_bytes(), &mut buf)?;
        dir = openat(dir.fd(), path, flags.with(OpenFlags::NO_FOLLOW), 0)?;
    }
    Ok(dir)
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
    dir: OwnedFd,
    #[cfg(unix)]
    name: blaze_screen::LineBuf<32>,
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
        let live = match LiveDirectory::open(cx, fs, env) {
            Ok(live) => live,
            Err(err) => {
                bstd::error::ignored(err, Ignore::SlotOptional);
                return Self::inert();
            }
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
        if let Err(err) = name_buf.write_fmt(format_args!("{pid}.slot")) {
            bstd::error::ignored(err, Ignore::SlotOptional);
            return LiveSlotGuard::inert();
        }

        let result = publish_slot(cx, live.dir(), name_buf.as_str(), &slot, || {
            #[cfg(unix)]
            if !cx.is_simulated() {
                return live.pin().map(Some);
            }
            Ok(None)
        });
        match result {
            #[cfg(unix)]
            Ok(Some(dir)) => Self { active: Some(ActiveSlot { dir, name: name_buf }) },
            #[cfg(not(unix))]
            Ok(Some(())) => Self::inert(),
            Ok(None) => Self::inert(),
            Err(err) => {
                bstd::error::ignored(err, Ignore::SlotOptional);
                Self::inert()
            }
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
        {
            let mut buf = [0u8; 32];
            let removed = blaze_sys::Path::in_buffer(active.name.as_str().as_bytes(), &mut buf)
                .and_then(|name| blaze_sys::posix::proc::unlink_at(
                    active.dir.fd(), name, blaze_sys::posix::proc::Unlink::File,
                ));
            if let Err(err) = removed {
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
    publish_slot(cx, dir, file_name, slot, || Ok(()))
        .map_err(|err| bstd::error::ignored(err, Ignore::SlotOptional))
}

fn publish_slot<T>(
    cx: &Cx,
    dir: &Dir<ReadWrite>,
    file_name: &str,
    slot: &LiveSlot,
    prepare: impl FnOnce() -> Result<T, CliError>,
) -> Result<T, CliError> {
    if !valid_slot_name(file_name, slot.pid) {
        return Err(CliError::Text { what: "invalid live slot name" });
    }
    if !valid_slot_text(slot) {
        return Err(CliError::Text { what: "control character in live slot" });
    }
    let rel = Path::new(file_name)?;
    let mut encoded = [0u8; SLOT_BYTES];
    slot.encode(&mut encoded);
    with_live_slot_lock(cx, dir, |lock| {
        // Acquiring the lock creates the parent directory on first publication.
        let prepared = prepare()?;
        lock.publish_unsynced(cx, &rel, &encoded)?;
        Ok(prepared)
    })
}

pub fn valid_slot_text(slot: &LiveSlot) -> bool {
    [slot.phase_str(), slot.target_str(), slot.workspace_str()]
        .iter().all(|text| !text.chars().any(char::is_control))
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

    if (kind == LiveKind::Run || kind == LiveKind::Build) && (flags & LIVE_FLAG_AOT) == 0 {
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
        read_theme(&var, &mut raw)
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
fn open_regular(dir: Fd, path: blaze_sys::Path<'_>) -> Result<OwnedFd, Errno> {
    use blaze_sys::posix::proc::{S_IFMT, S_IFREG, stat_fd};
    let flags = OpenFlags::READ.with(OpenFlags::CLOSE_ON_EXEC)
        .with(OpenFlags::NONBLOCK).with(OpenFlags::NO_FOLLOW);
    let fd = openat(dir, path, flags, 0)?;
    if stat_fd(fd.fd())?.st_mode & S_IFMT != S_IFREG {
        return Err(Errno::Inval);
    }
    Ok(fd)
}

#[cfg(unix)]
fn read_theme<'a>(var: &impl Fn(&str) -> Option<&'a str>, buf: &mut [u8]) -> Option<usize> {
    let dir = if let Some(xdg) = var("XDG_CONFIG_HOME").filter(|s| !s.is_empty()) {
        pin_directory(xdg, &["blaze"])
    } else {
        pin_directory(var("HOME")?, &[".config", "blaze"])
    };
    let file = dir.and_then(|dir| {
        let path = blaze_sys::Path::from_bytes_with_nul(b"theme.toml\0").ok_or(Errno::Inval)?;
        open_regular(dir.fd(), path)
    });
    let fd = match file {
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
    // Keep the offset and the 16-retry budget across all short reads.
    bstd::safety::eintr_retry(17, || {
        while len < buf.len() {
            let n = read(buf.get_mut(len..).ok_or(Errno::Overflow)?)?;
            if n == 0 {
                return Ok(len);
            }
            len = len.checked_add(n).ok_or(Errno::Overflow)?;
        }
        Err(Errno::FBig)
    }, |err| *err == Errno::Intr)
}

/// Bounded write-all helper over `blaze_sys::posix::io::write`.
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
            *out.first_mut().ok_or(Errno::Overflow)? = b' ';
            Ok(1)
        });
        assert!(result == Ok(32));
        assert!(read_complete(&mut buf, |out| Ok(out.len())) == Err(Errno::FBig));
        assert!(read_complete(&mut buf, |_| Err(Errno::Intr)) == Err(Errno::Intr));
    }

    #[test]
    fn short_reads_preserve_progress_and_share_the_interrupt_budget() {
        let mut buf = [0u8; 32];
        let mut calls = 0;
        let result = read_complete(&mut buf, |out| {
            calls += 1;
            if calls % 2 == 1 {
                return Err(Errno::Intr);
            }
            let byte = out.first_mut().ok_or(Errno::Overflow)?;
            *byte = b'x';
            Ok(1)
        });
        assert!(result == Err(Errno::Intr));
        assert!(calls == 33);
        assert!(buf.iter().take_while(|&&byte| byte == b'x').count() == 16);
    }
}

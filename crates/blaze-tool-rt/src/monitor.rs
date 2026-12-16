//! Thin host driver for stateless `<blaze_home>/v2/live/<pid>.slot` process discovery.
//!
//! Every running Blaze command (`check`, `build`, `run`, `test`) registers a 512-byte
//! [`blaze_screen::LiveSlot`] via [`LiveSlotGuard`] on entry and removes it on [`Drop`]. Non-fatal
//! directory/write issues return an inert guard (`Option`) so live-slot registration never breaks a
//! build.

#![blaze::host_glue]

use core::fmt::Write as _;

use crate::home::HomeRoot;

use blaze_screen::{Theme, ThemePreset};
#[cfg(unix)]
use blaze_sys::{Errno, Fd};
use blaze_screen::{
    LIVE_FLAG_AOT, LIVE_FLAG_JIT, LIVE_FLAG_LIVE_RELOAD, LiveKind, LiveSlot, SLOT_BYTES,
};
use bstd::Cx;
use bstd::args::Args;
use bstd::env::Env;
use bstd::fs::{Content, Dir, Fs, ReadWrite, Unsynced};
use bstd::path::Path;

/// Maximum byte length of a NUL-terminated host path stored inline for drop cleanup.
#[cfg(unix)]
const MAX_HOST_PATH_BYTES: usize = 512;

/// Why the monitor ignores optional telemetry registration errors without failing a build.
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
    live_home(env)?.open_subpath(cx, fs, blaze_paths::home::V2_LIVE, cx.frame()).ok()
}

/// Computes the host-filesystem NUL-terminated path of `<blaze_home>/v2/live/<pid>.slot` for
/// async/unwind-safe `unlink_at` cleanup in [`LiveSlotGuard::drop`].
#[cfg(unix)]
fn format_host_slot_path(
    cx: &Cx,
    env: Option<&Env>,
    pid: u32,
    buf: &mut [u8; MAX_HOST_PATH_BYTES],
) -> Option<usize> {
    let base = live_home(env)?.format_subpath(blaze_paths::home::V2_LIVE, cx.frame());
    let mut name = blaze_screen::LineBuf::<32>::new();
    let _ = write!(name, "{pid}.slot");
    let parts: [&[u8]; 3] = [base.as_bytes(), b"/", name.as_str().as_bytes()];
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

        if let Some(proc_tel) = i32::try_from(pid).ok().and_then(|raw| blaze_sys::sample_proc_telemetry(raw).ok()) {
            slot.footprint_bytes = proc_tel.phys_footprint_bytes;
            slot.rss_bytes = proc_tel.rss_bytes;
            slot.read_bytes = proc_tel.disk_read_bytes;
            slot.write_bytes = proc_tel.disk_write_bytes;
            slot.threads = proc_tel.threads;
        }

        let mut name_buf = blaze_screen::LineBuf::<32>::new();
        let _ = write!(name_buf, "{pid}.slot");
        if write_slot_file(cx, &dir, name_buf.as_str(), &slot).is_err() {
            return LiveSlotGuard::inert();
        }

        #[cfg(unix)]
        let mut host_path_nul = [0u8; MAX_HOST_PATH_BYTES];
        #[cfg(unix)]
        let host_path_len = if cx.is_simulated() {
            // Simulated files must never cause host filesystem cleanup.
            0
        } else {
            format_host_slot_path(cx, env, pid, &mut host_path_nul).unwrap_or(0)
        };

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
        #[cfg(unix)]
        if let Some(sys_path) = active.host_path_nul.get(..active.host_path_len)
            .filter(|slice| slice.len() > 1)
            .and_then(blaze_sys::Path::from_bytes_with_nul)
        {
            let _ = blaze_sys::posix::proc::unlink_at(
                blaze_sys::posix::io::CWD,
                sys_path,
                blaze_sys::posix::proc::Unlink::File,
            );
        }
    }
}

/// Publishes a live slot under its PID filename.
pub fn write_slot_file(cx: &Cx, dir: &Dir<ReadWrite>, file_name: &str, slot: &LiveSlot) -> Result<(), ()> {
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
    let mut raw = [0u8; MAX_THEME_TOML_BYTES];
    #[cfg(unix)]
    let toml_text: Option<&str> = {
        let mut path_buf = [0u8; 512];
        build_theme_config_path(&var, &mut path_buf)
            .and_then(|path| read_bounded_file(path, &mut raw))
            .and_then(|len| core::str::from_utf8(&raw[..len]).ok())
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
    let total = base.len().saturating_add(suffix.len()).saturating_add(1);
    if total > buf.len() {
        return None;
    }
    buf[..base.len()].copy_from_slice(base);
    buf[base.len()..base.len() + suffix.len()].copy_from_slice(suffix);
    buf[base.len() + suffix.len()] = 0;
    blaze_sys::Path::from_bytes_with_nul(&buf[..total])
}

#[cfg(unix)]
fn read_bounded_file(path: blaze_sys::Path<'_>, buf: &mut [u8]) -> Option<usize> {
    use blaze_sys::posix::io::{OpenFlags, open, read};
    let fd = open(path, OpenFlags::READ.with(OpenFlags::CLOSE_ON_EXEC), 0).ok()?;
    let mut len = 0usize;
    let mut reads = 0usize;
    while len < buf.len() && reads < 16 {
        match read(fd.fd(), &mut buf[len..]) {
            Ok(0) => break,
            Ok(n) => len = len.saturating_add(n).min(buf.len()),
            Err(Errno::Intr) => {}
            Err(_) => return None,
        }
        reads += 1;
    }
    Some(len)
}

/// Bounded write-all helper over `blaze_sys::posix::io::write` (Rule 18, zero `std::io` panic).
#[cfg(unix)]
pub fn write_all_fd(fd: Fd, mut bytes: &[u8]) {
    let mut spins = 0usize;
    while !bytes.is_empty() && spins < MAX_WRITE_SPINS {
        match blaze_sys::posix::io::write(fd, bytes) {
            Ok(0) => break,
            Ok(n) => {
                bytes = &bytes[n..];
                spins = 0;
            }
            Err(Errno::Intr | Errno::Again) => {
                spins += 1;
            }
            Err(_) => break,
        }
    }
}

//! Local lock and version cache reads and atomic sibling-tool file replacements.

#![blaze::host_glue]

use bstd::Cx;
use bstd::env::Env;
use bstd::fs::{Confined, Dir, EntryKind, FileLock, Fs, FsError, FsKind, FsOp, ReadWrite};
use bstd::mem::Bytes;
use bstd::path::Path;

use crate::cli_util::env_var;
use crate::entry::CliError;
use crate::home::HomeRoot;

pub const REPO_LOCK_FILE: &str = "blaze.lock";
pub const GLOBAL_LOCK_FILE: &str = "env.lock";
pub const LATEST_STABLE_FILE: &str = "latest-stable.json";
pub const MAX_ENV_FILE_BYTES: usize = 16 * 1024 * 1024;
pub const REPLACEMENT_LOCK_FILE: &str = ".blaze-write.lock";

/// Lock beside the destination, so that commands working from different roots
/// coordinate on the same inode. Keep that inode stable between writers.
pub fn replacement_lock(
    cx: &Cx,
    dir: &Dir<ReadWrite>,
    path: &Path,
) -> Result<FileLock, FsError> {
    // Replacing the lock itself would split writers across two inodes.
    let invalid_path = |kind| FsError {
        op: FsOp::Publish,
        path: dir.name().clone(),
        kind,
    };
    if path.file_name().eq_ignore_ascii_case(REPLACEMENT_LOCK_FILE) {
        return Err(invalid_path(FsKind::Confined(Confined::PrefixNotPath)));
    }
    let lock_component = |raw: &str| Path::new(raw).map_err(|error| {
        let reason = crate::cli_util::format_usage_text(&format_args!("invalid lock path: {error}"));
        invalid_path(FsKind::Driver(reason.as_str().into()))
    });
    let leaf = lock_component(REPLACEMENT_LOCK_FILE)?;
    let lock_path = match path.parent_str() {
        Some(raw) => lock_component(raw)?.join(&leaf),
        None => leaf,
    };
    dir.lock_exclusive(cx, &lock_path)
}

/// The native Linux and macOS lock publisher walks from the root descriptor
/// without following links, creates an exclusive sibling, and unlinks it on
/// write, sync or rename failure.
pub fn replace_synced(
    cx: &Cx,
    dir: &Dir<ReadWrite>,
    path: &Path,
    bytes: &[u8],
) -> Result<(), FsError> {
    let lock = replacement_lock(cx, dir, path)?;
    let result = lock.publish_synced(cx, path, bytes);
    let unlock = lock.unlock(cx);
    result.and(unlock)
}

/// Why `env_cmd` deliberately ignores optional cache/banner probes (never aborts a user command).
#[derive(Clone, Copy)]
pub enum Ignore {
    OptionalFreshnessProbe,
    OptionalEnvRead,
}

impl bstd::error::Why for Ignore {
    fn id(self) -> &'static str {
        match self {
            Ignore::OptionalFreshnessProbe => {
                "env-freshness-optional: local latest-stable.json or lockfile probe is best-effort 0-ms-RTT advisory telemetry and never fails the user's command"
            }
            Ignore::OptionalEnvRead => {
                "env-read-optional: optional environment variable check skipped when env capability is narrowed"
            }
        }
    }
}

pub fn read_opt_env<'e>(env: Option<&'e Env>, name: &str) -> Option<&'e str> {
    match env_var(env, name) {
        Ok(val) => val.filter(|s| !s.is_empty()),
        Err(err) => {
            bstd::error::ignored(err, Ignore::OptionalEnvRead);
            None
        }
    }
}

pub fn open_blaze_home_dir(cx: &Cx, fs: &Fs, env: Option<&Env>) -> Option<Dir<ReadWrite>> {
    let root = match HomeRoot::from_env(env) {
        Ok(root) => root?,
        Err(error) => {
            bstd::error::ignored(error, Ignore::OptionalEnvRead);
            return None;
        }
    };
    match root.open_dir(cx, fs) {
        Ok(dir) => Some(dir),
        Err(error) => {
            bstd::error::ignored(error, Ignore::OptionalFreshnessProbe);
            None
        }
    }
}

/// Only absence is optional. Both startup and environment commands read beneath the
/// directory grant without following links, even when the file is only advisory.
pub fn read_opt_file<'a, E>(
    cx: &Cx,
    dir: &Dir<ReadWrite>,
    rel_name: &'static str,
    arena: blaze_own::Arena<'a>,
) -> Result<Option<&'a str>, CliError<E>> {
    let path = Path::new(rel_name)?;
    let stamp = dir.look(cx, &path)?;
    match stamp.look.kind {
        EntryKind::Gone => return Ok(None),
        EntryKind::File => {}
        EntryKind::Link | EntryKind::Dir | EntryKind::Other | EntryKind::Unknown => {
            return Err(CliError::UsageText(crate::cli_util::format_usage_text(&format_args!(
                "{rel_name} must be a regular file"
            ))));
        }
    }
    let len = match usize::try_from(stamp.look.len) {
        Ok(len) if len <= MAX_ENV_FILE_BYTES => len,
        Ok(_) | Err(_) => {
            return Err(CliError::UsageText(crate::cli_util::format_usage_text(&format_args!(
                "{rel_name} exceeds {MAX_ENV_FILE_BYTES} bytes"
            ))));
        }
    };
    let mut bytes = Bytes::new_in(cx.frame(), "blaze-env file read");
    match dir.read_range_confined(cx, &path, 0, len + 1, &mut bytes) {
        Ok(read) => {
            if read != len || bytes.len() != len || dir.look(cx, &path)? != stamp {
                return Err(CliError::UsageText(crate::cli_util::format_usage_text(&format_args!(
                    "{rel_name} changed while reading"
                ))));
            }
            let text = core::str::from_utf8(bytes.as_slice()).map_err(|error| {
                CliError::UsageText(crate::cli_util::format_usage_text(&format_args!(
                    "invalid UTF-8 in {rel_name}: {error}"
                )))
            })?;
            arena.try_put_str(text).map(Some).map_err(|error| {
                CliError::UsageText(crate::cli_util::format_usage_text(&format_args!(
                    "cannot retain {rel_name}: {error}"
                )))
            })
        }
        Err(error) => Err(CliError::Fs(error)),
    }
}

#[cfg(test)]
mod tests {
    use super::{CliError, Path, REPO_LOCK_FILE, read_opt_file, replace_synced};
    use core::convert::Infallible;

    #[test]
    fn reject_oversized_env_file_before_reading_it() {
        let io = bstd::Io::sim(40);
        let Ok(cx) = io.cx(bstd::test::BUDGET, bstd::mem::TASK_FRAME) else { panic!("context") };
        let Ok(fs) = io.need_fs() else { panic!("filesystem") };
        let root = fs.root();
        let Some(file) = root.name().child(REPO_LOCK_FILE) else { panic!("file") };
        assert!(io.with_sim(|sim| sim.grow(&file, 1 << 40)).is_some(), "simulation");
        let read = read_opt_file::<Infallible>(&cx, &root, REPO_LOCK_FILE, cx.frame().arena());
        assert!(read.is_err_and(|error| {
            if let CliError::UsageText(msg) = error { msg.as_str().contains("exceeds") } else { false }
        }));
    }

    #[test]
    fn failed_replacement_keeps_previous_file_and_releases_lock() {
        let io = bstd::Io::sim(41);
        let Ok(cx) = io.cx(bstd::test::BUDGET, bstd::mem::TASK_FRAME) else { panic!("context") };
        let Ok(fs) = io.need_fs() else { panic!("filesystem") };
        let root = fs.root();
        let Ok(path) = Path::new("repo/blaze.lock") else { panic!("valid test path") };
        let read = || read_opt_file::<Infallible>(&cx, &root, "repo/blaze.lock", cx.frame().arena());
        assert!(read().is_ok_and(|value| value.is_none()));
        assert!(replace_synced(&cx, &root, &path, b"before").is_ok(), "first publish");
        let Ok(reserved) = Path::new("repo/.blaze-write.lock") else { panic!("valid test path") };
        assert!(replace_synced(&cx, &root, &reserved, b"replacement").is_err());
        assert!(replace_synced(&cx, &root.quota(1), &path, b"too long").is_err());
        assert!(matches!(read(), Ok(Some("before"))), "retained");
        assert!(replace_synced(&cx, &root, &path, b"ok").is_ok(), "lock released");
        assert!(matches!(read(), Ok(Some("ok"))), "replaced");
    }
}

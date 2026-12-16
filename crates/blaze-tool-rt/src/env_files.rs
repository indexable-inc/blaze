//! Local lock and version cache reads shared by the startup warning and environment commands.

#![blaze::host_glue]

use bstd::Cx;
use bstd::env::Env;
use bstd::fs::{Dir, Fs, FsKind, ReadWrite};
use bstd::mem::Bytes;
use bstd::path::Path;

use crate::cli_util::env_var;
use crate::entry::CliError;
use crate::home::HomeRoot;

pub const REPO_LOCK_FILE: &str = "blaze.lock";
pub const GLOBAL_LOCK_FILE: &str = "env.lock";
pub const LATEST_STABLE_FILE: &str = "latest-stable.json";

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
    let mut bytes = Bytes::new_in(cx.frame(), "blaze-env file read");
    match dir.read_all_confined(cx, &path, &mut bytes) {
        Ok(_) => {
            let text = core::str::from_utf8(bytes.as_slice()).map_err(|_| {
                CliError::UsageText(crate::cli_util::format_usage_text(&format_args!(
                    "invalid UTF-8 in {rel_name}"
                )))
            })?;
            arena.try_put_str(text).map(Some).map_err(|error| {
                CliError::UsageText(crate::cli_util::format_usage_text(&format_args!(
                    "cannot retain {rel_name}: {error}"
                )))
            })
        }
        Err(error) if error.kind == FsKind::NotFound => Ok(None),
        Err(error) => Err(CliError::Fs(error)),
    }
}

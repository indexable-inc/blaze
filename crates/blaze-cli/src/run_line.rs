//! The existing `From<EnvReadError> for CliError` in store.rs converts the
//! `EnvError` returned by `LineOpts::from_env` at each caller's `?`.
pub(crate) use blaze_cli_cmd::run_line::{
    LineOpts, RunLineError, RunStatusOut, StatusOpts, watched, watched_build, watched_run,
};

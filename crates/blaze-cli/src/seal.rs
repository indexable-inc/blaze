//! CLI diagnostics for last-answer record writes.

pub(crate) use blaze_cli_core::seal::{Plant, SEAL_MAGIC, Torn, open};
use blaze_run::guarded::GuardedVec;
use bstd::mem::Frame;

use crate::CliError;

pub(crate) fn seal<'f>(last: &[u8], leaves: &[u8], frame: &'f Frame) -> Result<GuardedVec<'f, u8>, CliError> {
    blaze_cli_core::seal::seal(last, leaves, frame).map_err(|err| CliError::Text { what: err.summary() })
}

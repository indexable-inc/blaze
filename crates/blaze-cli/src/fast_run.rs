//! Map fast-run setup failures at the CLI boundary.

use blaze_cli_core::fast_run::FastRunError;
pub(crate) use blaze_cli_core::fast_run::{
    BLAZE_INPROC_ENV, DirtySlotPatchOutcome, DirtySlotPatchStatus, FastRunEligibility,
    FastRunExecution, FastRunGate, FastRunMode, FastRunPolicy, FastRunProgramFacts,
    InprocIneligibleReason, StageBProgram, is_pure_or_sandboxed_inproc_eligible,
    try_patch_dirty_code_records,
};
use bstd::env::Env;

use crate::CliError;

impl From<FastRunError> for CliError {
    fn from(error: FastRunError) -> Self {
        Self::Text { what: error.summary() }
    }
}

pub(crate) fn read_opt_inproc_env(env: Option<&Env>) -> Result<Option<&str>, CliError> {
    blaze_cli_core::fast_run::read_opt_inproc_env(env).map_err(CliError::from)
}

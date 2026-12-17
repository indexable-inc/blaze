//! Convert sandbox configuration failures to CLI diagnostics.

pub(crate) use blaze_cli_sandbox::cap_sandbox::{
    BLAZE_CAP_MANIFEST_VAR, CapCliFlags, CapRunKind, apply_cap_env, materialize_cap_launch_paths,
    with_cap_bundle,
};
use blaze_cli_sandbox::cap_sandbox::CapSandboxError;
use blaze_own::fixed::FixedString;
use blaze_text::Writes;

use crate::CliError;

/// Converts [`CapSandboxError`] into [`CliError::CapSandbox`] using `blaze_text` (zero `core::fmt`).
pub(crate) fn to_cli_error(err: &CapSandboxError) -> CliError {
    let mut msg = FixedString::<256>::new();
    let _ = msg.show(err);
    CliError::CapSandbox(msg)
}

//! Instantiate the generic scope walk skipped by a standalone blaze-scope check.
//! Run `mblaze --check --workspace tools/mblaze/tests/scope_driver` from the repo root.

use blaze_own::Bump;
use blaze_scope::graph::Sysroot;
use blaze_scope::resolve::{CrateInput, Names, NamesError, SourceTexts, resolve_crates};
use blaze_scope::task::Serial;

struct Table;
impl<'a> SourceTexts<'a> for Table {}

pub fn check<'a>(
    inputs: &[CrateInput<'a>],
    sysroot: Sysroot,
    bump: Bump<'a>,
) -> Result<Names<'a>, NamesError<'a>> {
    resolve_crates(inputs, sysroot, &Table, &Serial, bump)
}

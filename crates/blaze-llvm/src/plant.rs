//! Bugs a control can plant (D165, rule 78): shipped code passes `NoPlant`, whose every `has`
//! is `false`; control tests pass these variants and their oracles must catch each one.

#![blaze::sans_io]

use blaze_own::planted::Plants;

/// A bug planted in the LLVM optimizing tier's lowering or remark extraction.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum OptPlant {
    /// Shipped behavior: no bug planted.
    None,
    /// Drops the first inlined callee remark from `Emitted::reads` (caught by stale-code test).
    DropInlinedRemark,
    /// Skips the explicit zero-divisor trap check on `udiv`/`sdiv`/`urem`/`srem` without `nonzero`.
    SkipDivZeroCheck,
}

impl Plants for OptPlant {}

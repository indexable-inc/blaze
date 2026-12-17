//! The toolchain as records (docs/plan/design/toolchain.md).
//!
//! - [`record`]: the manifest record ([`record::MAGIC`]): every toolchain crate with its source pack's
//!   digest and length, and per target the sysroot's units as blaze-unit-graph made them. Its
//!   footer, the BLAKE3 of its bytes, is the [`ToolchainId`].
//! - [`PINNED`]: the id this build of blaze opens, `PINNED`'s 64 hex digits read at compile
//!   time (the tool writes that file; it is data, not Rust).
//! - [`shelf`]: opening the manifest and a pack from the per-user shelf through the [`Shelf`]
//!   trait the driver implements: sizes held to their limits before a byte is read, digests
//!   checked once, a typed [`ToolchainError`] naming the digest and the folder looked in.
//!
//! The tool that cuts a toolchain from the tree is the script `scripts/src/bin/toolchain_cut.rs`.

#![no_std]
#![forbid(unsafe_code)]
#![feature(allocator_api, register_tool, custom_inner_attributes)]
#![register_tool(blaze)]
#![deny(blaze::std_use)]

pub mod implied;
pub mod record;
pub mod shelf;
pub mod side;

#[cfg(test)]
mod tests;

use core::fmt;

pub use implied::{ImplicitSysroot, RootFacts, SysrootUnits};
pub use record::{CrateRow, Role, ToolchainView, UnitKind, UnitRow};
pub use shelf::{Shelf, ToolchainError};
pub use side::{MACRO_TRIPLE, MacroSide, Side, SideName, SideSysroot, SideTriple, TargetSide};

/// A toolchain's identity: the BLAKE3 of its manifest record's bytes before the footer.
#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Debug)]
pub struct ToolchainId(pub [u8; 32]);

impl ToolchainId {
    /// The 64 hex digits a shelf file is named by.
    pub fn hex(&self) -> Hex {
        Hex::of(&self.0)
    }
}

impl fmt::Display for ToolchainId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.hex().as_str())
    }
}

/// Target-level extra cfg atoms for `triple` (empty for targets that need none).
pub fn target_extra_cfgs(_triple: &str) -> &'static [(&'static str, Option<&'static str>)] {
    &[]
}

/// The cfg atoms of `triple` from `view`. Returns `None` when `view` was not cut for `triple`.
pub fn target_cfg<'b>(
    view: &ToolchainView<'b>,
    triple: &str,
) -> Option<impl Iterator<Item = (&'b str, Option<&'b str>)> + 'b> {
    view.cfg(triple)
}

/// Builds a [`blaze_unit_graph::TargetDesc`] for `triple` from `view`, folding in
/// [`target_extra_cfgs`] (deduplicated and sorted by `TargetDesc::new`). Returns `None` when
/// `view` was not cut for `triple`.
pub fn target_desc<'a>(
    view: &ToolchainView<'_>,
    triple: &str,
    alloc: blaze_own::Alloc<'a>,
) -> Option<blaze_unit_graph::TargetDesc<'a>> {
    let atoms = target_cfg(view, triple)?;
    let cfg = atoms.map(|(name, value)| match value {
        Some(value) => blaze_unit_graph::CfgAtom::pair(name, value, alloc),
        None => blaze_unit_graph::CfgAtom::flag(name, alloc),
    });
    Some(blaze_unit_graph::TargetDesc::new(triple, cfg, alloc))
}

/// The toolchain's library units for `triple` on one side (`for_host`: what build scripts and
/// proc macros are given), found by their crates' roles; `None` when the manifest has no graph
/// for the triple or lacks one of the five.
pub fn sysroot(view: &ToolchainView<'_>, triple: &str, for_host: bool) -> Option<blaze_unit_graph::Sysroot> {
    match find_sysroot(view, view.units(triple)?, for_host) {
        Ok(units) => Some(units),
        Err(_missing_role) => None,
    }
}

fn find_sysroot<'b>(
    view: &ToolchainView<'b>,
    units: impl Iterator<Item = UnitRow<'b>>,
    for_host: bool,
) -> Result<blaze_unit_graph::Sysroot, Role> {
    use blaze_unit_graph::ToolchainUnit;
    let (mut core, mut alloc, mut std, mut proc_macro, mut bstd) = (None, None, None, None, None);
    // A target's unit count is a validated u32 field. Number before filtering.
    for (at, unit) in (0..u32::MAX).zip(units) {
        if unit.kind != UnitKind::Lib || unit.for_host != for_host {
            continue;
        }
        let slot = match view.krate(unit.krate).role {
            Role::Core => &mut core,
            Role::Alloc => &mut alloc,
            Role::Std => &mut std,
            Role::ProcMacro => &mut proc_macro,
            Role::Bstd => &mut bstd,
            Role::Library | Role::Blaze | Role::Registry => continue,
        };
        slot.get_or_insert(ToolchainUnit(at));
    }
    Ok(blaze_unit_graph::Sysroot {
        core: core.ok_or(Role::Core)?,
        alloc: alloc.ok_or(Role::Alloc)?,
        std: std.ok_or(Role::Std)?,
        proc_macro: proc_macro.ok_or(Role::ProcMacro)?,
        bstd: bstd.ok_or(Role::Bstd)?,
    })
}

/// The toolchain's `test` library unit (`library/test`, `Role::Library`, `lib == "test"`) for
/// `triple` on one side, if the manifest holds one.
pub fn test_unit(view: &ToolchainView<'_>, triple: &str, for_host: bool) -> Option<blaze_unit_graph::ToolchainUnit> {
    for (at, unit) in (0..u32::MAX).zip(view.units(triple)?) {
        if unit.kind != UnitKind::Lib || unit.for_host != for_host {
            continue;
        }
        let krate = view.krate(unit.krate);
        if krate.role == Role::Library && krate.lib == "test" {
            return Some(blaze_unit_graph::ToolchainUnit(at));
        }
    }
    None
}

/// 32 bytes as 64 lower-case hex digits, on the stack.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct Hex(blaze_own::TextHead<64>);

impl Hex {
    pub fn of(bytes: &[u8; 32]) -> Hex {
        let mut digits = [0; 64];
        Hex(blaze_own::TextHead::of(blaze_hex::encode_array_str(bytes, &mut digits)))
    }

    pub fn as_str(&self) -> &str {
        self.0.kept()
    }
}

impl fmt::Display for Hex {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.as_str())
    }
}

/// 64 lower-case hex digits, then an optional line feed, as 32 bytes; `None` for anything else.
pub const fn parse_hex(text: &[u8]) -> Option<[u8; 32]> {
    let digits = match text {
        [digits @ .., b'\n'] => digits,
        _ => text,
    };
    match blaze_hex::decode_lower_array::<32>(digits) {
        Ok(bytes) => Some(bytes),
        Err(_) => None,
    }
}

/// The toolchain this build of blaze opens: `crates/blaze-toolchain/PINNED`, which the tool
/// writes when it cuts the toolchain from this tree. A file that is not 64 lower-case hex
/// digits stops the build here.
pub const PINNED: ToolchainId = {
    let (valid, bytes) = match parse_hex(include_bytes!("../PINNED")) {
        Some(id) => (true, id),
        None => (false, [0; 32]),
    };
    assert!(valid, "crates/blaze-toolchain/PINNED is not 64 lower-case hex digits");
    ToolchainId(bytes)
};

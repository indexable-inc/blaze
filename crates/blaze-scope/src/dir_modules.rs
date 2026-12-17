//! Opt-in directory children for a single lowered module.

#![blaze::sans_io]

use blaze_id::ItemKey;
use blaze_own::{Alloc, Bump};
use blaze_surface::{ChildModDecl, DirModule, DirModuleError, WrittenVis};

use crate::GuardedVec;
use crate::task::{Fragment, LowerCx, Lowered, Walked, lower};

/// The fragment has insufficient source positions for its implicit children.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PositionOverflow;

/// Failure to discover the inventory or place implicit children after written items.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LowerDirModulesError<'t> {
    Discovery(DirModuleError<'t>),
    PositionOverflow(PositionOverflow),
}

/// Lower one module with implicit children from a source inventory.
/// Pass `""` for the root or a discovered module's path for `parent_dir`.
/// Only missing children request keys. For multiple modules, discover once and
/// call [`Lowered::merge_dir_modules`] on each [`lower`] result.
pub fn lower_with_dir_modules<'p: 't, 't, 'a: 't, W: Walked + ?Sized>(
    cx: LowerCx<'_, 'p, W>,
    fragment: Fragment<'_, 't>,
    bump: Bump<'a>,
    paths: &[&'t str],
    parent_dir: &str,
    scratch_alloc: Alloc<'_>,
    key: impl FnMut(DirModule<'t>) -> ItemKey,
) -> Result<Lowered<'t, 'a, 'a>, LowerDirModulesError<'t>> {
    let tree = blaze_surface::discover_dir_modules(paths, scratch_alloc)
        .map_err(LowerDirModulesError::Discovery)?;
    finish_lowering(lower(cx, fragment, bump), tree.children(parent_dir), key)
}

fn finish_lowering<'t, 'a: 't>(
    mut lowered: Lowered<'t, 'a, 'a>,
    children: &[DirModule<'t>],
    key: impl FnMut(DirModule<'t>) -> ItemKey,
) -> Result<Lowered<'t, 'a, 'a>, LowerDirModulesError<'t>> {
    lowered.merge_dir_modules(children, key).map_err(LowerDirModulesError::PositionOverflow)?;
    Ok(lowered)
}

impl<'t> Lowered<'t, '_, '_> {
    /// Append missing private children from one [`blaze_surface::DirModules::children`]
    /// slice after lowering explicit declarations. Written modules always win, including
    /// inline modules and unwalked `#[path]` overrides. The caller assigns each new child's
    /// key and provides its facts, using empty declarations for directory-only nodes.
    /// A cfg-disabled root and position overflow both leave declarations and keys untouched.
    pub fn merge_dir_modules(
        &mut self,
        children: &[DirModule<'t>],
        mut key: impl FnMut(DirModule<'t>) -> ItemKey,
    ) -> Result<(), PositionOverflow> {
        if self.cfg_disabled {
            return Ok(());
        }
        let alloc = self.decls.1;
        let decls = &mut self.decls.0;
        let scratch = self.reserved_mod_names.allocator();
        let mut ascii = GuardedVec::with_capacity_in(decls.mods.len(), scratch);
        let mut non_ascii = GuardedVec::new_in(scratch);
        let written = decls.mods.iter().map(|m| m.name).chain(self.reserved_mod_names.iter().copied());
        for name in written {
            if name.is_ascii() {
                ascii.push(name);
            } else {
                non_ascii.push(name);
            }
        }
        // Discovery yields ASCII names, but a written Unicode name may normalize to ASCII.
        ascii.sort_unstable();
        let missing = children.iter().filter(|child| {
            !(ascii.binary_search(&child.name).is_ok()
                || non_ascii.iter().any(|w| blaze_unicode::eq_canonical(w, child.name)))
        });
        let count = missing.clone().count();
        if count == 0 {
            return Ok(());
        }
        let last = decls.mods.iter().map(|m| m.pos)
            .chain(decls.uses.iter().map(|u| u.pos))
            .chain(decls.extern_crates.iter().map(|e| e.pos))
            .chain(decls.macro_rules.iter().map(|r| r.pos))
            .chain(decls.calls.iter().map(|c| c.pos))
            .max();
        let start = match last {
            Some(pos) => pos.checked_add(1).ok_or(PositionOverflow)?,
            None => 0,
        };
        let offset = u32::try_from(count - 1).map_err(|_| PositionOverflow)?;
        let end = start.checked_add(offset).ok_or(PositionOverflow)?;
        for (child, pos) in missing.zip(start..=end) {
            let module = key(*child);
            with alloc = alloc {
                decls.mods.push(ChildModDecl {
                    name: child.name,
                    module,
                    vis: WrittenVis::Private,
                    macro_use: false,
                    pos,
                });
            }
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests;

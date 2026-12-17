//! The `#[macro_export]` `macro_rules!` that macro expansions wrote, made bindings of the crate
//! root once every module of the crate is done.
//!
//! The Reference, "Macros By Example", "Path-based scope": a `#[macro_export]` macro is placed
//! in the crate root, so `use tokio::select;` names one that tokio's own `doc! { .. }` wrapper
//! wrote. In its own crate a macro-expanded export is not reachable by path (rustc's
//! deny-by-default `macro_expanded_macro_exports_accessed_by_absolute_paths`), so the root's
//! scope gains them only after its own modules are resolved: other crates read them there, and
//! `#[macro_use] extern crate` reads the crate root's `macro_exports`.

use blaze_hash::HashMap;
use blaze_id::ItemKey;
use blaze_own::cap::Vec;
use blaze_own::{Alloc, DropWith, replace_linear};
use blaze_surface::{Binding, BindingState, CrateRootBuilder, Def, DefKind, MacroShapes, Namespace, Origin, ScopeEntry, Visibility};

use crate::Resolved;
use crate::guarded::{GuardedVec, guard};

/// Adds every done module's expansion-written exports, and `in_made`, the exports written in
/// the text of a module whose `mod` item an expansion wrote (commonware-runtime's
/// `spawn_cell!` in `utils/cell.rs`, under `stability_scope! { pub mod utils; }`), to `root`'s
/// scope and to `crate_root`'s `macro_exports`. Returns the names exported twice (by two
/// expansions, or by an expansion and the crate's own text): the first by key is kept for
/// each, and the caller notes the rest.
pub fn publish_expanded_exports<'a>(
    done: &mut HashMap<ItemKey, Resolved<'a, &'a str>, Alloc<'a>>,
    in_made: &[(&'a str, ItemKey, MacroShapes)],
    root: ItemKey,
    crate_root: &mut CrateRootBuilder<'a, &'a str>,
) -> GuardedVec<'a, &'a str> using alloc: Alloc<'a> {
    let mut storage = guard(Vec::<(&'a str, ItemKey, MacroShapes, u16)>::new(), alloc);
    let written = &mut storage.0;
    for r in done.values() {
        written.extend_from_iter(r.scope.0.macro_exports.iter().map(|d| (d.name, d.def, d.shapes, d.expansion)));
    }
    // A made module's own text is inside the expansion that wrote its `mod` item: expansion 1,
    // macro-expanded as far as shadowing goes.
    written.extend_from_iter(in_made.iter().map(|&(name, def, shapes)| (name, def, shapes, 1)));
    let mut twice: GuardedVec<'a, &'a str> = GuardedVec::new_in(alloc);
    if written.is_empty() {
        return twice;
    }
    // Break even ties on the same definition independently of map traversal.
    written.sort_unstable();
    let Some(resolved) = done.get_mut(&root) else { return twice };
    let scope_alloc = resolved.scope.1;
    let scope = &mut resolved.scope.0;
    // Merge both sorted lists in one pass. An existing binding wins over every expansion,
    // otherwise only the first expansion for the name wins.
    let mut bindings = with alloc = scope_alloc { Vec::with_capacity(scope.bindings.len() + written.len()) };
    let mut exports = Vec::with_capacity(crate_root.macro_exports.len() + written.len());
    let mut pending = scope.bindings.as_slice();
    let mut pending_exports = crate_root.macro_exports.as_slice();
    let mut last: Option<&'a str> = None;
    for &(name, def, shapes, expansion) in written.iter() {
        let key = (Namespace::Macros, name);
        while let Some((entry, rest)) = pending.split_first() {
            if (entry.ns, entry.name) >= key {
                break;
            }
            with alloc = scope_alloc { bindings.push(*entry); }
            pending = rest;
        }
        let again = last == Some(name) || pending.first().map_or(false, |entry| (entry.ns, entry.name) == key);
        last = Some(name);
        if again {
            twice.push(name);
            continue;
        }
        let binding = Binding {
            def: Def { key: def, kind: DefKind::Macro(shapes) },
            vis: Visibility::Public,
            origin: Origin::MacroExport,
            expansion,
            state: BindingState::Determined,
        };
        with alloc = scope_alloc { bindings.push(ScopeEntry { ns: Namespace::Macros, name, binding }); }
        // Preserve lower-bound insertion even if an export has no matching root binding.
        while let Some((entry, rest)) = pending_exports.split_first() {
            if entry.0 >= name {
                break;
            }
            exports.push(*entry);
            pending_exports = rest;
        }
        exports.push((name, def, shapes));
    }
    with alloc = scope_alloc { bindings.extend_from_slice(pending); }
    exports.extend_from_slice(pending_exports);
    replace_linear(&mut scope.bindings, bindings).drop_with(scope_alloc);
    replace_linear(&mut crate_root.macro_exports, exports).drop_with(alloc);
    twice
}

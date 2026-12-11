//! Native Blaze ECS click actions and Explorer integration (replaces legacy C `FlecsScriptInput` / `FlecsRest`).
//!
//! Widgets attach [`ClickAct`] to clickable entities (e.g. `ArchiveRow` -> `"archive:open"`,
//! `Hang::disclose` -> `"toggle:{obj}"`). When the input pass activates an entity, [`click`] walks
//! up the parent chain and queues every matching [`ClickAct`] for `App::actions` to drain via [`drain`].
//! Behind `HARNESS_NATIVE_EXPLORER=1`, Blaze's native sans-IO `blaze_ecs::explorer` endpoint is logged.
use harness_native_flecs::prelude::*;
use std::sync::Mutex;

/// Action queued when a clickable entity (or one of its descendants) is clicked.
#[derive(Component, Clone, Debug, Default, PartialEq, Eq)]
pub struct ClickAct {
    pub action: ScriptString,
}

/// What clickable widgets asked for since the last frame's actions: `(action_name, alt_held)`.
static ACTS: Mutex<Vec<(String, bool)>> = Mutex::new(Vec::new());

/// The localhost port the Blaze ECS explorer listens on.
pub const EXPLORER_PORT: u16 = 27750;

/// Whether Blaze ECS's explorer is enabled (`HARNESS_NATIVE_EXPLORER=1`).
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Explorer {
    Off,
    On,
}

/// Register [`ClickAct`] and log Blaze ECS Explorer status when requested.
pub fn install(world: &World, explorer: Explorer) {
    world.component::<ClickAct>().writable();
    if explorer == Explorer::On {
        eprintln!(
            "harness-native: legacy C FlecsRest on port {EXPLORER_PORT} was removed; inspect via world API or blaze_ecs::explorer (WorldRef::handle_explorer_http)"
        );
    }
}

/// Dispatch a click on `target` (with Option held or not), walking `target` and its ancestors for [`ClickAct`].
pub fn click(world: &World, target: u64, alt: bool) {
    let w = world.world_ref();
    let mut cur = Some(w.entity_from_id(target));
    while let Some(e) = cur {
        if !e.is_alive() {
            break;
        }
        if let Some(act) = e.try_cloned::<&ClickAct>() {
            let name = act.action.as_str();
            if !name.is_empty() {
                ACTS.lock()
                    .unwrap_or_else(std::sync::PoisonError::into_inner)
                    .push((name.to_owned(), alt));
            }
        }
        cur = e.parent();
    }
}

/// Drain all queued click actions since the last call.
pub fn drain() -> Vec<(String, bool)> {
    core::mem::take(&mut *ACTS.lock().unwrap_or_else(std::sync::PoisonError::into_inner))
}

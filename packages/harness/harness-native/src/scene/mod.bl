//! Native Blaze ECS scenes for `harness-native` (replaces all `scene/*.flecs` scripts).
//!
//! Tokens, keybindings, and all 22 widget prefabs/templates are built directly into `blaze-ecs`
//! via typed Rust builders with zero `.flecs` script parsing and zero external C Flecs.
pub mod keys;
pub mod tokens;
pub mod widgets;

pub use crate::app::scene_world as world;

use harness_native_flecs::prelude::WorldRef;

/// Build all design tokens (`tone_*`, sizing, typography, springs, timing) into `w`.
pub fn build_tokens(w: WorldRef<'_>) {
    tokens::build(w);
}

/// Build all `hn.*` widget prefabs, templates, modules, theme roles, and sound cues in dependency order.
pub fn build_harness(w: WorldRef<'_>) {
    widgets::build(w);
}

/// Build default keybindings, actions, contexts, and menus into `w`.
pub fn build_keys(w: WorldRef<'_>) {
    keys::build(w);
}

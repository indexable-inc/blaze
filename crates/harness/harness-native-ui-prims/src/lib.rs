//! harness-native-ui-prims: the primitive prefabs and the one call that sets up the generic UI passes (den:docs/ui-model.md).
//!
//! The host calls [`register`] with the other components and calls [`scene::build_scenes`] after its tokens. The layout, draw and input
//! passes are modules (`harness-native-ui-layout`, `harness-native-ui-draw`, `harness-native-ui-input`) the host installs with its other built-in modules;
//! each frame it writes `Viewport` and `PointerState`, runs [`typeset`] with its typesetter, advances `Paint`, `progress`es,
//! and reads the painted nodes (`harness_native_ui_draw::painted_in`).
#![no_std]
#![forbid(unsafe_code)]
#![feature(register_tool)]
#![register_tool(blaze)]
#![deny(blaze::std_use)]

pub mod scene;

use harness_native_flecs::prelude::*;

pub use harness_native_ui_layout::{Estimate, Measure, typeset};
pub use scene::{build_examples, build_gallery, build_scenes, cue};

/// Register every api crate's components and relationships, before any scene, query or system uses them.
pub fn register(world: &World) {
    harness_native_ui_node_api::register(world);
    harness_native_ui_layout_api::register(world);
    harness_native_ui_text_api::register(world);
    harness_native_ui_state_api::register(world);
    harness_native_ui_browser_api::register(world);
    harness_native_ui_input_api::register(world);
    harness_native_ui_motion_api::register(world);
    harness_native_ui_look_api::register(world);
    harness_native_ui_draw_api::register(world);
    harness_native_ui_timeline_api::register(world);
    world.component::<scene::MissingToken>();
}

//! All 22 `hn.*` widget scene builders over `blaze-ecs` (replaces `scene/widgets/*.flecs`).
use harness_native_flecs::prelude::WorldRef;

pub mod archive;
pub mod chat;
pub mod chat_status;
pub mod context;
pub mod context_plate;
pub mod frame;
pub mod genui;
pub mod learn;
pub mod model_icons;
pub mod palette;
pub mod panes;
pub mod parts;
pub mod peek;
pub mod picker;
pub mod row;
pub mod rows;
pub mod sound;
pub mod stats;
pub mod steps;
pub mod theme;
pub mod tree;
pub mod web;

/// Build all `hn.*` widget prefabs, templates, and modules in exact dependency order.
pub fn build(w: WorldRef<'_>) {
    frame::build(w);
    parts::build(w);
    row::build(w);
    tree::build(w);
    model_icons::build(w);
    rows::build(w);
    panes::build(w);
    archive::build(w);
    chat_status::build(w);
    chat::build(w);
    learn::build(w);
    context_plate::build(w);
    context::build(w);
    peek::build(w);
    genui::build(w);
    steps::build(w);
    web::build(w);
    palette::build(w);
    picker::build(w);
    theme::build(w);
    stats::build(w);
    sound::build(w);
}

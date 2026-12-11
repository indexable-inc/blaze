//! Level slider prefabs (`ui::LevelTick`, `ui::LevelSlider`, ported from `scene/level.flecs`).

use super::{edge, fill, fit, fixed, flex_col, flex_row, grow, grow_w, pad, shape, size, text_style, var_f32};
use harness_native_flecs::prelude::*;
use harness_native_ui_input_api::{Cursor, Pointer, Pressable};
use harness_native_ui_layout_api::{Align, Background, FixedSize, Justify};
use harness_native_ui_look_api::Lift;
use harness_native_ui_motion_api::{Animate, Motion};

pub(crate) fn build(w: WorldRef<'_>) {
    let ui_node = w.lookup("ui::Node");
    let ui_row = w.lookup("ui::Row");
    let ui_col = w.lookup("ui::Column");
    let ui_line = w.lookup("ui::Line");
    let ui_spacer = w.lookup("ui::Spacer");
    let muted = w.lookup("Muted");
    let strong = w.lookup("Strong");

    let level_tick = var_f32(w, "level_tick");
    let level_gap = var_f32(w, "level_gap");
    let level_head_h = var_f32(w, "level_head_h");
    let size_level_head = var_f32(w, "size_level_head");
    let level_knob = var_f32(w, "level_knob");
    let level_groove_h = var_f32(w, "level_groove_h");
    let level_groove_radius = var_f32(w, "level_groove_radius");
    let level_omega = var_f32(w, "level_omega");
    let level_zeta = var_f32(w, "level_zeta");
    let size_level_scale = var_f32(w, "size_level_scale");
    let line_level_scale = var_f32(w, "line_level_scale");

    w.prefab("ui::LevelTick")
        .is_a(ui_node)
        .set(fill(w, "tone_level_tick"))
        .set(shape(level_tick / 2.0, 2.0, 0.0, 0.0))
        .set(size(fixed(level_tick), fixed(level_tick)));

    let slider = w
        .prefab("ui::LevelSlider")
        .is_a(ui_col)
        .add(Pressable::id())
        .set(Cursor { shape: Pointer::Arrow })
        .set(flex_col(level_gap, Align::Stretch, Justify::Start))
        .set(size(grow(), fit()));

    let head = slider
        .child("head")
        .is_a(ui_row)
        .set(flex_row(0.0, Align::Center, Justify::Start))
        .set(size(grow(), fixed(level_head_h)));
    head.child("label")
        .is_a(ui_line)
        .is_a(muted)
        .set(text_style(size_level_head, level_head_h, 0, 0, 0));
    head.child("gap").is_a(ui_spacer);
    head.child("value")
        .is_a(ui_line)
        .is_a(strong)
        .set(FixedSize { h: true, v: false })
        .set(text_style(size_level_head, level_head_h, 0, 0, 500));

    let track = slider
        .child("track")
        .is_a(ui_row)
        .set(flex_row(0.0, Align::Center, Justify::Start))
        .set(size(grow(), fixed(level_knob)));

    let groove = track
        .child("groove")
        .is_a(ui_col)
        .add(Background::id())
        .set(flex_col(0.0, Align::Stretch, Justify::Center));
    groove
        .child("bar")
        .is_a(ui_node)
        .set(fill(w, "tone_level_groove"))
        .set(shape(level_groove_radius, 2.0, 0.0, 0.0))
        .set(size(grow(), fixed(level_groove_h)));

    let tick_inset = (level_knob - level_tick) / 2.0;
    track
        .child("ticks")
        .is_a(ui_row)
        .add(Background::id())
        .set(flex_row(0.0, Align::Center, Justify::SpaceBetween))
        .set(pad(tick_inset, tick_inset, 0.0, 0.0));

    track
        .child("fill")
        .is_a(ui_node)
        .add(Animate::id())
        .set(Motion { omega: level_omega, zeta: level_zeta })
        .set(fill(w, "tone_level_fill"))
        .set(shape(level_groove_radius, 2.0, 0.0, 0.0))
        .set(size(grow_w(0.0001, 0.0, 0.0), fixed(level_groove_h)));

    track
        .child("knob")
        .is_a(ui_node)
        .set(fill(w, "tone_level_knob"))
        .set(edge(fill(w, "tone_level_knob_edge")))
        .set(shape(level_knob / 2.0, 2.0, 1.0, 0.0))
        .set(Lift { blur: 3.0, alpha: 0.22, dy: 1.0 })
        .set(size(fixed(level_knob), fixed(level_knob)));

    track
        .child("rest")
        .is_a(ui_node)
        .add(Animate::id())
        .set(Motion { omega: level_omega, zeta: level_zeta })
        .set(size(grow(), fixed(1.0)));

    let tone_level_scale = fill(w, "tone_level_scale");
    let scale = slider
        .child("scale")
        .is_a(ui_row)
        .set(flex_row(0.0, Align::Center, Justify::SpaceBetween))
        .set(size(grow(), fit()));
    scale
        .child("lo")
        .is_a(ui_line)
        .set(tone_level_scale)
        .set(text_style(size_level_scale, line_level_scale, 0, 0, 0));
    scale
        .child("hi")
        .is_a(ui_line)
        .set(tone_level_scale)
        .set(text_style(size_level_scale, line_level_scale, 0, 0, 0));
}

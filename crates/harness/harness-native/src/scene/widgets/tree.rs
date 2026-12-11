//! Sidebar tree leaf part prefabs in module `hn::tree` (ported from `scene/widgets/tree.flecs`).

use harness_native_flecs::prelude::*;
use harness_native_ui_input_api::{Cursor, Pointer};
use harness_native_ui_layout_api::{Align, Flex, FlexAxis, Justify, LayoutPriority, Padding, Size, SizeKind, Sizing};
use harness_native_ui_look_api::{Fill, HoverLook, Shape, TextStyle};
use harness_native_ui_text_api::{Icon, TextEdit, Truncate, TruncateMode};

pub fn build(w: WorldRef<'_>) {
    let _ = w.module("hn::tree");

    let tree_kind = w.var::<f32>("tree_kind");
    let tree_kind_gap = w.var::<f32>("tree_kind_gap");
    let size_row = w.var::<f32>("size_row");
    let line_row = w.var::<f32>("line_row");
    let weight_tree = w.var::<i32>("weight_tree");
    let size_run = w.var::<f32>("size_run");
    let tree_trail_max = w.var::<f32>("tree_trail_max");
    let size_caption = w.var::<f32>("size_caption");
    let chat_pick_radius = w.var::<f32>("chat_pick_radius");
    let chat_pick_h = w.var::<f32>("chat_pick_h");

    let tone_ink_faint = w.var::<Fill>("tone_ink_faint");
    let tone_ink = w.var::<Fill>("tone_ink");
    let tone_ink_strong = w.var::<Fill>("tone_ink_strong");
    let tone_ink_muted = w.var::<Fill>("tone_ink_muted");
    let tone_clear = w.var::<Fill>("tone_clear");
    let tone_hover = w.var::<Fill>("tone_hover");

    let ui_symbol = w.lookup("ui::Symbol");
    let ui_lead = w.lookup("ui::Lead");
    let ui_line = w.lookup("ui::Line");
    let ui_row = w.lookup("ui::Row");

    // hn::tree::Kind
    let kind = w
        .prefab("hn::tree::Kind")
        .is_a(ui_symbol)
        .set(Size { w: Sizing::fixed(tree_kind), h: Sizing::fixed(tree_kind) })
        .set(Padding { l: 0.0, r: tree_kind_gap, t: 0.0, b: 0.0 });

    // hn::tree::CmdKind
    w.prefab("hn::tree::CmdKind")
        .is_a(kind)
        .set(Icon { glyph: ScriptString::from("\u{EA85}") })
        .set(tone_ink_faint);

    // hn::tree::Head
    w.prefab("hn::tree::Head")
        .is_a(ui_lead)
        .set(tone_ink)
        .set(TextStyle { size: size_row, line: line_row, role: 0, bold: 0, weight: weight_tree, ..TextStyle::default() })
        .set(TextEdit {
            caret: 0,
            anchor: 0,
            mark_lo: 0,
            mark_hi: 0,
            focused: false,
            blink: false,
            since: 0.0,
            caret_dark: tone_ink_strong.dark,
            caret_light: tone_ink_strong.light,
        });

    // hn::tree::Cmd
    w.prefab("hn::tree::Cmd")
        .is_a(ui_lead)
        .set(tone_ink_muted)
        .set(TextStyle { size: size_run, line: 15.0, role: 0, bold: 0, weight: weight_tree, ..TextStyle::default() });

    // hn::tree::Trail
    w.prefab("hn::tree::Trail")
        .is_a(ui_line)
        .set(tone_ink_faint)
        .set(LayoutPriority { value: 1.0 })
        .set(Size { w: Sizing { kind: SizeKind::Fit, value: 0.0, min: 0.0, max: tree_trail_max }, h: Sizing::FIT })
        .set(Truncate { mode: TruncateMode::Tail })
        .set(TextStyle { size: size_caption, line: 14.0, role: 0, bold: 0, ..TextStyle::default() });

    // hn::tree::ProfileControl
    w.prefab("hn::tree::ProfileControl")
        .is_a(ui_row)
        .set(Cursor { shape: Pointer::Arrow })
        .set(tone_clear)
        .set(Shape { radius: chat_pick_radius, n: 4.0, border: 0.0, feather: 0.0 })
        .set(HoverLook { dark: tone_hover.dark, light: tone_hover.light, pad: 0.0, radius: -1.0 })
        .set(Flex { axis: FlexAxis::Row, gap: 0.0, align: Align::Center, justify: Justify::Center, wrap: false })
        .set(Size { w: Sizing::FIT, h: Sizing::fixed(chat_pick_h) })
        .set(Padding { l: 1.0, r: 1.0, t: 0.0, b: 0.0 });

    // hn::tree::Emotion
    w.prefab("hn::tree::Emotion")
        .is_a(ui_line)
        .set(Size { w: Sizing::FIT, h: Sizing::FIT })
        .set(Padding { l: 0.0, r: tree_kind_gap, t: 0.0, b: 0.0 })
        .set(TextStyle { size: size_row, line: line_row, role: 0, bold: 0, ..TextStyle::default() });
}

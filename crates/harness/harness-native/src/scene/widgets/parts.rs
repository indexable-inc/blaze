//! Small row, hover-help, kind-mark, and composer-bar prefabs (ported from `scene/widgets/parts.flecs`).

use crate::look::HoverShow;
use harness_native_flecs::prelude::*;
use harness_native_ui_input_api::{Action, Cursor, Pointer, Pressable, Tooltip};
use harness_native_ui_layout_api::{Align, FixedSize, Flex, FlexAxis, Justify, Opens, Padding, Side, Size, Sizing};
use harness_native_ui_look_api::{Edge, Fill, HoverLook, PressLook, Shape, Stroke, TextStyle};
use harness_native_ui_node_api::{Clip, Layer, Level, Placed, Windowed};
use harness_native_ui_text_api::{Icon, Mark, Vector};

pub fn build(w: WorldRef<'_>) {
    let dot_size = w.var::<f32>("dot_size");
    let dot_radius = w.var::<f32>("dot_radius");
    let badge_radius = w.var::<f32>("badge_radius");
    let badge_h = w.var::<f32>("badge_h");
    let size_badge = w.var::<f32>("size_badge");
    let line_badge = w.var::<f32>("line_badge");
    let radius_control = w.var::<f32>("radius_control");
    let label_inset = w.var::<f32>("label_inset");
    let tree_pad_r = w.var::<f32>("tree_pad_r");
    let chevron_box = w.var::<f32>("chevron_box");
    let icon_box = w.var::<f32>("icon_box");
    let chat_ring_stroke = w.var::<f32>("chat_ring_stroke");
    let size_label = w.var::<f32>("size_label");
    let weight_label = w.var::<i32>("weight_label");
    let size_caption = w.var::<f32>("size_caption");
    let disclose_w = w.var::<f32>("disclose_w");
    let row_h = w.var::<f32>("row_h");
    let menu_radius = w.var::<f32>("menu_radius");
    let tooltip_offset = w.var::<f32>("tooltip_offset");
    let tooltip_gap = w.var::<f32>("tooltip_gap");
    let tooltip_max_w = w.var::<f32>("tooltip_max_w");
    let tooltip_pad_x = w.var::<f32>("tooltip_pad_x");
    let tooltip_pad_y = w.var::<f32>("tooltip_pad_y");
    let size_body = w.var::<f32>("size_body");
    let line_menu = w.var::<f32>("line_menu");
    let size_menu_meta = w.var::<f32>("size_menu_meta");
    let chat_pick_radius = w.var::<f32>("chat_pick_radius");
    let chat_pick_h = w.var::<f32>("chat_pick_h");
    let chat_pick_pad_x = w.var::<f32>("chat_pick_pad_x");
    let size_chrome = w.var::<f32>("size_chrome");
    let line_chrome = w.var::<f32>("line_chrome");
    let weight_row = w.var::<i32>("weight_row");
    let chat_send = w.var::<f32>("chat_send");
    let chat_send_icon = w.var::<f32>("chat_send_icon");
    let chat_send_stroke = w.var::<f32>("chat_send_stroke");
    let chat_send_stop = w.var::<f32>("chat_send_stop");

    let tone_clear = w.var::<Fill>("tone_clear");
    let tone_error = w.var::<Fill>("tone_error");
    let tone_hover = w.var::<Fill>("tone_hover");
    let tone_press = w.var::<Fill>("tone_press");
    let tone_ink_faint = w.var::<Fill>("tone_ink_faint");
    let tone_ink_muted = w.var::<Fill>("tone_ink_muted");
    let tone_ink = w.var::<Fill>("tone_ink");
    let tone_ink_strong = w.var::<Fill>("tone_ink_strong");
    let tone_kind_claude = w.var::<Fill>("tone_kind_claude");
    let tone_kind_codex = w.var::<Fill>("tone_kind_codex");
    let tone_raised = w.var::<Fill>("tone_raised");
    let tone_line_strong = w.var::<Fill>("tone_line_strong");
    let tone_ground = w.var::<Fill>("tone_ground");
    let tone_wash = w.var::<Fill>("tone_wash");

    let ui_node = w.lookup("ui::Node");
    let ui_row = w.lookup("ui::Row");
    let ui_column = w.lookup("ui::Column");
    let ui_line = w.lookup("ui::Line");
    let ui_lead = w.lookup("ui::Lead");
    let ui_symbol = w.lookup("ui::Symbol");
    let ui_icon = w.lookup("ui::Icon");
    let ui_spacer = w.lookup("ui::Spacer");
    let ui_words = w.lookup("ui::Words");
    let strong = w.lookup("Strong");
    let muted = w.lookup("Muted");
    let faint = w.lookup("Faint");

    // hn::Dot
    w.prefab("hn::Dot")
        .is_a(ui_node)
        .set(tone_clear)
        .set(Size { w: Sizing::fixed(dot_size), h: Sizing::fixed(dot_size) })
        .set(Shape { radius: dot_radius, n: 2.0, border: 0.0, feather: 0.0 });

    // hn::Badge
    let badge = w
        .prefab("hn::Badge")
        .is_a(ui_row)
        .set(tone_clear)
        .set(Shape { radius: badge_radius, n: 4.0, border: 0.0, feather: 0.0 })
        .set(Flex { axis: FlexAxis::Row, gap: 0.0, align: Align::Center, justify: Justify::Center, wrap: false })
        .set(Size { w: Sizing::FIT, h: Sizing::fixed(badge_h) })
        .set(Padding { l: 0.0, r: 0.0, t: 0.0, b: 0.0 });
    badge
        .child("code")
        .is_a(ui_line)
        .set(tone_error)
        .set(TextStyle { size: size_badge, line: line_badge, role: 0, bold: 1, ..TextStyle::default() });

    // hn::DeviceRow
    let device_row = w
        .prefab("hn::DeviceRow")
        .is_a(ui_row)
        .add(Pressable::id())
        .set(Action { name: ScriptString::from("") })
        .set(Cursor { shape: Pointer::Arrow })
        .set(HoverLook { dark: tone_hover.dark, light: tone_hover.light, pad: 0.0, radius: radius_control })
        .set(Shape { radius: radius_control, n: 4.0, border: 0.0, feather: 0.0 })
        .set(Flex { axis: FlexAxis::Row, gap: 6.0, align: Align::Center, justify: Justify::Start, wrap: false })
        .add(Clip::id())
        .set(Size { w: Sizing::GROW, h: Sizing::fixed(0.0) })
        .set(Padding { l: label_inset, r: tree_pad_r, t: 0.0, b: 0.0 });
    device_row
        .child("disclosure")
        .is_a(ui_symbol)
        .is_a(faint)
        .set(Size { w: Sizing::fixed(chevron_box), h: Sizing::fixed(chevron_box) })
        .set(Icon { glyph: ScriptString::from("\u{EAB4}") });
    device_row
        .child("location")
        .is_a(ui_node)
        .set(Size { w: Sizing::fixed(icon_box), h: Sizing::fixed(icon_box) })
        .set(tone_clear)
        .set(Stroke { dark: tone_ink_faint.dark, light: tone_ink_faint.light })
        .set(Vector {
            d: ScriptString::from("M2 2.5 H14 V11 H2 Z M8 11 V14 M5 14 H11"),
            view_x: 0.0,
            view_y: 0.0,
            view_w: 16.0,
            view_h: 16.0,
            stroke_w: chat_ring_stroke,
            ..Vector::default()
        })
        .set(Tooltip { text: ScriptString::from("Local machine \u{B7} connected to the daemon on this computer") });
    device_row
        .child("name")
        .is_a(ui_lead)
        .is_a(faint)
        .set(TextStyle { size: size_label, line: 14.0, role: 0, bold: 1, weight: weight_label, ..TextStyle::default() });
    device_row.child("spacer").is_a(ui_spacer);
    device_row
        .child("count")
        .is_a(ui_line)
        .is_a(faint)
        .set(TextStyle { size: size_caption, line: 14.0, role: 0, bold: 0, ..TextStyle::default() })
        .set(HoverShow { row: 0, keep: false, away: false });

    // hn::Disclosure
    let disclosure = w
        .prefab("hn::Disclosure")
        .is_a(ui_row)
        .add(Pressable::id())
        .set(Action { name: ScriptString::from("") })
        .set(Flex { axis: FlexAxis::Row, gap: 0.0, align: Align::Center, justify: Justify::Center, wrap: false })
        .set(Size { w: Sizing::fixed(disclose_w), h: Sizing::fixed(row_h) })
        .set(Padding { l: 0.0, r: 0.0, t: 0.0, b: 0.0 });
    disclosure
        .child("icon")
        .is_a(ui_symbol)
        .is_a(faint)
        .set(Size { w: Sizing::fixed(chevron_box), h: Sizing::fixed(chevron_box) });

    // hn::Kind
    let kind = w.prefab("hn::Kind");
    kind.child("claude").is_a(ui_icon).set(Mark { name: ScriptString::from("claude") }).set(tone_kind_claude);
    kind.child("codex").is_a(ui_icon).set(Mark { name: ScriptString::from("openai") }).set(tone_kind_codex);
    kind.child("cursor").is_a(ui_icon).set(Mark { name: ScriptString::from("cursor") }).set(tone_ink_muted);
    kind.child("shell").is_a(ui_symbol).set(Icon { glyph: ScriptString::from("\u{EA85}") }).set(tone_ink_muted);
    kind.child("other").is_a(ui_symbol).set(Icon { glyph: ScriptString::from("\u{EB8A}") }).set(tone_ink_muted);

    // hn::HoverHelp
    let hover_help = w
        .prefab("hn::HoverHelp")
        .is_a(ui_column)
        .add(Placed::id())
        .add(Windowed::id())
        .add(Clip::id())
        .set(Layer { level: Level::Overlay })
        .set(tone_raised)
        .set(Edge { dark: tone_line_strong.dark, light: tone_line_strong.light })
        .set(Shape { radius: menu_radius, n: 4.0, border: 1.0, feather: 0.0 })
        .set(Side { edge: Opens::Bottom, dx: tooltip_offset, dy: tooltip_offset, align: Align::Start })
        .set(Flex { axis: FlexAxis::Column, gap: tooltip_gap, align: Align::Stretch, justify: Justify::Start, wrap: false })
        .set(Size { w: Sizing { kind: harness_native_ui_layout_api::SizeKind::Fit, value: 0.0, min: 0.0, max: tooltip_max_w }, h: Sizing::FIT })
        .set(Padding { l: tooltip_pad_x, r: tooltip_pad_x, t: tooltip_pad_y, b: tooltip_pad_y });
    hover_help
        .child("title")
        .is_a(ui_words)
        .is_a(strong)
        .set(TextStyle { size: size_body, line: line_menu, role: 0, bold: 1, weight: weight_label, ..TextStyle::default() });
    hover_help
        .child("detail")
        .is_a(ui_words)
        .is_a(muted)
        .set(TextStyle { size: size_menu_meta, line: line_menu, role: 0, bold: 0, ..TextStyle::default() });

    // hn::ChatBarControl
    w.prefab("hn::ChatBarControl")
        .is_a(ui_row)
        .set(Cursor { shape: Pointer::Arrow })
        .set(tone_clear)
        .set(Shape { radius: chat_pick_radius, n: 4.0, border: 0.0, feather: 0.0 })
        .set(HoverLook { dark: tone_hover.dark, light: tone_hover.light, pad: 0.0, radius: -1.0 })
        .set(PressLook { dark: tone_press.dark, light: tone_press.light })
        .set(Flex { axis: FlexAxis::Row, gap: 0.0, align: Align::Center, justify: Justify::Center, wrap: false })
        .set(Size { w: Sizing::FIT, h: Sizing::fixed(chat_pick_h) })
        .set(Padding { l: chat_pick_pad_x, r: chat_pick_pad_x, t: 0.0, b: 0.0 });

    // hn::ChatBarWord
    w.prefab("hn::ChatBarWord")
        .is_a(ui_line)
        .set(tone_ink_muted)
        .set(FixedSize { h: true, v: false })
        .set(TextStyle { size: size_chrome, line: line_chrome, role: 0, bold: 0, weight: weight_row, ..TextStyle::default() });

    // hn::ChatSendLook
    let send_look = w
        .prefab("hn::ChatSendLook")
        .is_a(ui_row)
        .set(Cursor { shape: Pointer::Arrow })
        .set(Shape { radius: chat_send / 2.0, n: 2.0, border: 0.0, feather: 0.0 })
        .set(Flex { axis: FlexAxis::Row, gap: 0.0, align: Align::Center, justify: Justify::Center, wrap: false })
        .set(Size { w: Sizing::fixed(chat_send), h: Sizing::fixed(chat_send) });

    // hn::ChatSend
    let chat_send_pf = w
        .prefab("hn::ChatSend")
        .is_a(send_look)
        .add(Pressable::id())
        .set(Action { name: ScriptString::from("") })
        .set(Tooltip { text: ScriptString::from("Send") })
        .set(tone_ink_strong)
        .set(PressLook { dark: tone_ink.dark, light: tone_ink.light });
    chat_send_pf
        .child("arrow")
        .is_a(ui_node)
        .set(tone_clear)
        .set(Stroke { dark: tone_ground.dark, light: tone_ground.light })
        .set(Size { w: Sizing::fixed(chat_send_icon), h: Sizing::fixed(chat_send_icon) })
        .set(Vector {
            d: ScriptString::from("M8 13 V3.5 M3.75 7.5 L8 3.25 L12.25 7.5"),
            view_x: 0.0,
            view_y: 0.0,
            view_w: 16.0,
            view_h: 16.0,
            inset_l: 0.0,
            inset_t: 0.0,
            inset_r: 0.0,
            inset_b: 0.0,
            stroke_w: chat_send_stroke,
            ..Vector::default()
        });

    // hn::ChatSendOff
    let chat_send_off = w
        .prefab("hn::ChatSendOff")
        .is_a(send_look)
        .set(tone_wash);
    chat_send_off
        .child("arrow")
        .is_a(ui_node)
        .set(tone_clear)
        .set(Stroke { dark: tone_ink_faint.dark, light: tone_ink_faint.light })
        .set(Size { w: Sizing::fixed(chat_send_icon), h: Sizing::fixed(chat_send_icon) })
        .set(Vector {
            d: ScriptString::from("M8 13 V3.5 M3.75 7.5 L8 3.25 L12.25 7.5"),
            view_x: 0.0,
            view_y: 0.0,
            view_w: 16.0,
            view_h: 16.0,
            inset_l: 0.0,
            inset_t: 0.0,
            inset_r: 0.0,
            inset_b: 0.0,
            stroke_w: chat_send_stroke,
            ..Vector::default()
        });

    // hn::ChatSendStop
    let chat_send_stop_pf = w
        .prefab("hn::ChatSendStop")
        .is_a(send_look)
        .add(Pressable::id())
        .set(Action { name: ScriptString::from("") })
        .set(Tooltip { text: ScriptString::from("Stop") })
        .set(tone_ink_strong)
        .set(PressLook { dark: tone_ink.dark, light: tone_ink.light });
    chat_send_stop_pf
        .child("square")
        .is_a(ui_node)
        .set(tone_ground)
        .set(Shape { radius: 2.0, n: 4.0, border: 0.0, feather: 0.0 })
        .set(Size { w: Sizing::fixed(chat_send_stop), h: Sizing::fixed(chat_send_stop) });
}

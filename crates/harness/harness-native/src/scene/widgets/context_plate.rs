//! Context meter popover prefabs (`hn::ChatContextPop`, `hn::ChatContextPie`, ported from `scene/widgets/context_plate.flecs`).

use harness_native_flecs::prelude::*;
use harness_native_ui_layout_api::{Align, Flex, FlexAxis, Justify, Opens, Overlay, Padding, Side, Size, Sizing};
use harness_native_ui_look_api::{Fill, TextStyle};
use harness_native_ui_text_api::{Text, Vector};

fn tok(w: WorldRef<'_>, name: &str) -> f32 {
    w.try_var::<f32>(name)
        .or_else(|| w.try_var::<f64>(name).map(|v| v as f32))
        .or_else(|| w.try_var::<i32>(name).map(|v| v as f32))
        .unwrap_or_else(|| panic!("missing numeric token {name}"))
}

pub fn build(w: WorldRef<'_>) {
    let menu_gap = tok(w, "menu_gap");
    let chat_ctx_gap = tok(w, "chat_ctx_gap");
    let chat_ctx_w = tok(w, "chat_ctx_w");
    let chat_ctx_pad = tok(w, "chat_ctx_pad");
    let chat_ctx_bar_pad = tok(w, "chat_ctx_bar_pad");
    let chat_ctx_pie = tok(w, "chat_ctx_pie");
    let size_ctx_pct = tok(w, "size_ctx_pct");
    let line_ctx_pct = tok(w, "line_ctx_pct");
    let size_caption = tok(w, "size_caption");

    let tone_line = w.var::<Fill>("tone_line");

    w.prefab("hn::ChatContextPop")
        .is_a(w.lookup("ui::Menu"))
        .set(Side { edge: Opens::Right, dx: menu_gap, dy: 0.0, align: Align::Start })
        .set(Flex { axis: FlexAxis::Column, gap: chat_ctx_gap, align: Align::Stretch, justify: Justify::Start, wrap: false })
        .set(Size { w: Sizing::fixed(chat_ctx_w), h: Sizing::FIT })
        .set(Padding { l: chat_ctx_pad, r: chat_ctx_pad, t: chat_ctx_pad, b: chat_ctx_pad });

    let pie = w
        .prefab("hn::ChatContextPie")
        .is_a(w.lookup("ui::Row"))
        .set(Flex { axis: FlexAxis::Row, gap: 0.0, align: Align::Center, justify: Justify::Center, wrap: false })
        .set(Size { w: Sizing::GROW, h: Sizing::FIT })
        .set(Padding { l: 0.0, r: 0.0, t: chat_ctx_bar_pad, b: chat_ctx_bar_pad });

    let chart = pie
        .child("chart")
        .is_a(w.lookup("ui::ZStack"))
        .set(Flex { axis: FlexAxis::Z, gap: 0.0, align: Align::Center, justify: Justify::Center, wrap: false })
        .set(Size { w: Sizing::fixed(chat_ctx_pie), h: Sizing::fixed(chat_ctx_pie) });

    chart
        .child("track")
        .is_a(w.lookup("ui::Node"))
        .add(Overlay::id())
        .set(tone_line)
        .set(Vector {
            d: ScriptString::from(
                "M50 2 A48 48 0 1 1 50 98 A48 48 0 1 1 50 2 Z M50 16 A34 34 0 1 0 50 84 A34 34 0 1 0 50 16 Z",
            ),
            view_x: 0.0,
            view_y: 0.0,
            view_w: 100.0,
            view_h: 100.0,
            stroke_w: 0.0,
            ..Vector::default()
        });

    chart
        .child("slices")
        .is_a(w.lookup("ui::ZStack"))
        .add(Overlay::id())
        .set(Flex { axis: FlexAxis::Z, gap: 0.0, align: Align::Start, justify: Justify::Start, wrap: false });

    let mid = chart
        .child("mid")
        .is_a(w.lookup("ui::Column"))
        .set(Flex { axis: FlexAxis::Column, gap: 0.0, align: Align::Center, justify: Justify::Center, wrap: false })
        .set(Size { w: Sizing::fixed(chat_ctx_pie * 0.62), h: Sizing::FIT });

    mid.child("pct")
        .is_a(w.lookup("ui::Line"))
        .is_a(w.lookup("Strong"))
        .set(Text { s: ScriptString::default() })
        .set(TextStyle { size: size_ctx_pct, line: line_ctx_pct, role: 0, bold: 1, ..TextStyle::default() });

    mid.child("label")
        .is_a(w.lookup("ui::LineMiddle"))
        .is_a(w.lookup("Muted"))
        .set(Text { s: ScriptString::default() })
        .set(TextStyle { size: size_caption, line: 14.0, role: 0, bold: 0, ..TextStyle::default() });
}

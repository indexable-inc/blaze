//! Inline component hover card prefabs (`hn::ChatPeek*`, `hn::Peek*`, ported from `scene/widgets/peek.flecs`).

use crate::look::Breath;
use harness_native_flecs::prelude::*;
use harness_native_ui_input_api::{Action, Cursor, Pointer, Pressable};
use harness_native_ui_layout_api::{Align, FixedSize, Flex, FlexAxis, Justify, Opens, Padding, Side, Size, SizeKind, Sizing};
use harness_native_ui_look_api::{Fill, HoverLook, PressLook, Shape, TextStyle};
use harness_native_ui_node_api::{Clip, Placed};
use harness_native_ui_spring_api::Spring;
use harness_native_ui_text_api::{Icon, Picture, Surface};

fn tok(w: WorldRef<'_>, name: &str) -> f32 {
    w.try_var::<f32>(name)
        .or_else(|| w.try_var::<f64>(name).map(|v| v as f32))
        .or_else(|| w.try_var::<i32>(name).map(|v| v as f32))
        .unwrap_or_else(|| panic!("missing numeric token {name}"))
}

fn hover_of(f: Fill, pad: f32, radius: f32) -> HoverLook {
    HoverLook { dark: f.dark, light: f.light, pad, radius }
}

fn press_of(f: Fill) -> PressLook {
    PressLook { dark: f.dark, light: f.light }
}

pub fn build(w: WorldRef<'_>) {
    let tone_clear = w.var::<Fill>("tone_clear");
    let tone_hover = w.var::<Fill>("tone_hover");
    let tone_press = w.var::<Fill>("tone_press");
    let tone_on_accent = w.var::<Fill>("tone_on_accent");
    let tone_ink = w.var::<Fill>("tone_ink");
    let tone_ink_faint = w.var::<Fill>("tone_ink_faint");
    let tone_gh_ci_failure = w.var::<Fill>("tone_gh_ci_failure");
    let tone_gh_ci_pending = w.var::<Fill>("tone_gh_ci_pending");

    let menu_gap = tok(w, "menu_gap");
    let inline_peek_gap = tok(w, "inline_peek_gap");
    let inline_peek_w = tok(w, "inline_peek_w");
    let inline_peek_pad = tok(w, "inline_peek_pad");
    let inline_peek_icon_radius = tok(w, "inline_peek_icon_radius");
    let inline_peek_icon_w = tok(w, "inline_peek_icon_w");
    let size_peek_meta = tok(w, "size_peek_meta");
    let line_peek_meta = tok(w, "line_peek_meta");
    let inline_peek_entry_gap = tok(w, "inline_peek_entry_gap");
    let inline_peek_entry_icon_w = tok(w, "inline_peek_entry_icon_w");
    let size_peek_body = tok(w, "size_peek_body");
    let line_peek_body = tok(w, "line_peek_body");
    let line_peek_entry = tok(w, "line_peek_entry");
    let size_peek_title = tok(w, "size_peek_title");
    let line_peek_title = tok(w, "line_peek_title");
    let inline_peek_badge_pad = tok(w, "inline_peek_badge_pad");
    let inline_peek_mark_w = tok(w, "inline_peek_mark_w");
    let inline_peek_check_radius = tok(w, "inline_peek_check_radius");
    let inline_peek_check_gap = tok(w, "inline_peek_check_gap");
    let inline_peek_check_h = tok(w, "inline_peek_check_h");
    let inline_peek_check_pad = tok(w, "inline_peek_check_pad");
    let breath_floor = tok(w, "breath_floor");
    let inline_peek_radius = tok(w, "inline_peek_radius");
    let inline_peek_image_h = tok(w, "inline_peek_image_h");
    let inline_peek_page_h = tok(w, "inline_peek_page_h");

    w.prefab("hn::ChatPeekAnchor")
        .is_a(w.lookup("ui::Node"))
        .add(Placed::id());

    w.prefab("hn::ChatPeek")
        .is_a(w.lookup("ui::Menu"))
        .set(Side { edge: Opens::Bottom, dx: 0.0, dy: menu_gap, align: Align::Start })
        .set(Flex { axis: FlexAxis::Column, gap: inline_peek_gap, align: Align::Stretch, justify: Justify::Start, wrap: false })
        .set(Size { w: Sizing::fixed(inline_peek_w), h: Sizing::FIT })
        .set(Padding { l: inline_peek_pad, r: inline_peek_pad, t: inline_peek_pad, b: inline_peek_pad });

    let site = w
        .prefab("hn::PeekSite")
        .is_a(w.lookup("ui::Row"))
        .set(Flex { axis: FlexAxis::Row, gap: inline_peek_gap, align: Align::Center, justify: Justify::Start, wrap: false })
        .set(Size { w: Sizing::GROW, h: Sizing::FIT });
    site.child("icon")
        .is_a(w.lookup("ui::Node"))
        .set(Picture { handle: ScriptString::default() })
        .add(Clip::id())
        .set(Shape { radius: inline_peek_icon_radius, n: 4.0, border: 0.0, feather: 0.0 })
        .set(Size { w: Sizing::fixed(inline_peek_icon_w), h: Sizing::fixed(inline_peek_icon_w) });
    site.child("name")
        .is_a(w.lookup("ui::Line"))
        .is_a(w.lookup("Muted"))
        .set(TextStyle { size: size_peek_meta, line: line_peek_meta, role: 0, bold: 0, ..TextStyle::default() });

    let site_glyph = w
        .prefab("hn::PeekSiteGlyph")
        .is_a(w.lookup("ui::Row"))
        .set(Flex { axis: FlexAxis::Row, gap: inline_peek_gap, align: Align::Center, justify: Justify::Start, wrap: false })
        .set(Size { w: Sizing::GROW, h: Sizing::FIT });
    site_glyph
        .child("icon")
        .is_a(w.lookup("ui::Symbol"))
        .set(Size { w: Sizing::fixed(inline_peek_icon_w), h: Sizing::fixed(inline_peek_icon_w) });
    site_glyph
        .child("name")
        .is_a(w.lookup("ui::Line"))
        .is_a(w.lookup("Muted"))
        .set(TextStyle { size: size_peek_meta, line: line_peek_meta, role: 0, bold: 0, ..TextStyle::default() });

    let site_art = w
        .prefab("hn::PeekSiteArt")
        .is_a(w.lookup("ui::Row"))
        .set(Flex { axis: FlexAxis::Row, gap: inline_peek_gap, align: Align::Center, justify: Justify::Start, wrap: false })
        .set(Size { w: Sizing::GROW, h: Sizing::FIT });
    site_art
        .child("icon")
        .is_a(w.lookup("ui::Art"))
        .set(Size { w: Sizing::fixed(inline_peek_icon_w), h: Sizing::fixed(inline_peek_icon_w) });
    site_art
        .child("name")
        .is_a(w.lookup("ui::LineMiddle"))
        .is_a(w.lookup("Muted"))
        .set(TextStyle { size: size_peek_meta, line: line_peek_meta, role: 0, bold: 0, ..TextStyle::default() });

    w.prefab("hn::PeekList")
        .is_a(w.lookup("ui::Column"))
        .set(Flex { axis: FlexAxis::Column, gap: inline_peek_entry_gap, align: Align::Stretch, justify: Justify::Start, wrap: false })
        .set(Size { w: Sizing::GROW, h: Sizing::FIT });

    let entry = w
        .prefab("hn::PeekEntry")
        .is_a(w.lookup("ui::Row"))
        .set(Flex { axis: FlexAxis::Row, gap: inline_peek_gap, align: Align::Center, justify: Justify::Start, wrap: false })
        .set(Size { w: Sizing::GROW, h: Sizing::FIT });
    entry
        .child("icon")
        .is_a(w.lookup("ui::Art"))
        .set(Size { w: Sizing::fixed(inline_peek_entry_icon_w), h: Sizing::fixed(inline_peek_entry_icon_w) });
    entry
        .child("name")
        .is_a(w.lookup("ui::Lead"))
        .is_a(w.lookup("Ink"))
        .set(TextStyle { size: size_peek_body, line: line_peek_entry, role: 0, bold: 0, ..TextStyle::default() });

    w.prefab("hn::PeekTitle")
        .is_a(w.lookup("ui::Words"))
        .is_a(w.lookup("Strong"))
        .set(Size { w: Sizing::GROW, h: Sizing::FIT })
        .set(TextStyle { size: size_peek_title, line: line_peek_title, role: 0, bold: 1, ..TextStyle::default() });

    let state = w
        .prefab("hn::PeekState")
        .is_a(w.lookup("ui::Column"))
        .set(Cursor { shape: Pointer::Arrow })
        .set(Flex { axis: FlexAxis::Column, gap: 0.0, align: Align::Stretch, justify: Justify::Start, wrap: false })
        .set(Size { w: Sizing::GROW, h: Sizing::FIT });

    let top = state
        .child("top")
        .is_a(w.lookup("ui::Row"))
        .set(Flex { axis: FlexAxis::Row, gap: inline_peek_gap, align: Align::Center, justify: Justify::Start, wrap: false })
        .set(Size { w: Sizing::GROW, h: Sizing::FIT });

    let badge = top
        .child("badge")
        .is_a(w.lookup("ui::Row"))
        .set(Shape { radius: 100.0, n: 4.0, border: 0.0, feather: 0.0 })
        .set(Flex { axis: FlexAxis::Row, gap: 0.0, align: Align::Center, justify: Justify::Start, wrap: false })
        .set(Size { w: Sizing::FIT, h: Sizing::FIT })
        .set(Padding { l: inline_peek_badge_pad, r: inline_peek_badge_pad, t: 1.0, b: 1.0 });
    badge
        .child("label")
        .is_a(w.lookup("ui::Line"))
        .set(tone_on_accent)
        .set(TextStyle { size: size_peek_meta, line: line_peek_meta, role: 0, bold: 1, ..TextStyle::default() });

    top.child("mark")
        .is_a(w.lookup("ui::Symbol"))
        .set(Size { w: Sizing::fixed(inline_peek_mark_w), h: Sizing::fixed(inline_peek_mark_w) });
    top.child("checks")
        .is_a(w.lookup("ui::Lead"))
        .is_a(w.lookup("Muted"))
        .set(TextStyle { size: size_peek_meta, line: line_peek_meta, role: 0, bold: 0, ..TextStyle::default() });

    state
        .child("list")
        .is_a(w.lookup("ui::Column"))
        .set(Flex { axis: FlexAxis::Column, gap: 0.0, align: Align::Stretch, justify: Justify::Start, wrap: false })
        .set(Size { w: Sizing::GROW, h: Sizing::FIT });

    let check = w
        .prefab("hn::PeekCheck")
        .is_a(w.lookup("ui::Row"))
        .add(Pressable::id())
        .set(Action { name: ScriptString::default() })
        .set(Cursor { shape: Pointer::Arrow })
        .set(tone_clear)
        .set(Shape { radius: inline_peek_check_radius, n: 4.0, border: 0.0, feather: 0.0 })
        .set(hover_of(tone_hover, 0.0, -1.0))
        .set(press_of(tone_press))
        .set(Flex { axis: FlexAxis::Row, gap: inline_peek_check_gap, align: Align::Center, justify: Justify::Start, wrap: false })
        .set(Size { w: Sizing::GROW, h: Sizing::fixed(inline_peek_check_h) })
        .set(Padding { l: inline_peek_check_pad, r: inline_peek_check_pad, t: 0.0, b: 0.0 });
    check
        .child("mark")
        .is_a(w.lookup("ui::Symbol"))
        .set(Size { w: Sizing::fixed(inline_peek_mark_w), h: Sizing::fixed(inline_peek_mark_w) });
    check
        .child("name")
        .is_a(w.lookup("ui::Line"))
        .is_a(w.lookup("Ink"))
        .set(TextStyle { size: size_peek_meta, line: line_peek_meta, role: 0, bold: 0, ..TextStyle::default() });
    check
        .child("step")
        .is_a(w.lookup("ui::Lead"))
        .is_a(w.lookup("Muted"))
        .set(TextStyle { size: size_peek_meta, line: line_peek_meta, role: 0, bold: 0, ..TextStyle::default() });
    check.child("gap").is_a(w.lookup("ui::Spacer")).set(Size {
        w: Sizing { kind: SizeKind::Grow, value: 1.0, min: inline_peek_check_gap, max: 0.0 },
        h: Sizing::fixed(1.0),
    });
    check
        .child("time")
        .is_a(w.lookup("ui::Line"))
        .is_a(w.lookup("Muted"))
        .set(FixedSize { h: true, v: false })
        .set(TextStyle { size: size_peek_meta, line: line_peek_meta, role: 10, bold: 0, ..TextStyle::default() });

    let check_failed = w.prefab("hn::PeekCheckFailed").is_a(check);
    check_failed
        .child("name")
        .is_a(w.lookup("ui::Line"))
        .set(tone_gh_ci_failure)
        .set(TextStyle { size: size_peek_meta, line: line_peek_meta, role: 0, bold: 0, weight: 560, ..TextStyle::default() });
    check_failed
        .child("mark")
        .is_a(w.lookup("ui::Symbol"))
        .set(Icon { glyph: ScriptString::from("\u{F467}") })
        .set(tone_gh_ci_failure);

    let check_running = w.prefab("hn::PeekCheckRunning").is_a(check);
    check_running
        .child("mark")
        .is_a(w.lookup("ui::Symbol"))
        .set(Icon { glyph: ScriptString::from("\u{EB8A}") })
        .set(tone_gh_ci_pending)
        .set(Breath { spring: Spring { x: 1.0, v: 0.0 }, up: false, low: breath_floor });

    let check_queued = w.prefab("hn::PeekCheckQueued").is_a(check);
    check_queued
        .child("mark")
        .is_a(w.lookup("ui::Symbol"))
        .set(Icon { glyph: ScriptString::from("\u{EC07}") })
        .set(tone_ink_faint);

    let checks_folded = w
        .prefab("hn::PeekChecksFolded")
        .is_a(w.lookup("ui::Row"))
        .set(Flex { axis: FlexAxis::Row, gap: inline_peek_check_gap, align: Align::Center, justify: Justify::Start, wrap: false })
        .set(Size { w: Sizing::GROW, h: Sizing::fixed(inline_peek_check_h) })
        .set(Padding { l: inline_peek_check_pad, r: inline_peek_check_pad, t: 0.0, b: 0.0 });
    checks_folded
        .child("mark")
        .is_a(w.lookup("ui::Symbol"))
        .set(Icon { glyph: ScriptString::from("\u{F42E}") })
        .set(tone_ink_faint)
        .set(Size { w: Sizing::fixed(inline_peek_mark_w), h: Sizing::fixed(inline_peek_mark_w) });
    checks_folded
        .child("label")
        .is_a(w.lookup("ui::Lead"))
        .is_a(w.lookup("Muted"))
        .set(TextStyle { size: size_peek_meta, line: line_peek_meta, role: 0, bold: 0, ..TextStyle::default() });

    w.prefab("hn::PeekMeta")
        .is_a(w.lookup("ui::Words"))
        .is_a(w.lookup("Muted"))
        .set(Size { w: Sizing::GROW, h: Sizing::FIT })
        .set(TextStyle { size: size_peek_meta, line: line_peek_meta, role: 0, bold: 0, ..TextStyle::default() });

    w.prefab("hn::PeekMarkdown")
        .is_a(w.lookup("ui::Column"))
        .set(Flex { axis: FlexAxis::Column, gap: 0.0, align: Align::Stretch, justify: Justify::Start, wrap: false })
        .set(Size { w: Sizing::GROW, h: Sizing::FIT });

    w.prefab("hn::PeekBody")
        .is_a(w.lookup("ui::Words"))
        .is_a(w.lookup("Ink"))
        .set(Size { w: Sizing::GROW, h: Sizing::FIT })
        .set(TextStyle { size: size_peek_body, line: line_peek_body, role: 0, bold: 0, ..TextStyle::default() });

    let code = w
        .prefab("hn::PeekCode")
        .is_a(w.lookup("ui::Column"))
        .add(Clip::id())
        .set(Flex { axis: FlexAxis::Column, gap: 0.0, align: Align::Start, justify: Justify::Start, wrap: false })
        .set(Size { w: Sizing::GROW, h: Sizing::FIT });
    code.child("text")
        .is_a(w.lookup("ui::Words"))
        .set(tone_ink)
        .set(FixedSize { h: true, v: false })
        .set(Size { w: Sizing::FIT, h: Sizing::FIT })
        .set(TextStyle { size: size_peek_meta, line: line_peek_meta, role: 9, bold: 0, ..TextStyle::default() });

    w.prefab("hn::PeekImage")
        .is_a(w.lookup("ui::Node"))
        .set(Picture { handle: ScriptString::default() })
        .add(Clip::id())
        .set(Shape { radius: inline_peek_radius, n: 4.0, border: 0.0, feather: 0.0 })
        .set(Size { w: Sizing::GROW, h: Sizing::fixed(inline_peek_image_h) });

    w.prefab("hn::PeekPage")
        .is_a(w.lookup("ui::Node"))
        .set(Surface { key: 0, cover: 1 })
        .add(Clip::id())
        .set(Shape { radius: inline_peek_radius, n: 4.0, border: 0.0, feather: 0.0 })
        .set(Size { w: Sizing::GROW, h: Sizing::fixed(inline_peek_page_h) });
}

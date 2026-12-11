//! Command palette, chat library, and new-object picker prefabs (ported from `scene/widgets/palette.flecs`).

use harness_native_flecs::prelude::*;
use harness_native_ui_input_api::{Action, Hoverable, Pressable};
use harness_native_ui_layout_api::{
    Align, Background, CaretScroll, FixedSize, Flex, FlexAxis, Justify, NoScroller, Padding, Size, SizeKind, Sizing,
};
use harness_native_ui_look_api::{Fill, HoverLook, PressLook, Shape, TextStyle};
use harness_native_ui_node_api::{Layer, Level};
use harness_native_ui_text_api::{Icon, Text, Truncate, TruncateMode};

fn tok(w: WorldRef<'_>, name: &str) -> f32 {
    w.try_var::<f32>(name)
        .or_else(|| w.try_var::<f64>(name).map(|v| v as f32))
        .or_else(|| w.try_var::<i32>(name).map(|v| v as f32))
        .unwrap_or_else(|| panic!("missing numeric token {name}"))
}

fn tok_i32(w: WorldRef<'_>, name: &str) -> i32 {
    w.try_var::<i32>(name)
        .or_else(|| w.try_var::<f32>(name).map(|v| v as i32))
        .or_else(|| w.try_var::<f64>(name).map(|v| v as i32))
        .unwrap_or_else(|| panic!("missing integer token {name}"))
}

fn hover_of(f: Fill, pad: f32, radius: f32) -> HoverLook {
    HoverLook { dark: f.dark, light: f.light, pad, radius }
}

fn press_of(f: Fill) -> PressLook {
    PressLook { dark: f.dark, light: f.light }
}

pub fn build(w: WorldRef<'_>) {
    let tone_scrim = w.var::<Fill>("tone_scrim");
    let tone_card = w.var::<Fill>("tone_card");
    let tone_clear = w.var::<Fill>("tone_clear");
    let tone_hover = w.var::<Fill>("tone_hover");
    let tone_press = w.var::<Fill>("tone_press");
    let tone_selection = w.var::<Fill>("tone_selection");
    let tone_wash = w.var::<Fill>("tone_wash");

    let overlay_radius = tok(w, "overlay_radius");
    let overlay_pad = tok(w, "overlay_pad");
    let line_row = tok(w, "line_row");
    let size_body = tok(w, "size_body");
    let size_caption = tok(w, "size_caption");
    let size_label = tok(w, "size_label");
    let line_chrome = tok(w, "line_chrome");
    let palette_top = tok(w, "palette_top");
    let palette_w = tok(w, "palette_w");
    let palette_query_h = tok(w, "palette_query_h");
    let palette_row_h = tok(w, "palette_row_h");
    let radius_control = tok(w, "radius_control");
    let icon_box = tok(w, "icon_box");

    let library_pad = tok(w, "library_pad");
    let library_w = tok(w, "library_w");
    let library_query_h = tok(w, "library_query_h");
    let library_body_h = tok(w, "library_body_h");
    let library_footer_h = tok(w, "library_footer_h");
    let library_row_pad = tok(w, "library_row_pad");
    let library_row_h = tok(w, "library_row_h");
    let library_row_gap = tok(w, "library_row_gap");
    let library_preview_pad = tok(w, "library_preview_pad");
    let library_preview_gap = tok(w, "library_preview_gap");
    let library_list_w = tok(w, "library_list_w");
    let textarea_glide_omega = tok(w, "textarea_glide_omega");
    let textarea_glide_zeta = tok(w, "textarea_glide_zeta");

    let picker_rise = tok(w, "picker_rise");
    let picker_w = tok(w, "picker_w");
    let picker_head_h = tok(w, "picker_head_h");
    let picker_row_h = tok(w, "picker_row_h");
    let keycap_radius = tok(w, "keycap_radius");
    let keycap_min = tok(w, "keycap_min");
    let keycap_h = tok(w, "keycap_h");
    let keycap_pad = tok(w, "keycap_pad");
    let size_keycap = tok(w, "size_keycap");
    let line_keycap = tok(w, "line_keycap");

    let weight_label = tok_i32(w, "weight_label");
    let weight_row = tok_i32(w, "weight_row");

    let scrim = w
        .prefab("hn::Scrim")
        .is_a(w.lookup("ui::Column"))
        .set(Layer { level: Level::Overlay })
        .add(Pressable::id())
        .set(Action { name: ScriptString::from("pal:close") })
        .set(tone_scrim)
        .set(Size { w: Sizing::GROW, h: Sizing::GROW })
        .set(Flex { axis: FlexAxis::Column, gap: 0.0, align: Align::Center, justify: Justify::Start, wrap: false });

    let overlay_card = w
        .prefab("hn::OverlayCard")
        .is_a(w.lookup("ui::Column"))
        .is_a(w.lookup("Plate"))
        .add(Hoverable::id())
        .set(Shape { radius: overlay_radius, n: 4.0, border: 1.0, feather: 0.0 })
        .set(Flex { axis: FlexAxis::Column, gap: 2.0, align: Align::Stretch, justify: Justify::Start, wrap: false })
        .set(Padding { l: overlay_pad, r: overlay_pad, t: overlay_pad, b: overlay_pad });

    let palette_field = w
        .prefab("hn::PaletteField")
        .is_a(w.lookup("ui::TextArea"))
        .add(Pressable::id())
        .set(Action { name: ScriptString::from("pal:focus") })
        .add(NoScroller::id())
        .set(Size { w: Sizing::GROW, h: Sizing::fixed(line_row) });
    palette_field
        .child("text")
        .set(FixedSize { h: true, v: false })
        .set(TextStyle { size: size_body, line: line_row, role: 0, bold: 0, ..TextStyle::default() });
    palette_field
        .child("hint_at")
        .child("hint")
        .set(TextStyle { size: size_body, line: line_row, role: 0, bold: 0, ..TextStyle::default() });

    let palette = w
        .prefab("hn::Palette")
        .is_a(scrim)
        .set(Padding { l: 0.0, r: 0.0, t: palette_top, b: 0.0 });
    let pal_card = palette
        .child("card")
        .is_a(overlay_card)
        .set(tone_card)
        .set(Size { w: Sizing::fixed(palette_w), h: Sizing::FIT });
    let pal_query = pal_card
        .child("query")
        .is_a(w.lookup("ui::Row"))
        .set(Flex { axis: FlexAxis::Row, gap: 8.0, align: Align::Center, justify: Justify::Start, wrap: false })
        .set(Size { w: Sizing::GROW, h: Sizing::fixed(palette_query_h) })
        .set(Padding { l: 10.0, r: 10.0, t: 0.0, b: 0.0 });
    pal_query.child("field").is_a(palette_field);
    pal_card.child("rule").is_a(w.lookup("ui::Divider"));
    pal_card
        .child("items")
        .is_a(w.lookup("ui::Column"))
        .set(Flex { axis: FlexAxis::Column, gap: 0.0, align: Align::Stretch, justify: Justify::Start, wrap: false })
        .set(Size { w: Sizing::GROW, h: Sizing::FIT })
        .set(Padding { l: 0.0, r: 0.0, t: 4.0, b: 0.0 });

    let pal_row = w
        .prefab("hn::PalRow")
        .is_a(w.lookup("ui::Row"))
        .add(Pressable::id())
        .set(Action { name: ScriptString::default() })
        .set(tone_clear)
        .set(Shape { radius: radius_control, n: 4.0, border: 0.0, feather: 0.0 })
        .set(hover_of(tone_hover, 0.0, -1.0))
        .set(Flex { axis: FlexAxis::Row, gap: 10.0, align: Align::Center, justify: Justify::Start, wrap: false })
        .set(Size { w: Sizing::GROW, h: Sizing::fixed(palette_row_h) })
        .set(Padding { l: 10.0, r: 10.0, t: 0.0, b: 0.0 });
    pal_row
        .child("glyph")
        .is_a(w.lookup("ui::Symbol"))
        .set(Size { w: Sizing::fixed(icon_box), h: Sizing::fixed(icon_box) });
    pal_row
        .child("name")
        .is_a(w.lookup("ui::Words"))
        .is_a(w.lookup("Ink"))
        .set(TextStyle { size: size_body, line: 16.0, role: 0, bold: 0, ..TextStyle::default() });
    pal_row.child("spacer").is_a(w.lookup("ui::Spacer"));
    pal_row
        .child("hint")
        .is_a(w.lookup("ui::Words"))
        .is_a(w.lookup("Faint"))
        .set(TextStyle { size: size_caption, line: 14.0, role: 0, bold: 0, ..TextStyle::default() });

    let chat_library = w
        .prefab("hn::ChatLibrary")
        .is_a(scrim)
        .set(Padding { l: library_pad, r: library_pad, t: palette_top, b: library_pad });
    let lib_card = chat_library
        .child("card")
        .is_a(overlay_card)
        .set(tone_card)
        .set(Padding { l: 0.0, r: 0.0, t: 0.0, b: 0.0 })
        .set(Flex { axis: FlexAxis::Column, gap: 0.0, align: Align::Stretch, justify: Justify::Start, wrap: false })
        .set(Size {
            w: Sizing { kind: SizeKind::Grow, value: 1.0, min: 0.0, max: library_w },
            h: Sizing {
                kind: SizeKind::Grow,
                value: 1.0,
                min: 0.0,
                max: library_query_h + library_body_h + library_footer_h + 2.0,
            },
        });
    let lib_query = lib_card
        .child("query")
        .is_a(w.lookup("ui::Row"))
        .set(Flex { axis: FlexAxis::Row, gap: library_row_pad, align: Align::Center, justify: Justify::Start, wrap: false })
        .set(Size { w: Sizing::GROW, h: Sizing::fixed(library_query_h) })
        .set(Padding { l: library_preview_pad, r: library_preview_pad, t: 0.0, b: 0.0 });
    lib_query
        .child("icon")
        .is_a(w.lookup("ui::Symbol"))
        .is_a(w.lookup("Faint"))
        .set(Icon { glyph: ScriptString::from("\u{EA6D}") })
        .set(Size { w: Sizing::fixed(icon_box), h: Sizing::fixed(icon_box) });
    lib_query.child("field").is_a(palette_field);
    lib_query
        .child("escape")
        .is_a(w.lookup("ui::Line"))
        .is_a(w.lookup("Faint"))
        .set(Text { s: ScriptString::from("esc") })
        .set(TextStyle { size: size_caption, line: line_chrome, role: 0, bold: 0, ..TextStyle::default() });
    lib_card.child("rule").is_a(w.lookup("ui::Divider"));

    let lib_body = lib_card
        .child("body")
        .is_a(w.lookup("ui::Row"))
        .set(Flex { axis: FlexAxis::Row, gap: 0.0, align: Align::Stretch, justify: Justify::Start, wrap: false })
        .set(Size {
            w: Sizing::GROW,
            h: Sizing { kind: SizeKind::Grow, value: 1.0, min: 0.0, max: library_body_h },
        });
    let lib_results = lib_body
        .child("results")
        .is_a(w.lookup("ui::Scroll"))
        .set(CaretScroll { margin: library_pad, omega: textarea_glide_omega, zeta: textarea_glide_zeta })
        .set(Size {
            w: Sizing { kind: SizeKind::Percent, value: library_list_w / library_w, min: 0.0, max: 0.0 },
            h: Sizing::GROW,
        })
        .set(Padding { l: library_pad, r: library_pad, t: library_pad, b: library_pad });
    lib_results
        .child("items")
        .is_a(w.lookup("ui::Column"))
        .set(Flex { axis: FlexAxis::Column, gap: 0.0, align: Align::Stretch, justify: Justify::Start, wrap: false });
    lib_results
        .child("empty")
        .is_a(w.lookup("ui::Words"))
        .is_a(w.lookup("Muted"))
        .set(Padding { l: library_row_pad, r: library_row_pad, t: library_preview_pad, b: 0.0 })
        .set(TextStyle { size: size_body, line: line_row, role: 0, bold: 0, ..TextStyle::default() });
    lib_body.child("seam").is_a(w.lookup("hn::Seam"));

    let lib_preview = lib_body
        .child("preview")
        .is_a(w.lookup("ui::Scroll"))
        .set(CaretScroll { margin: library_pad, omega: textarea_glide_omega, zeta: textarea_glide_zeta })
        .set(Size { w: Sizing::GROW, h: Sizing::GROW });
    let lib_content = lib_preview
        .child("content")
        .is_a(w.lookup("ui::Column"))
        .set(Padding { l: library_preview_pad, r: library_preview_pad, t: library_preview_pad, b: library_preview_pad })
        .set(Flex { axis: FlexAxis::Column, gap: library_preview_gap, align: Align::Stretch, justify: Justify::Start, wrap: false });
    lib_content
        .child("source")
        .is_a(w.lookup("ui::Line"))
        .is_a(w.lookup("Faint"))
        .set(TextStyle { size: size_caption, line: line_chrome, role: 0, bold: 0, ..TextStyle::default() });
    lib_content
        .child("title")
        .is_a(w.lookup("ui::Words"))
        .is_a(w.lookup("Strong"))
        .set(TextStyle { size: size_body, line: line_row, role: 0, bold: 1, weight: weight_label, ..TextStyle::default() });
    lib_content
        .child("identity")
        .is_a(w.lookup("ui::Line"))
        .is_a(w.lookup("Faint"))
        .set(Truncate { mode: TruncateMode::Middle })
        .set(TextStyle { size: size_caption, line: line_chrome, role: 1, bold: 0, ..TextStyle::default() });
    lib_content.child("rule").is_a(w.lookup("ui::Divider"));
    lib_content.child("excerpt").is_a(w.lookup("ui::Column"));

    lib_card.child("foot_rule").is_a(w.lookup("ui::Divider"));
    let lib_footer = lib_card
        .child("footer")
        .is_a(w.lookup("ui::Row"))
        .set(Flex { axis: FlexAxis::Row, gap: library_row_pad, align: Align::Center, justify: Justify::Start, wrap: false })
        .set(Padding { l: library_preview_pad, r: library_preview_pad, t: 0.0, b: 0.0 })
        .set(Size { w: Sizing::GROW, h: Sizing::fixed(library_footer_h) });
    lib_footer
        .child("status")
        .is_a(w.lookup("ui::Lead"))
        .is_a(w.lookup("Faint"))
        .set(TextStyle { size: size_caption, line: line_chrome, role: 0, bold: 0, ..TextStyle::default() });
    lib_footer.child("spacer").is_a(w.lookup("ui::Spacer"));
    lib_footer
        .child("keys")
        .is_a(w.lookup("ui::Line"))
        .is_a(w.lookup("Faint"))
        .set(Text { s: ScriptString::from("\u{2191}\u{2193} select    \u{21B5} open") })
        .set(TextStyle { size: size_caption, line: line_chrome, role: 0, bold: 0, ..TextStyle::default() });

    let lib_row = w
        .prefab("hn::ChatLibraryRow")
        .is_a(w.lookup("ui::Row"))
        .add(Pressable::id())
        .set(Action { name: ScriptString::default() })
        .set(tone_clear)
        .set(Shape { radius: radius_control, n: 4.0, border: 0.0, feather: 0.0 })
        .set(hover_of(tone_hover, 0.0, -1.0))
        .set(Flex { axis: FlexAxis::Row, gap: library_row_pad, align: Align::Center, justify: Justify::Start, wrap: false })
        .set(Size { w: Sizing::GROW, h: Sizing::fixed(library_row_h) })
        .set(Padding { l: library_row_pad, r: library_row_pad, t: 0.0, b: 0.0 });
    lib_row
        .child("glyph")
        .is_a(w.lookup("ui::Icon"))
        .is_a(w.lookup("Faint"))
        .set(Size { w: Sizing::fixed(icon_box), h: Sizing::fixed(icon_box) });
    let lib_words = lib_row
        .child("words")
        .is_a(w.lookup("ui::Column"))
        .set(Flex { axis: FlexAxis::Column, gap: library_row_gap, align: Align::Stretch, justify: Justify::Center, wrap: false })
        .set(Size { w: Sizing::GROW, h: Sizing::FIT });
    lib_words
        .child("name")
        .is_a(w.lookup("ui::Line"))
        .is_a(w.lookup("Ink"))
        .set(Truncate { mode: TruncateMode::Tail })
        .set(TextStyle { size: size_body, line: line_row, role: 0, bold: 0, ..TextStyle::default() });
    lib_words
        .child("meta")
        .is_a(w.lookup("ui::Line"))
        .is_a(w.lookup("Faint"))
        .set(Truncate { mode: TruncateMode::Middle })
        .set(TextStyle { size: size_caption, line: line_chrome, role: 0, bold: 0, ..TextStyle::default() });

    let picker = w
        .prefab("hn::Picker")
        .is_a(scrim)
        .set(Flex { axis: FlexAxis::Column, gap: 0.0, align: Align::Center, justify: Justify::Center, wrap: false })
        .set(Padding { l: 0.0, r: 0.0, t: 0.0, b: picker_rise });
    let pick_card = picker
        .child("card")
        .is_a(overlay_card)
        .set(tone_card)
        .set(Size { w: Sizing::fixed(picker_w), h: Sizing::FIT });
    let pick_head = pick_card
        .child("head")
        .is_a(w.lookup("ui::Row"))
        .set(Flex { axis: FlexAxis::Row, gap: 0.0, align: Align::Center, justify: Justify::Start, wrap: false })
        .set(Size { w: Sizing::GROW, h: Sizing::fixed(picker_head_h) })
        .set(Padding { l: 10.0, r: 10.0, t: 0.0, b: 0.0 });
    pick_head
        .child("title")
        .is_a(w.lookup("ui::Line"))
        .is_a(w.lookup("Faint"))
        .set(TextStyle { size: size_label, line: 14.0, role: 0, bold: 1, weight: weight_label, ..TextStyle::default() })
        .set(Text { s: ScriptString::from("New") });
    pick_card
        .child("items")
        .is_a(w.lookup("ui::Column"))
        .set(Flex { axis: FlexAxis::Column, gap: 0.0, align: Align::Stretch, justify: Justify::Start, wrap: false })
        .set(Size { w: Sizing::GROW, h: Sizing::FIT });

    w.prefab("hn::PickRowLook")
        .is_a(w.lookup("ui::Row"))
        .add(Pressable::id())
        .set(tone_clear)
        .set(Shape { radius: radius_control, n: 4.0, border: 0.0, feather: 0.0 })
        .set(hover_of(tone_hover, 0.0, -1.0))
        .set(press_of(tone_press))
        .set(Flex { axis: FlexAxis::Row, gap: 10.0, align: Align::Center, justify: Justify::Start, wrap: false })
        .set(Size { w: Sizing::GROW, h: Sizing::fixed(picker_row_h) })
        .set(Padding { l: 10.0, r: 8.0, t: 0.0, b: 0.0 });

    w.prefab("hn::PickPill")
        .is_a(w.lookup("ui::Node"))
        .add(Background::id())
        .set(tone_selection)
        .set(Shape { radius: radius_control, n: 4.0, border: 0.0, feather: 0.0 });

    let keycap = w
        .prefab("hn::Keycap")
        .is_a(w.lookup("ui::Row"))
        .set(tone_wash)
        .set(Shape { radius: keycap_radius, n: 4.0, border: 0.0, feather: 0.0 })
        .set(Flex { axis: FlexAxis::Row, gap: 0.0, align: Align::Center, justify: Justify::Center, wrap: false })
        .set(Size {
            w: Sizing { kind: SizeKind::Fit, value: 0.0, min: keycap_min, max: 0.0 },
            h: Sizing::fixed(keycap_h),
        })
        .set(Padding { l: keycap_pad, r: keycap_pad, t: 0.0, b: 0.0 });
    keycap
        .child("label")
        .is_a(w.lookup("ui::Line"))
        .is_a(w.lookup("Muted"))
        .set(TextStyle { size: size_keycap, line: line_keycap, role: 0, bold: 0, weight: weight_row, ..TextStyle::default() });
}

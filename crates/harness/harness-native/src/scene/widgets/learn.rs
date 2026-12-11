//! Learn home and course path prefabs (`hn::Learn*`, `hn::SideNew`, `hn::SideCourse*`, ported from `scene/widgets/learn.flecs`).

use crate::look::HoverShow;
use harness_native_flecs::prelude::*;
use harness_native_ui_input_api::{Action, Cursor, Pointer, Pressable, Tooltip};
use harness_native_ui_layout_api::{
    Align, AlignSelf, CaretScroll, FixedSize, Flex, FlexAxis, Justify, Padding, Size, SizeKind, Sizing,
};
use harness_native_ui_look_api::{Edge, Fill, HoverLook, PressLook, Shape, Stroke, TextStyle};
use harness_native_ui_node_api::ClipFade;
use harness_native_ui_text_api::{Icon, Text, TextEdit, Vector};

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

fn edge_of(f: Fill) -> Edge {
    Edge { dark: f.dark, light: f.light }
}

fn stroke_of(f: Fill) -> Stroke {
    Stroke { dark: f.dark, light: f.light }
}

fn hover_of(f: Fill, pad: f32, radius: f32) -> HoverLook {
    HoverLook { dark: f.dark, light: f.light, pad, radius }
}

fn press_of(f: Fill) -> PressLook {
    PressLook { dark: f.dark, light: f.light }
}

pub fn build(w: WorldRef<'_>) {
    let tone_ground = w.var::<Fill>("tone_ground");
    let tone_card = w.var::<Fill>("tone_card");
    let tone_well = w.var::<Fill>("tone_well");
    let tone_wash = w.var::<Fill>("tone_wash");
    let tone_clear = w.var::<Fill>("tone_clear");
    let tone_hover = w.var::<Fill>("tone_hover");
    let tone_press = w.var::<Fill>("tone_press");
    let tone_selection = w.var::<Fill>("tone_selection");
    let tone_selection_focus = w.var::<Fill>("tone_selection_focus");
    let tone_line = w.var::<Fill>("tone_line");
    let tone_line_strong = w.var::<Fill>("tone_line_strong");
    let tone_ink = w.var::<Fill>("tone_ink");
    let tone_ink_strong = w.var::<Fill>("tone_ink_strong");
    let tone_ink_muted = w.var::<Fill>("tone_ink_muted");
    let tone_ink_faint = w.var::<Fill>("tone_ink_faint");
    let tone_code_ink = w.var::<Fill>("tone_code_ink");
    let tone_error = w.var::<Fill>("tone_error");
    let tone_error_wash = w.var::<Fill>("tone_error_wash");
    let tone_success = w.var::<Fill>("tone_success");
    let tone_success_wash = w.var::<Fill>("tone_success_wash");

    let size_learn_display = tok(w, "size_learn_display");
    let line_learn_display = tok(w, "line_learn_display");
    let size_learn_title = tok(w, "size_learn_title");
    let line_learn_title = tok(w, "line_learn_title");
    let size_learn = tok(w, "size_learn");
    let line_learn = tok(w, "line_learn");
    let size_learn_small = tok(w, "size_learn_small");
    let line_learn_small = tok(w, "line_learn_small");
    let size_label = tok(w, "size_label");
    let size_caption = tok(w, "size_caption");
    let size_body = tok(w, "size_body");
    let size_chat = tok(w, "size_chat");
    let line_chat = tok(w, "line_chat");
    let size_chat_h2 = tok(w, "size_chat_h2");
    let line_chat_h2 = tok(w, "line_chat_h2");
    let size_chat_h3 = tok(w, "size_chat_h3");
    let size_row = tok(w, "size_row");
    let line_row = tok(w, "line_row");

    let learn_section = tok(w, "learn_section");
    let learn_gap = tok(w, "learn_gap");
    let learn_top = tok(w, "learn_top");
    let learn_button_h = tok(w, "learn_button_h");
    let learn_button_pad = tok(w, "learn_button_pad");
    let learn_meter_h = tok(w, "learn_meter_h");
    let learn_radius = tok(w, "learn_radius");
    let learn_field_h = tok(w, "learn_field_h");
    let learn_code_pad = tok(w, "learn_code_pad");
    let learn_course_pad = tok(w, "learn_course_pad");
    let learn_option_h = tok(w, "learn_option_h");
    let learn_option_pad = tok(w, "learn_option_pad");
    let learn_disc = tok(w, "learn_disc");
    let learn_head_h = tok(w, "learn_head_h");
    let learn_bar_h = tok(w, "learn_bar_h");
    let learn_bar_radius = tok(w, "learn_bar_radius");
    let learn_key = tok(w, "learn_key");
    let learn_lesson_h = tok(w, "learn_lesson_h");

    let radius_card = tok(w, "radius_card");
    let radius_row = tok(w, "radius_row");
    let tree_icon = tok(w, "tree_icon");
    let tree_row_h = tok(w, "tree_row_h");
    let tree_pad_r = tok(w, "tree_pad_r");
    let tree_kind = tok(w, "tree_kind");
    let side_inset = tok(w, "side_inset");
    let label_inset = tok(w, "label_inset");
    let library_pad = tok(w, "library_pad");
    let textarea_glide_omega = tok(w, "textarea_glide_omega");
    let textarea_glide_zeta = tok(w, "textarea_glide_zeta");
    let chat_fade_len = tok(w, "chat_fade_len");

    let weight_learn_display = tok_i32(w, "weight_learn_display");
    let weight_label = tok_i32(w, "weight_label");
    let weight_row = tok_i32(w, "weight_row");
    let weight_tree = tok_i32(w, "weight_tree");

    let learn_pane = w
        .prefab("hn::LearnPane")
        .is_a(w.lookup("hn::Pane"))
        .set(tone_ground)
        .set(Flex { axis: FlexAxis::Column, gap: 0.0, align: Align::Stretch, justify: Justify::Start, wrap: false });
    learn_pane
        .child("page")
        .is_a(w.lookup("ui::List"))
        .set(Size { w: Sizing::GROW, h: Sizing::GROW })
        .set(Flex { axis: FlexAxis::Column, gap: 0.0, align: Align::Stretch, justify: Justify::Start, wrap: false });

    w.prefab("hn::LearnWeb")
        .is_a(w.lookup("ui::Browser"))
        .set(tone_ground)
        .set(Shape { radius: 0.0, n: 4.0, border: 0.0, feather: 0.0 });

    let learn_display = w
        .prefab("hn::LearnDisplay")
        .is_a(w.lookup("ui::Words"))
        .is_a(w.lookup("Strong"))
        .set(TextStyle {
            size: size_learn_display,
            line: line_learn_display,
            role: 0,
            bold: 1,
            weight: weight_learn_display,
            ..TextStyle::default()
        });

    let learn_title = w
        .prefab("hn::LearnTitle")
        .is_a(w.lookup("ui::Words"))
        .is_a(w.lookup("Strong"))
        .set(TextStyle {
            size: size_learn_title,
            line: line_learn_title,
            role: 0,
            bold: 1,
            weight: weight_label,
            ..TextStyle::default()
        });

    let learn_body = w
        .prefab("hn::LearnBody")
        .is_a(w.lookup("ui::Words"))
        .is_a(w.lookup("Ink"))
        .set(TextStyle { size: size_learn, line: line_learn, role: 0, bold: 0, ..TextStyle::default() });

    let learn_small = w
        .prefab("hn::LearnSmall")
        .is_a(w.lookup("ui::Words"))
        .is_a(w.lookup("Muted"))
        .set(TextStyle { size: size_learn_small, line: line_learn_small, role: 0, bold: 0, ..TextStyle::default() });

    let learn_label = w
        .prefab("hn::LearnLabel")
        .is_a(w.lookup("ui::Line"))
        .is_a(w.lookup("Faint"))
        .set(TextStyle { size: size_label, line: 14.0, role: 0, bold: 1, weight: weight_label, ..TextStyle::default() });

    let learn_air = w
        .prefab("hn::LearnAir")
        .is_a(w.lookup("ui::Node"))
        .set(Size { w: Sizing::fixed(1.0), h: Sizing::fixed(learn_section) });

    let learn_air_small = w
        .prefab("hn::LearnAirSmall")
        .is_a(w.lookup("ui::Node"))
        .set(Size { w: Sizing::fixed(1.0), h: Sizing::fixed(learn_gap) });

    let learn_top_node = w
        .prefab("hn::LearnTop")
        .is_a(w.lookup("ui::Node"))
        .set(Size {
            w: Sizing::fixed(1.0),
            h: Sizing { kind: SizeKind::Percent, value: learn_top, min: 0.0, max: 0.0 },
        });

    let learn_button = w
        .prefab("hn::LearnButton")
        .is_a(w.lookup("ui::Row"))
        .add(Pressable::id())
        .set(Action { name: ScriptString::default() })
        .set(Cursor { shape: Pointer::Arrow })
        .set(tone_ink_strong)
        .set(press_of(tone_ink))
        .set(Shape { radius: learn_button_h / 2.0, n: 2.0, border: 0.0, feather: 0.0 })
        .set(Flex { axis: FlexAxis::Row, gap: 8.0, align: Align::Center, justify: Justify::Center, wrap: false })
        .set(Size { w: Sizing::FIT, h: Sizing::fixed(learn_button_h) })
        .set(Padding { l: learn_button_pad, r: learn_button_pad, t: 0.0, b: 0.0 });
    learn_button
        .child("label")
        .is_a(w.lookup("ui::Line"))
        .set(tone_ground)
        .set(FixedSize { h: true, v: false })
        .set(TextStyle { size: size_chat, line: 18.0, role: 0, bold: 1, weight: weight_label, ..TextStyle::default() });

    let learn_button_off = w
        .prefab("hn::LearnButtonOff")
        .is_a(w.lookup("ui::Row"))
        .set(tone_wash)
        .set(Shape { radius: learn_button_h / 2.0, n: 2.0, border: 0.0, feather: 0.0 })
        .set(Flex { axis: FlexAxis::Row, gap: 8.0, align: Align::Center, justify: Justify::Center, wrap: false })
        .set(Size { w: Sizing::FIT, h: Sizing::fixed(learn_button_h) })
        .set(Padding { l: learn_button_pad, r: learn_button_pad, t: 0.0, b: 0.0 });
    learn_button_off
        .child("label")
        .is_a(w.lookup("ui::Line"))
        .set(tone_ink_faint)
        .set(FixedSize { h: true, v: false })
        .set(TextStyle { size: size_chat, line: 18.0, role: 0, bold: 1, weight: weight_label, ..TextStyle::default() });

    let learn_quiet = w
        .prefab("hn::LearnQuiet")
        .is_a(w.lookup("ui::Row"))
        .add(Pressable::id())
        .set(Action { name: ScriptString::default() })
        .set(Cursor { shape: Pointer::Arrow })
        .set(tone_clear)
        .set(hover_of(tone_hover, 0.0, -1.0))
        .set(press_of(tone_press))
        .set(Shape { radius: learn_button_h / 2.0, n: 2.0, border: 0.0, feather: 0.0 })
        .set(Flex { axis: FlexAxis::Row, gap: 8.0, align: Align::Center, justify: Justify::Center, wrap: false })
        .set(Size { w: Sizing::FIT, h: Sizing::fixed(learn_button_h) })
        .set(Padding { l: learn_button_pad, r: learn_button_pad, t: 0.0, b: 0.0 });
    learn_quiet
        .child("label")
        .is_a(w.lookup("ui::Line"))
        .is_a(w.lookup("Muted"))
        .set(FixedSize { h: true, v: false })
        .set(TextStyle { size: size_chat, line: 18.0, role: 0, bold: 0, weight: weight_row, ..TextStyle::default() });

    let learn_meter = w
        .prefab("hn::LearnMeter")
        .is_a(w.lookup("ui::Row"))
        .set(tone_wash)
        .set(Shape { radius: learn_meter_h / 2.0, n: 2.0, border: 0.0, feather: 0.0 })
        .set(Flex { axis: FlexAxis::Row, gap: 0.0, align: Align::Stretch, justify: Justify::Start, wrap: false })
        .set(Size { w: Sizing::GROW, h: Sizing::fixed(learn_meter_h) });
    learn_meter
        .child("fill")
        .is_a(w.lookup("ui::Node"))
        .set(tone_ink_strong)
        .set(Shape { radius: learn_meter_h / 2.0, n: 2.0, border: 0.0, feather: 0.0 })
        .set(Size {
            w: Sizing { kind: SizeKind::Percent, value: 0.0, min: 0.0, max: 0.0 },
            h: Sizing::GROW,
        });

    let learn_field = w
        .prefab("hn::LearnField")
        .is_a(w.lookup("ui::Row"))
        .set(tone_card)
        .set(edge_of(tone_line_strong))
        .set(Shape { radius: learn_radius, n: 4.0, border: 1.0, feather: 0.0 })
        .set(Cursor { shape: Pointer::Text })
        .set(Flex { axis: FlexAxis::Row, gap: 10.0, align: Align::Center, justify: Justify::Start, wrap: false })
        .set(Size { w: Sizing::GROW, h: Sizing::fixed(learn_field_h) })
        .set(Padding { l: 18.0, r: 12.0, t: 0.0, b: 0.0 });
    learn_field
        .child("text")
        .is_a(w.lookup("ui::Line"))
        .is_a(w.lookup("Strong"))
        .set(FixedSize { h: true, v: false })
        .set(TextStyle { size: size_learn, line: 22.0, role: 0, bold: 0, ..TextStyle::default() })
        .set(TextEdit {
            caret: 0,
            anchor: 0,
            mark_lo: 0,
            mark_hi: 0,
            focused: true,
            caret_dark: tone_ink_strong.dark,
            caret_light: tone_ink_strong.light,
            ..TextEdit::default()
        });
    learn_field
        .child("hint")
        .is_a(w.lookup("ui::Lead"))
        .is_a(w.lookup("Faint"))
        .set(TextStyle { size: size_learn, line: 22.0, role: 0, bold: 0, ..TextStyle::default() });
    learn_field.child("spacer").is_a(w.lookup("ui::Spacer"));
    learn_field.child("go").is_a(w.lookup("ui::Row"));

    let learn_code = w
        .prefab("hn::LearnCode")
        .is_a(w.lookup("ui::Column"))
        .set(tone_well)
        .set(edge_of(tone_line))
        .set(Shape { radius: radius_card, n: 4.0, border: 1.0, feather: 0.0 })
        .set(Size { w: Sizing::GROW, h: Sizing::FIT })
        .set(Padding { l: learn_code_pad, r: learn_code_pad, t: learn_code_pad, b: learn_code_pad });
    learn_code
        .child("text")
        .is_a(w.lookup("ui::Words"))
        .set(tone_code_ink)
        .set(TextStyle { size: size_body, line: 20.0, role: 9, bold: 0, ..TextStyle::default() });

    let learn_home = w
        .prefab("hn::LearnHome")
        .is_a(w.lookup("ui::Column"))
        .set(Flex { axis: FlexAxis::Column, gap: 0.0, align: Align::Stretch, justify: Justify::Start, wrap: false })
        .set(Size { w: Sizing::GROW, h: Sizing::GROW });
    learn_home.child("top").is_a(learn_top_node);
    learn_home
        .child("ask")
        .is_a(learn_display)
        .set(Text { s: ScriptString::from("What\u{2019}s on your mind?") });
    learn_home.child("a1").is_a(learn_air_small);
    learn_home
        .child("sub")
        .is_a(learn_small)
        .set(Text {
            s: ScriptString::from(
                "Ask for anything. Ask to understand something and you get a short lesson that asks you back.",
            ),
        })
        .set(TextStyle { size: size_chat, line: line_chat, role: 0, bold: 0, ..TextStyle::default() });
    learn_home.child("a2").is_a(learn_air);
    learn_home.child("field").is_a(learn_field);
    learn_home.child("a3").is_a(learn_air_small);
    learn_home
        .child("note")
        .is_a(w.lookup("ui::Words"))
        .set(tone_error)
        .set(TextStyle { size: size_learn_small, line: line_learn_small, role: 0, bold: 0, ..TextStyle::default() });
    learn_home.child("a4").is_a(learn_air);
    learn_home.child("label").is_a(learn_label);
    learn_home.child("a5").is_a(learn_air_small);
    learn_home
        .child("courses")
        .is_a(w.lookup("ui::List"))
        .set(Flex { axis: FlexAxis::Column, gap: learn_gap, align: Align::Stretch, justify: Justify::Start, wrap: false })
        .set(Size { w: Sizing::GROW, h: Sizing::FIT });
    learn_home.child("rest").is_a(w.lookup("ui::Spacer"));
    learn_home
        .child("streak")
        .is_a(w.lookup("ui::Line"))
        .is_a(w.lookup("Faint"))
        .set(TextStyle { size: size_learn_small, line: line_learn_small, role: 0, bold: 0, ..TextStyle::default() });

    let learn_course = w
        .prefab("hn::LearnCourse")
        .is_a(w.lookup("ui::Column"))
        .add(Pressable::id())
        .set(Action { name: ScriptString::default() })
        .set(Cursor { shape: Pointer::Arrow })
        .set(tone_card)
        .set(edge_of(tone_line))
        .set(Shape { radius: learn_radius, n: 4.0, border: 1.0, feather: 0.0 })
        .set(hover_of(tone_hover, 0.0, -1.0))
        .set(press_of(tone_press))
        .set(Flex { axis: FlexAxis::Column, gap: 10.0, align: Align::Stretch, justify: Justify::Start, wrap: false })
        .set(Size { w: Sizing::GROW, h: Sizing::FIT })
        .set(Padding { l: learn_course_pad, r: learn_course_pad, t: 14.0, b: 16.0 });
    let lc_head = learn_course
        .child("head")
        .is_a(w.lookup("ui::Row"))
        .set(Flex { axis: FlexAxis::Row, gap: 10.0, align: Align::Center, justify: Justify::Start, wrap: false })
        .set(Size { w: Sizing::GROW, h: Sizing::FIT });
    lc_head
        .child("title")
        .is_a(w.lookup("ui::Lead"))
        .is_a(w.lookup("Strong"))
        .set(TextStyle { size: size_chat_h3, line: 22.0, role: 0, bold: 1, weight: weight_label, ..TextStyle::default() });
    lc_head.child("spacer").is_a(w.lookup("ui::Spacer"));
    lc_head
        .child("due")
        .is_a(w.lookup("ui::Line"))
        .is_a(w.lookup("Muted"))
        .set(FixedSize { h: true, v: false })
        .set(TextStyle { size: size_learn_small, line: line_learn_small, role: 0, bold: 0, ..TextStyle::default() });
    learn_course
        .child("next")
        .is_a(w.lookup("ui::Lead"))
        .is_a(w.lookup("Muted"))
        .set(TextStyle { size: size_learn_small, line: line_learn_small, role: 0, bold: 0, ..TextStyle::default() });
    learn_course.child("meter").is_a(learn_meter);

    let learn_ghost = w
        .prefab("hn::LearnGhost")
        .is_a(w.lookup("ui::Row"))
        .set(Flex { axis: FlexAxis::Row, gap: 14.0, align: Align::Center, justify: Justify::Start, wrap: false })
        .set(Size { w: Sizing::GROW, h: Sizing::fixed(learn_option_h) })
        .set(Padding { l: 10.0, r: learn_option_pad, t: 0.0, b: 0.0 });
    learn_ghost
        .child("disc")
        .is_a(w.lookup("ui::Node"))
        .set(tone_wash)
        .set(Shape { radius: learn_disc / 2.0, n: 2.0, border: 0.0, feather: 0.0 })
        .set(Size { w: Sizing::fixed(learn_disc), h: Sizing::fixed(learn_disc) });
    let lg_bars = learn_ghost
        .child("bars")
        .is_a(w.lookup("ui::Column"))
        .set(Flex { axis: FlexAxis::Column, gap: 8.0, align: Align::Start, justify: Justify::Center, wrap: false })
        .set(Size { w: Sizing::GROW, h: Sizing::FIT });
    lg_bars
        .child("title")
        .is_a(w.lookup("ui::Node"))
        .set(tone_wash)
        .set(Shape { radius: 4.0, n: 4.0, border: 0.0, feather: 0.0 })
        .set(Size {
            w: Sizing { kind: SizeKind::Percent, value: 0.34, min: 0.0, max: 0.0 },
            h: Sizing::fixed(10.0),
        });
    lg_bars
        .child("about")
        .is_a(w.lookup("ui::Node"))
        .set(tone_hover)
        .set(Shape { radius: 4.0, n: 4.0, border: 0.0, feather: 0.0 })
        .set(Size {
            w: Sizing { kind: SizeKind::Percent, value: 0.62, min: 0.0, max: 0.0 },
            h: Sizing::fixed(8.0),
        });

    let learn_ghost_short = w.prefab("hn::LearnGhostShort").is_a(learn_ghost);
    let lgs_bars = learn_ghost_short.child("bars");
    lgs_bars.child("title").set(Size {
        w: Sizing { kind: SizeKind::Percent, value: 0.24, min: 0.0, max: 0.0 },
        h: Sizing::fixed(10.0),
    });
    lgs_bars.child("about").set(Size {
        w: Sizing { kind: SizeKind::Percent, value: 0.48, min: 0.0, max: 0.0 },
        h: Sizing::fixed(8.0),
    });

    let learn_ghost_long = w.prefab("hn::LearnGhostLong").is_a(learn_ghost);
    let lgl_bars = learn_ghost_long.child("bars");
    lgl_bars.child("title").set(Size {
        w: Sizing { kind: SizeKind::Percent, value: 0.42, min: 0.0, max: 0.0 },
        h: Sizing::fixed(10.0),
    });
    lgl_bars.child("about").set(Size {
        w: Sizing { kind: SizeKind::Percent, value: 0.7, min: 0.0, max: 0.0 },
        h: Sizing::fixed(8.0),
    });

    let learn_making = w
        .prefab("hn::LearnMaking")
        .is_a(w.lookup("ui::Column"))
        .set(Flex { axis: FlexAxis::Column, gap: 0.0, align: Align::Stretch, justify: Justify::Start, wrap: false })
        .set(Size { w: Sizing::GROW, h: Sizing::GROW });
    learn_making.child("top").is_a(learn_top_node);
    learn_making.child("kicker").is_a(learn_label);
    learn_making.child("a0").is_a(learn_air_small);
    learn_making.child("title").is_a(learn_display);
    learn_making.child("a1").is_a(learn_air_small);
    let lm_status = learn_making
        .child("status")
        .is_a(w.lookup("ui::Row"))
        .set(Flex { axis: FlexAxis::Row, gap: 10.0, align: Align::Center, justify: Justify::Start, wrap: false })
        .set(Size { w: Sizing::GROW, h: Sizing::FIT });
    lm_status
        .child("ring")
        .is_a(w.lookup("hn::ChatWorking"))
        .set(Tooltip { text: ScriptString::from("Working") });
    lm_status
        .child("sub")
        .is_a(w.lookup("ui::Line"))
        .is_a(w.lookup("Muted"))
        .set(TextStyle { size: size_chat, line: line_chat, role: 0, bold: 0, ..TextStyle::default() });
    learn_making.child("a2").is_a(learn_air);
    let lm_ghosts = learn_making
        .child("ghosts")
        .is_a(w.lookup("ui::Column"))
        .set(Flex { axis: FlexAxis::Column, gap: 4.0, align: Align::Stretch, justify: Justify::Start, wrap: false })
        .set(Size { w: Sizing::GROW, h: Sizing::FIT });
    lm_ghosts.child("g1").is_a(learn_ghost);
    lm_ghosts.child("g2").is_a(learn_ghost_long);
    lm_ghosts.child("g3").is_a(learn_ghost_short);
    lm_ghosts.child("g4").is_a(learn_ghost);
    lm_ghosts.child("g5").is_a(learn_ghost_long);
    learn_making.child("rest").is_a(w.lookup("ui::Spacer"));
    let lm_row = learn_making
        .child("row")
        .is_a(w.lookup("ui::Row"))
        .set(Flex { axis: FlexAxis::Row, gap: 0.0, align: Align::Center, justify: Justify::End, wrap: false })
        .set(Size { w: Sizing::GROW, h: Sizing::FIT });
    lm_row
        .child("hint")
        .is_a(w.lookup("ui::Line"))
        .is_a(w.lookup("Faint"))
        .set(Text { s: ScriptString::from("esc") })
        .set(TextStyle { size: size_learn_small, line: line_learn_small, role: 0, bold: 0, ..TextStyle::default() })
        .set(Padding { l: 0.0, r: 8.0, t: 0.0, b: 0.0 });
    let lm_cancel = lm_row
        .child("cancel")
        .is_a(learn_quiet)
        .set(Action { name: ScriptString::from("learn:back") })
        .set(tone_wash);
    lm_cancel.child("label").set(Text { s: ScriptString::from("Cancel") });

    let back_chevron = || Vector {
        d: ScriptString::from("M10 3 L5 8 L10 13"),
        view_x: 0.0,
        view_y: 0.0,
        view_w: 16.0,
        view_h: 16.0,
        inset_l: 0.0,
        inset_t: 0.0,
        inset_r: 0.0,
        inset_b: 0.0,
        stroke_w: 1.4,
        ..Vector::default()
    };

    let learn_step = w
        .prefab("hn::LearnStep")
        .is_a(w.lookup("ui::Column"))
        .set(Flex { axis: FlexAxis::Column, gap: 0.0, align: Align::Stretch, justify: Justify::Start, wrap: false })
        .set(Size { w: Sizing::GROW, h: Sizing::GROW });
    let ls_head = learn_step
        .child("head")
        .is_a(w.lookup("ui::Row"))
        .set(Flex { axis: FlexAxis::Row, gap: 12.0, align: Align::Center, justify: Justify::Start, wrap: false })
        .set(Size { w: Sizing::GROW, h: Sizing::fixed(learn_head_h) });
    let ls_back = ls_head
        .child("back")
        .is_a(w.lookup("ui::IconButton"))
        .set(Action { name: ScriptString::from("learn:back") })
        .set(AlignSelf { align: Align::Center })
        .set(Tooltip { text: ScriptString::from("Leave  esc") });
    ls_back
        .child("icon")
        .is_a(w.lookup("ui::Node"))
        .set(tone_clear)
        .set(stroke_of(tone_ink_muted))
        .set(Size { w: Sizing::fixed(tree_icon), h: Sizing::fixed(tree_icon) })
        .set(back_chevron());
    let ls_bar = ls_head
        .child("bar")
        .is_a(learn_meter)
        .set(Size { w: Sizing::GROW, h: Sizing::fixed(learn_bar_h) })
        .set(Shape { radius: learn_bar_radius, n: 2.0, border: 0.0, feather: 0.0 });
    ls_bar.child("fill").set(Shape { radius: learn_bar_radius, n: 2.0, border: 0.0, feather: 0.0 });

    let ls_content = learn_step
        .child("content")
        .is_a(w.lookup("ui::Scroll"))
        .set(CaretScroll { margin: library_pad, omega: textarea_glide_omega, zeta: textarea_glide_zeta })
        .set(ClipFade { len: chat_fade_len })
        .set(Flex { axis: FlexAxis::Column, gap: 0.0, align: Align::Stretch, justify: Justify::Start, wrap: false })
        .set(Size { w: Sizing::GROW, h: Sizing::GROW })
        .set(Padding { l: 0.0, r: 0.0, t: learn_section, b: learn_gap });
    ls_content.child("kicker").is_a(learn_label);
    ls_content.child("a1").is_a(learn_air_small);
    ls_content.child("title").is_a(learn_title);
    ls_content.child("a2").is_a(learn_air_small);
    ls_content.child("body").is_a(learn_body);
    ls_content
        .child("code")
        .is_a(w.lookup("ui::List"))
        .set(Flex { axis: FlexAxis::Column, gap: 0.0, align: Align::Stretch, justify: Justify::Start, wrap: false })
        .set(Size { w: Sizing::GROW, h: Sizing::FIT })
        .set(Padding { l: 0.0, r: 0.0, t: learn_gap, b: 0.0 });
    ls_content.child("a3").is_a(learn_air_small);
    ls_content
        .child("answers")
        .is_a(w.lookup("ui::List"))
        .set(Flex { axis: FlexAxis::Column, gap: 8.0, align: Align::Stretch, justify: Justify::Start, wrap: false })
        .set(Size { w: Sizing::GROW, h: Sizing::FIT });

    let ls_foot = learn_step
        .child("foot")
        .is_a(w.lookup("ui::Column"))
        .set(Flex { axis: FlexAxis::Column, gap: learn_gap, align: Align::Stretch, justify: Justify::Start, wrap: false })
        .set(Size { w: Sizing::GROW, h: Sizing::FIT })
        .set(Padding { l: 0.0, r: 0.0, t: learn_gap, b: 0.0 });
    ls_foot
        .child("said")
        .is_a(w.lookup("ui::List"))
        .set(Flex { axis: FlexAxis::Column, gap: 0.0, align: Align::Stretch, justify: Justify::Start, wrap: false })
        .set(Size { w: Sizing::GROW, h: Sizing::FIT });
    let ls_row = ls_foot
        .child("row")
        .is_a(w.lookup("ui::Row"))
        .set(Flex { axis: FlexAxis::Row, gap: 8.0, align: Align::Center, justify: Justify::End, wrap: false })
        .set(Size { w: Sizing::GROW, h: Sizing::FIT });
    ls_row
        .child("hint")
        .is_a(w.lookup("ui::Line"))
        .is_a(w.lookup("Faint"))
        .set(TextStyle { size: size_learn_small, line: line_learn_small, role: 0, bold: 0, ..TextStyle::default() })
        .set(Padding { l: 0.0, r: 8.0, t: 0.0, b: 0.0 });
    ls_row.child("go").is_a(w.lookup("ui::Row"));

    let learn_said = w
        .prefab("hn::LearnSaid")
        .is_a(w.lookup("ui::Column"))
        .set(tone_card)
        .set(Shape { radius: learn_radius, n: 4.0, border: 0.0, feather: 0.0 })
        .set(Flex { axis: FlexAxis::Column, gap: 4.0, align: Align::Stretch, justify: Justify::Start, wrap: false })
        .set(Size { w: Sizing::GROW, h: Sizing::FIT })
        .set(Padding { l: learn_course_pad, r: learn_course_pad, t: 14.0, b: 16.0 });
    learn_said
        .child("verdict")
        .is_a(w.lookup("ui::Line"))
        .set(tone_ink_strong)
        .set(TextStyle { size: size_chat, line: 20.0, role: 0, bold: 1, weight: weight_label, ..TextStyle::default() });
    learn_said
        .child("why")
        .is_a(w.lookup("ui::Words"))
        .is_a(w.lookup("Ink"))
        .set(TextStyle { size: size_chat, line: line_chat, role: 0, bold: 0, ..TextStyle::default() });

    let learn_said_right = w.prefab("hn::LearnSaidRight").is_a(learn_said).set(tone_success_wash);
    learn_said_right.child("verdict").set(tone_success);

    let learn_said_wrong = w.prefab("hn::LearnSaidWrong").is_a(learn_said).set(tone_error_wash);
    learn_said_wrong.child("verdict").set(tone_error);

    let learn_option_look = w
        .prefab("hn::LearnOptionLook")
        .is_a(w.lookup("ui::Row"))
        .set(tone_card)
        .set(edge_of(tone_line))
        .set(Shape { radius: learn_radius, n: 4.0, border: 1.0, feather: 0.0 })
        .set(Flex { axis: FlexAxis::Row, gap: 14.0, align: Align::Center, justify: Justify::Start, wrap: false })
        .set(Size {
            w: Sizing::GROW,
            h: Sizing { kind: SizeKind::Fit, value: 0.0, min: learn_option_h, max: 0.0 },
        })
        .set(Padding { l: learn_option_pad, r: learn_option_pad, t: 10.0, b: 10.0 });
    let lo_key = learn_option_look
        .child("key")
        .is_a(w.lookup("ui::Row"))
        .set(tone_wash)
        .set(Shape { radius: 6.0, n: 4.0, border: 0.0, feather: 0.0 })
        .set(Flex { axis: FlexAxis::Row, gap: 0.0, align: Align::Center, justify: Justify::Center, wrap: false })
        .set(Size { w: Sizing::fixed(learn_key), h: Sizing::fixed(learn_key) });
    lo_key
        .child("label")
        .is_a(w.lookup("ui::Line"))
        .is_a(w.lookup("Muted"))
        .set(FixedSize { h: true, v: false })
        .set(TextStyle { size: size_caption, line: 14.0, role: 0, bold: 1, weight: weight_label, ..TextStyle::default() });
    learn_option_look
        .child("words")
        .is_a(w.lookup("ui::Words"))
        .is_a(w.lookup("Ink"))
        .set(Size { w: Sizing::GROW, h: Sizing::FIT })
        .set(TextStyle { size: size_chat_h3, line: 22.0, role: 0, bold: 0, ..TextStyle::default() });

    let learn_option = w
        .prefab("hn::LearnOption")
        .is_a(learn_option_look)
        .add(Pressable::id())
        .set(Action { name: ScriptString::default() })
        .set(Cursor { shape: Pointer::Arrow })
        .set(hover_of(tone_hover, 0.0, -1.0))
        .set(press_of(tone_press));

    let learn_option_picked = w
        .prefab("hn::LearnOptionPicked")
        .is_a(learn_option)
        .set(tone_selection_focus)
        .set(edge_of(tone_ink_strong));
    learn_option_picked.child("words").set(tone_ink_strong);

    let learn_option_right = w
        .prefab("hn::LearnOptionRight")
        .is_a(learn_option_look)
        .set(tone_success_wash)
        .set(edge_of(tone_success));
    learn_option_right.child("words").set(tone_ink_strong);

    let learn_option_wrong = w
        .prefab("hn::LearnOptionWrong")
        .is_a(learn_option_look)
        .set(tone_error_wash)
        .set(edge_of(tone_error));
    learn_option_wrong.child("words").set(tone_ink_strong);

    let learn_option_dim = w.prefab("hn::LearnOptionDim").is_a(learn_option_look).set(tone_clear);
    learn_option_dim.child("words").set(tone_ink_faint);

    let learn_item = w.prefab("hn::LearnItem").is_a(learn_option_look);
    learn_item
        .child("spacer")
        .is_a(w.lookup("ui::Spacer"))
        .set(Size { w: Sizing::fixed(0.0), h: Sizing::fixed(1.0) });
    let li_up = learn_item
        .child("up")
        .is_a(w.lookup("ui::IconButton"))
        .set(AlignSelf { align: Align::Center })
        .set(Tooltip { text: ScriptString::from("Move up") });
    li_up
        .child("icon")
        .is_a(w.lookup("ui::Symbol"))
        .set(Size { w: Sizing::fixed(tree_icon), h: Sizing::fixed(tree_icon) })
        .set(Icon { glyph: ScriptString::from("\u{EAB7}") });
    let li_down = learn_item
        .child("down")
        .is_a(w.lookup("ui::IconButton"))
        .set(AlignSelf { align: Align::Center })
        .set(Tooltip { text: ScriptString::from("Move down") });
    li_down
        .child("icon")
        .is_a(w.lookup("ui::Symbol"))
        .set(Size { w: Sizing::fixed(tree_icon), h: Sizing::fixed(tree_icon) })
        .set(Icon { glyph: ScriptString::from("\u{EAB4}") });

    let learn_item_picked = w
        .prefab("hn::LearnItemPicked")
        .is_a(learn_item)
        .set(tone_selection_focus)
        .set(edge_of(tone_ink_strong));
    learn_item_picked.child("words").set(tone_ink_strong);

    w.prefab("hn::LearnItemRight").is_a(learn_option_right);
    w.prefab("hn::LearnItemWrong").is_a(learn_option_wrong);

    let learn_done = w
        .prefab("hn::LearnDone")
        .is_a(w.lookup("ui::Column"))
        .set(Flex { axis: FlexAxis::Column, gap: 0.0, align: Align::Stretch, justify: Justify::Start, wrap: false })
        .set(Size { w: Sizing::GROW, h: Sizing::GROW });
    learn_done.child("top").is_a(learn_top_node);
    learn_done.child("kicker").is_a(learn_label);
    learn_done.child("a1").is_a(learn_air_small);
    learn_done.child("title").is_a(learn_display);
    learn_done.child("a2").is_a(learn_air_small);
    learn_done.child("score").is_a(learn_body);
    learn_done.child("a3").is_a(learn_air_small);
    learn_done
        .child("next")
        .is_a(learn_small)
        .set(TextStyle { size: size_chat, line: line_chat, role: 0, bold: 0, ..TextStyle::default() });
    learn_done.child("a4").is_a(learn_air);
    let ld_row = learn_done
        .child("row")
        .is_a(w.lookup("ui::Row"))
        .set(Flex { axis: FlexAxis::Row, gap: 8.0, align: Align::Center, justify: Justify::Start, wrap: false })
        .set(Size { w: Sizing::GROW, h: Sizing::FIT });
    ld_row.child("go").is_a(w.lookup("ui::Row"));
    let ld_home = ld_row
        .child("home")
        .is_a(learn_quiet)
        .set(Action { name: ScriptString::from("learn:home") });
    ld_home.child("label").set(Text { s: ScriptString::from("Back") });

    let home_btn = w
        .prefab("hn::LearnHomeButton")
        .is_a(w.lookup("ui::IconButton"))
        .set(Action { name: ScriptString::from("learn:show") })
        .set(Tooltip { text: ScriptString::from("Start") });
    home_btn
        .child("icon")
        .is_a(w.lookup("ui::Node"))
        .set(tone_clear)
        .set(stroke_of(tone_ink_muted))
        .set(Size { w: Sizing::fixed(tree_icon), h: Sizing::fixed(tree_icon) })
        .set(Vector {
            d: ScriptString::from("M2.5 7.5 L8 2.5 L13.5 7.5 M4 6.5 V13 H12 V6.5"),
            view_x: 0.0,
            view_y: 0.0,
            view_w: 16.0,
            view_h: 16.0,
            inset_l: 0.0,
            inset_t: 0.0,
            inset_r: 0.0,
            inset_b: 0.0,
            stroke_w: 1.3,
            ..Vector::default()
        });

    let side_new = w
        .prefab("hn::SideNew")
        .is_a(w.lookup("ui::Column"))
        .set(Size { w: Sizing::GROW, h: Sizing::FIT })
        .set(Padding { l: side_inset, r: 0.0, t: 0.0, b: 0.0 });
    let sn_row = side_new
        .child("row")
        .is_a(w.lookup("ui::Row"))
        .add(Pressable::id())
        .set(Action { name: ScriptString::from("chat:new") })
        .set(Cursor { shape: Pointer::Arrow })
        .set(tone_clear)
        .set(Shape { radius: radius_row, n: 4.0, border: 0.0, feather: 0.0 })
        .set(hover_of(tone_hover, 0.0, -1.0))
        .set(press_of(tone_press))
        .set(Flex { axis: FlexAxis::Row, gap: 6.0, align: Align::Center, justify: Justify::Start, wrap: false })
        .set(Size { w: Sizing::GROW, h: Sizing::fixed(tree_row_h) })
        .set(Padding { l: label_inset - side_inset, r: tree_pad_r, t: 0.0, b: 0.0 });
    sn_row
        .child("mark")
        .is_a(w.lookup("ui::Node"))
        .set(tone_clear)
        .set(stroke_of(tone_ink))
        .set(Size { w: Sizing::fixed(tree_kind), h: Sizing::fixed(tree_kind) })
        .set(Vector {
            d: ScriptString::from(
                "M7 3 H4 A1.5 1.5 0 0 0 2.5 4.5 V12 A1.5 1.5 0 0 0 4 13.5 H11.5 A1.5 1.5 0 0 0 13 12 V9 M6.5 9.5 L7 7.5 L12.5 2 L14 3.5 L8.5 9 Z",
            ),
            view_x: 0.0,
            view_y: 0.0,
            view_w: 16.0,
            view_h: 16.0,
            inset_l: 0.0,
            inset_t: 0.0,
            inset_r: 0.0,
            inset_b: 0.0,
            stroke_w: 1.3,
            ..Vector::default()
        });
    sn_row
        .child("label")
        .is_a(w.lookup("ui::Lead"))
        .is_a(w.lookup("Strong"))
        .set(Text { s: ScriptString::from("New") })
        .set(TextStyle { size: size_row, line: line_row, role: 0, bold: 0, weight: weight_tree, ..TextStyle::default() });
    sn_row.child("spacer").is_a(w.lookup("ui::Spacer"));
    sn_row
        .child("keys")
        .is_a(w.lookup("ui::Line"))
        .is_a(w.lookup("Faint"))
        .set(Text { s: ScriptString::from("\u{2318}N") })
        .set(FixedSize { h: true, v: false })
        .set(TextStyle { size: size_caption, line: 14.0, role: 0, bold: 0, ..TextStyle::default() })
        .set(HoverShow { row: 0, keep: false, away: false });
    side_new
        .child("gap")
        .is_a(w.lookup("ui::Node"))
        .set(Size { w: Sizing::GROW, h: Sizing::fixed(10.0) });
    side_new
        .child("courses")
        .is_a(w.lookup("ui::Column"))
        .set(Flex { axis: FlexAxis::Column, gap: 0.0, align: Align::Stretch, justify: Justify::Start, wrap: false })
        .set(Size { w: Sizing::GROW, h: Sizing::FIT });

    let side_course = w
        .prefab("hn::SideCourse")
        .is_a(w.lookup("ui::Row"))
        .add(Pressable::id())
        .set(Action { name: ScriptString::default() })
        .set(Cursor { shape: Pointer::Arrow })
        .set(tone_clear)
        .set(Shape { radius: radius_row, n: 4.0, border: 0.0, feather: 0.0 })
        .set(hover_of(tone_hover, 0.0, -1.0))
        .set(press_of(tone_press))
        .set(Flex { axis: FlexAxis::Row, gap: 8.0, align: Align::Center, justify: Justify::Start, wrap: false })
        .set(Size { w: Sizing::GROW, h: Sizing::fixed(tree_row_h) })
        .set(Padding { l: label_inset - side_inset + tree_kind + 6.0, r: tree_pad_r, t: 0.0, b: 0.0 });
    side_course
        .child("title")
        .is_a(w.lookup("ui::Lead"))
        .is_a(w.lookup("Ink"))
        .set(TextStyle { size: size_row, line: line_row, role: 0, bold: 0, weight: weight_tree, ..TextStyle::default() });
    side_course
        .child("due")
        .is_a(w.lookup("ui::Line"))
        .is_a(w.lookup("Faint"))
        .set(FixedSize { h: true, v: false })
        .set(TextStyle { size: size_caption, line: 14.0, role: 0, bold: 0, ..TextStyle::default() });

    w.prefab("hn::SideCourseOn").is_a(side_course).set(tone_selection);

    let learn_path = w
        .prefab("hn::LearnPath")
        .is_a(w.lookup("ui::Column"))
        .set(Flex { axis: FlexAxis::Column, gap: 0.0, align: Align::Stretch, justify: Justify::Start, wrap: false })
        .set(Size { w: Sizing::GROW, h: Sizing::GROW });
    let lp_head = learn_path
        .child("head")
        .is_a(w.lookup("ui::Row"))
        .set(Flex { axis: FlexAxis::Row, gap: 12.0, align: Align::Center, justify: Justify::Start, wrap: false })
        .set(Size { w: Sizing::GROW, h: Sizing::fixed(learn_head_h) });
    let lp_back = lp_head
        .child("back")
        .is_a(w.lookup("ui::IconButton"))
        .set(Action { name: ScriptString::from("learn:back") })
        .set(AlignSelf { align: Align::Center })
        .set(Tooltip { text: ScriptString::from("Back  esc") });
    lp_back
        .child("icon")
        .is_a(w.lookup("ui::Node"))
        .set(tone_clear)
        .set(stroke_of(tone_ink_muted))
        .set(Size { w: Sizing::fixed(tree_icon), h: Sizing::fixed(tree_icon) })
        .set(back_chevron());
    learn_path.child("top").is_a(w.lookup("ui::Node")).set(Size {
        w: Sizing::fixed(1.0),
        h: Sizing { kind: SizeKind::Percent, value: 0.04, min: 0.0, max: 0.0 },
    });
    learn_path.child("kicker").is_a(learn_label);
    learn_path.child("a1").is_a(learn_air_small);
    learn_path.child("title").is_a(learn_display);
    learn_path.child("a2").is_a(learn_air_small);
    learn_path
        .child("goal")
        .is_a(learn_small)
        .set(TextStyle { size: size_chat, line: line_chat, role: 0, bold: 0, ..TextStyle::default() });
    learn_path.child("a3").is_a(learn_air);
    learn_path
        .child("lessons")
        .is_a(w.lookup("ui::List"))
        .set(Flex { axis: FlexAxis::Column, gap: 2.0, align: Align::Stretch, justify: Justify::Start, wrap: false })
        .set(Size { w: Sizing::GROW, h: Sizing::FIT });

    let learn_disc_prefab = w
        .prefab("hn::LearnDisc")
        .is_a(w.lookup("ui::Row"))
        .set(tone_wash)
        .set(Shape { radius: learn_disc / 2.0, n: 2.0, border: 0.0, feather: 0.0 })
        .set(Flex { axis: FlexAxis::Row, gap: 0.0, align: Align::Center, justify: Justify::Center, wrap: false })
        .set(Size { w: Sizing::fixed(learn_disc), h: Sizing::fixed(learn_disc) });
    learn_disc_prefab
        .child("label")
        .is_a(w.lookup("ui::Line"))
        .is_a(w.lookup("Muted"))
        .set(FixedSize { h: true, v: false })
        .set(TextStyle { size: size_caption, line: 14.0, role: 0, bold: 1, weight: weight_label, ..TextStyle::default() });

    let learn_lesson_look = w
        .prefab("hn::LearnLessonLook")
        .is_a(w.lookup("ui::Row"))
        .set(tone_clear)
        .set(Shape { radius: radius_row, n: 4.0, border: 0.0, feather: 0.0 })
        .set(Flex { axis: FlexAxis::Row, gap: 12.0, align: Align::Center, justify: Justify::Start, wrap: false })
        .set(Size { w: Sizing::GROW, h: Sizing::fixed(learn_lesson_h) })
        .set(Padding { l: learn_course_pad, r: learn_course_pad, t: 0.0, b: 0.0 });
    learn_lesson_look.child("disc").is_a(learn_disc_prefab);
    learn_lesson_look
        .child("title")
        .is_a(w.lookup("ui::Lead"))
        .is_a(w.lookup("Ink"))
        .set(TextStyle { size: size_chat, line: 20.0, role: 0, bold: 0, ..TextStyle::default() });
    learn_lesson_look.child("spacer").is_a(w.lookup("ui::Spacer"));
    learn_lesson_look
        .child("state")
        .is_a(w.lookup("ui::Line"))
        .is_a(w.lookup("Faint"))
        .set(FixedSize { h: true, v: false })
        .set(TextStyle { size: size_learn_small, line: line_learn_small, role: 0, bold: 0, ..TextStyle::default() });

    w.prefab("hn::LearnLesson")
        .is_a(learn_lesson_look)
        .add(Pressable::id())
        .set(Action { name: ScriptString::default() })
        .set(Cursor { shape: Pointer::Arrow })
        .set(hover_of(tone_hover, 0.0, -1.0))
        .set(press_of(tone_press));

    let learn_lesson_later = w.prefab("hn::LearnLessonLater").is_a(learn_lesson_look);
    let lll_disc = learn_lesson_later.child("disc").set(tone_hover);
    lll_disc.child("label").set(tone_ink_faint);
    learn_lesson_later.child("title").set(tone_ink_faint);

    let learn_lesson_next = w
        .prefab("hn::LearnLessonNext")
        .is_a(w.lookup("ui::Column"))
        .set(tone_card)
        .set(edge_of(tone_line))
        .set(Shape { radius: learn_radius, n: 4.0, border: 1.0, feather: 0.0 })
        .set(Flex { axis: FlexAxis::Column, gap: 10.0, align: Align::Stretch, justify: Justify::Start, wrap: false })
        .set(Size { w: Sizing::GROW, h: Sizing::FIT })
        .set(Padding { l: learn_course_pad, r: learn_course_pad, t: 16.0, b: 18.0 });
    let lln_head = learn_lesson_next
        .child("head")
        .is_a(w.lookup("ui::Row"))
        .set(Flex { axis: FlexAxis::Row, gap: 12.0, align: Align::Center, justify: Justify::Start, wrap: false })
        .set(Size { w: Sizing::GROW, h: Sizing::FIT });
    let lln_disc = lln_head.child("disc").is_a(learn_disc_prefab).set(tone_ink_strong);
    lln_disc.child("label").set(tone_ground);
    lln_head
        .child("title")
        .is_a(w.lookup("ui::Words"))
        .is_a(w.lookup("Strong"))
        .set(Size { w: Sizing::GROW, h: Sizing::FIT })
        .set(TextStyle { size: size_chat_h2, line: line_chat_h2, role: 0, bold: 1, weight: weight_label, ..TextStyle::default() });
    let lln_body = learn_lesson_next
        .child("body")
        .is_a(w.lookup("ui::Row"))
        .set(Flex { axis: FlexAxis::Row, gap: 0.0, align: Align::Start, justify: Justify::Start, wrap: false })
        .set(Size { w: Sizing::GROW, h: Sizing::FIT })
        .set(Padding { l: learn_disc + 12.0, r: 0.0, t: 0.0, b: 0.0 });
    lln_body
        .child("about")
        .is_a(w.lookup("ui::Words"))
        .is_a(w.lookup("Ink"))
        .set(Size { w: Sizing::GROW, h: Sizing::FIT })
        .set(TextStyle { size: size_chat, line: line_chat, role: 0, bold: 0, ..TextStyle::default() });
    let lln_foot = learn_lesson_next
        .child("foot")
        .is_a(w.lookup("ui::Row"))
        .set(Flex { axis: FlexAxis::Row, gap: 10.0, align: Align::Center, justify: Justify::Start, wrap: false })
        .set(Size { w: Sizing::GROW, h: Sizing::FIT })
        .set(Padding { l: learn_disc + 12.0, r: 0.0, t: 6.0, b: 0.0 });
    lln_foot.child("go").is_a(w.lookup("ui::Row"));
    lln_foot
        .child("hint")
        .is_a(w.lookup("ui::Line"))
        .is_a(w.lookup("Faint"))
        .set(Text { s: ScriptString::from("return") })
        .set(TextStyle { size: size_learn_small, line: line_learn_small, role: 0, bold: 0, ..TextStyle::default() });
}

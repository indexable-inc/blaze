//! Generative UI prefabs (`hn::ChatUi`, `hn::Gen*`, `hn::ChatTableMatch`, ported from `scene/widgets/genui.flecs`).

use crate::app::chat::GenFeel;
use crate::look::{ShowAfter, Sweep};
use harness_native_flecs::prelude::*;
use harness_native_ui_input_api::{Action, Cursor, Hoverable, Pointer, Pressable, Tooltip};
use harness_native_ui_layout_api::{
    Align, AlignSelf, AlignmentGuide, Aspect, Background, Flex, FlexAxis, GridColumns, Justify, Opens, Overlay, Padding,
    ScrollState, Side, Size, SizeKind, Sizing,
};
use harness_native_ui_look_api::{Edge, Fill, HoverLook, Inks, Lift, PressLook, Shape, Stroke, TextStyle};
use harness_native_ui_motion_api::{Animate, FromEdge, Motion, Pose, Transition, TransitionKind};
use harness_native_ui_node_api::{Clip, Layer, Level, Placed, Windowed};
use harness_native_ui_text_api::{Icon, Surface, Text, TextEdit, TextRange, Vector};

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
    build_core_and_charts(w);
    build_controls(w);
    build_layout_and_floats(w);
    build_media_and_misc(w);
    build_questions(w);
}

fn build_core_and_charts(w: WorldRef<'_>) {
    let tone_ink = w.var::<Fill>("tone_ink");
    let tone_ink_muted = w.var::<Fill>("tone_ink_muted");
    let tone_ink_faint = w.var::<Fill>("tone_ink_faint");
    let tone_error = w.var::<Fill>("tone_error");
    let tone_accent = w.var::<Fill>("tone_accent");
    let tone_success = w.var::<Fill>("tone_success");
    let tone_warning = w.var::<Fill>("tone_warning");
    let tone_wash = w.var::<Fill>("tone_wash");
    let tone_success_wash = w.var::<Fill>("tone_success_wash");
    let tone_warning_wash = w.var::<Fill>("tone_warning_wash");
    let tone_error_wash = w.var::<Fill>("tone_error_wash");
    let tone_clear = w.var::<Fill>("tone_clear");
    let tone_raised = w.var::<Fill>("tone_raised");
    let tone_card = w.var::<Fill>("tone_card");
    let tone_line_strong = w.var::<Fill>("tone_line_strong");

    let chat_block_half = tok(w, "chat_block_half");
    let gen_gap = tok(w, "gen_gap");
    let size_caption = tok(w, "size_caption");
    let chat_view_code_hang = tok(w, "chat_view_code_hang");
    let chat_view_code = tok(w, "chat_view_code");
    let chat_line_icon = tok(w, "chat_line_icon");
    let size_chat = tok(w, "size_chat");
    let line_chat = tok(w, "line_chat");
    let radius_control = tok(w, "radius_control");
    let radius_card = tok(w, "radius_card");
    let size_gen_stat = tok(w, "size_gen_stat");
    let line_gen_stat = tok(w, "line_gen_stat");
    let weight_label = tok_i32(w, "weight_label");

    let chat_ui = w
        .prefab("hn::ChatUi")
        .is_a(w.lookup("ui::Column"))
        .add(Hoverable::id())
        .set(Flex { axis: FlexAxis::Column, gap: 2.0, align: Align::Stretch, justify: Justify::Start, wrap: false })
        .set(Size { w: Sizing::GROW, h: Sizing::FIT })
        .set(Padding { l: 0.0, r: 0.0, t: chat_block_half, b: 10.0 });
    chat_ui
        .child("body")
        .is_a(w.lookup("ui::Column"))
        .set(Flex { axis: FlexAxis::Column, gap: gen_gap, align: Align::Start, justify: Justify::Start, wrap: false })
        .set(Size { w: Sizing::GROW, h: Sizing::FIT });
    chat_ui
        .child("note")
        .is_a(w.lookup("ui::Line"))
        .is_a(w.lookup("Faint"))
        .set(TextStyle { size: size_caption, line: 14.0, role: 0, bold: 0, ..TextStyle::default() });
    let code_at = chat_ui.child("code_at").is_a(w.lookup("ui::ZStack")).add(Overlay::id());
    let code_btn = code_at
        .child("code")
        .is_a(w.lookup("ui::IconButton"))
        .set(AlignmentGuide { dx: chat_view_code_hang, dy: 0.0 })
        .set(Size { w: Sizing::fixed(chat_view_code), h: Sizing::fixed(chat_view_code) })
        .set(Tooltip { text: ScriptString::from("Show code") });
    code_btn
        .child("icon")
        .is_a(w.lookup("ui::Symbol"))
        .set(Size { w: Sizing::fixed(chat_line_icon), h: Sizing::fixed(chat_line_icon) });

    let gen_tone = w.prefab("hn::GenTone");
    gen_tone.child("ink").set(tone_ink);
    gen_tone.child("muted").set(tone_ink_muted);
    gen_tone.child("strong").set(tone_ink);
    gen_tone.child("error").set(tone_error);
    gen_tone.child("accent").set(tone_accent);
    gen_tone.child("success").set(tone_success);
    gen_tone.child("warning").set(tone_warning);
    gen_tone.child("faint").set(tone_ink_faint);
    for (name, var) in [
        ("series1", "tone_series1"),
        ("series2", "tone_series2"),
        ("series3", "tone_series3"),
        ("series4", "tone_series4"),
        ("series5", "tone_series5"),
        ("series6", "tone_series6"),
        ("series7", "tone_series7"),
        ("series8", "tone_series8"),
    ] {
        gen_tone.child(name).set(w.var::<Fill>(var));
    }

    w.prefab("hn::GenColumn")
        .is_a(w.lookup("ui::Column"))
        .set(Flex { axis: FlexAxis::Column, gap: gen_gap, align: Align::Start, justify: Justify::Start, wrap: false })
        .set(Size { w: Sizing::GROW, h: Sizing::FIT });

    w.prefab("hn::GenRow")
        .is_a(w.lookup("ui::Row"))
        .set(Flex { axis: FlexAxis::Row, gap: gen_gap, align: Align::Start, justify: Justify::Start, wrap: false })
        .set(Size { w: Sizing::GROW, h: Sizing::FIT });

    w.prefab("hn::GenText")
        .is_a(w.lookup("ui::Words"))
        .set(tone_ink)
        .set(TextStyle { size: size_chat, line: line_chat, role: 0, bold: 0, ..TextStyle::default() });

    w.prefab("hn::GenMarkdown")
        .is_a(w.lookup("ui::Column"))
        .set(Flex { axis: FlexAxis::Column, gap: 0.0, align: Align::Stretch, justify: Justify::Start, wrap: false })
        .set(Size { w: Sizing::GROW, h: Sizing::FIT });

    w.prefab("hn::GenCode")
        .is_a(w.lookup("hn::ChatCode"))
        .set(Padding { l: 0.0, r: 0.0, t: 0.0, b: 0.0 });

    let gen_table = w
        .prefab("hn::GenTable")
        .is_a(w.lookup("hn::ChatGrid"))
        .set(Padding { l: 0.0, r: 0.0, t: 0.0, b: 0.0 });
    gen_table.child("guide").child("line").set(tone_clear);

    let gen_badge = w
        .prefab("hn::GenBadge")
        .is_a(w.lookup("ui::Row"))
        .set(tone_raised)
        .set(edge_of(tone_line_strong))
        .set(Shape { radius: radius_control, n: 4.0, border: 1.0, feather: 0.0 })
        .set(Flex { axis: FlexAxis::Row, gap: 0.0, align: Align::Center, justify: Justify::Center, wrap: false })
        .set(Size { w: Sizing::FIT, h: Sizing::FIT })
        .set(Padding { l: 7.0, r: 7.0, t: 1.0, b: 2.0 });
    gen_badge
        .child("text")
        .is_a(w.lookup("ui::Line"))
        .set(tone_ink)
        .set(TextStyle { size: size_caption, line: 15.0, role: 0, bold: 0, weight: weight_label, ..TextStyle::default() });

    let badge_tone = w.prefab("hn::GenBadgeTone");
    badge_tone.child("accent").set(tone_wash);
    badge_tone.child("success").set(tone_success_wash);
    badge_tone.child("warning").set(tone_warning_wash);
    badge_tone.child("error").set(tone_error_wash);

    let gen_stat = w
        .prefab("hn::GenStat")
        .is_a(w.lookup("ui::Column"))
        .set(Flex { axis: FlexAxis::Column, gap: 1.0, align: Align::Start, justify: Justify::Start, wrap: false })
        .set(Size { w: Sizing::FIT, h: Sizing::FIT })
        .set(Padding { l: 0.0, r: 12.0, t: 0.0, b: 0.0 });
    gen_stat
        .child("label")
        .is_a(w.lookup("ui::Line"))
        .set(tone_ink_muted)
        .set(TextStyle { size: size_caption, line: 14.0, role: 0, bold: 0, weight: weight_label, ..TextStyle::default() });
    gen_stat
        .child("value")
        .is_a(w.lookup("ui::Line"))
        .set(tone_ink)
        .set(TextStyle { size: size_gen_stat, line: line_gen_stat, role: 0, bold: 1, ..TextStyle::default() });
    gen_stat
        .child("note")
        .is_a(w.lookup("ui::Line"))
        .is_a(w.lookup("Faint"))
        .set(TextStyle { size: size_caption, line: 14.0, role: 0, bold: 0, ..TextStyle::default() });

    w.prefab("hn::GenCard")
        .is_a(w.lookup("ui::Column"))
        .set(tone_card)
        .set(Shape { radius: radius_card, n: 4.0, border: 0.0, feather: 0.0 })
        .set(Flex { axis: FlexAxis::Column, gap: gen_gap, align: Align::Start, justify: Justify::Start, wrap: false })
        .set(Size { w: Sizing::GROW, h: Sizing::FIT })
        .set(Padding { l: 16.0, r: 16.0, t: 14.0, b: 16.0 });

    w.prefab("hn::GenDivider").is_a(w.lookup("ui::Divider"));
    w.prefab("hn::GenSpacer").is_a(w.lookup("ui::Spacer"));

    w.prefab("hn::GenCanvas")
        .is_a(w.lookup("ui::Node"))
        .add(Clip::id())
        .set(Size { w: Sizing::GROW, h: Sizing::fixed(160.0) });

    w.prefab("hn::GenShape")
        .is_a(w.lookup("ui::Node"))
        .add(Overlay::id())
        .set(Vector { d: ScriptString::default(), ..Vector::default() });

    w.prefab("hn::GenShapeBack")
        .is_a(w.lookup("ui::Node"))
        .add(Background::id())
        .set(Vector { d: ScriptString::default(), ..Vector::default() });

    w.prefab("hn::GenChart")
        .is_a(w.lookup("ui::Column"))
        .set(Flex { axis: FlexAxis::Column, gap: 8.0, align: Align::Stretch, justify: Justify::Start, wrap: false })
        .set(Size { w: Sizing::GROW, h: Sizing::FIT });

    let plot = w
        .prefab("hn::GenChartPlot")
        .is_a(w.lookup("ui::Row"))
        .set(Flex { axis: FlexAxis::Row, gap: 6.0, align: Align::Stretch, justify: Justify::Start, wrap: false })
        .set(Size { w: Sizing::GROW, h: Sizing::fixed(178.0) });
    plot.child("axis")
        .is_a(w.lookup("ui::Column"))
        .set(Flex { axis: FlexAxis::Column, gap: 0.0, align: Align::End, justify: Justify::SpaceBetween, wrap: false })
        .set(Size { w: Sizing::FIT, h: Sizing::GROW });
    let plot_body = plot
        .child("body")
        .is_a(w.lookup("ui::Column"))
        .set(Flex { axis: FlexAxis::Column, gap: 4.0, align: Align::Stretch, justify: Justify::Start, wrap: false })
        .set(Size { w: Sizing::GROW, h: Sizing::GROW });
    plot_body
        .child("area")
        .is_a(w.lookup("ui::Row"))
        .set(Flex { axis: FlexAxis::Row, gap: 2.0, align: Align::End, justify: Justify::Start, wrap: false })
        .set(Size { w: Sizing::GROW, h: Sizing::GROW })
        .set(Padding { l: 0.0, r: 0.0, t: 7.0, b: 7.0 });
    plot_body
        .child("labels")
        .is_a(w.lookup("ui::Row"))
        .set(Flex { axis: FlexAxis::Row, gap: 2.0, align: Align::Center, justify: Justify::Start, wrap: false })
        .set(Size { w: Sizing::GROW, h: Sizing::fixed(14.0) });

    w.prefab("hn::GenChartTick")
        .is_a(w.lookup("ui::Line"))
        .set(tone_ink_muted)
        .set(TextStyle { size: size_caption, line: 14.0, role: 10, bold: 0, ..TextStyle::default() });

    w.prefab("hn::GenChartBar")
        .is_a(w.lookup("ui::Node"))
        .add(Hoverable::id())
        .set(tone_accent)
        .set(Shape { radius: 2.0, n: 4.0, border: 0.0, feather: 0.0 })
        .set(Size {
            w: Sizing::GROW,
            h: Sizing { kind: SizeKind::Percent, value: 0.0, min: 0.0, max: 0.0 },
        });

    w.prefab("hn::GenChartGroup")
        .is_a(w.lookup("ui::Row"))
        .add(Hoverable::id())
        .set(Flex { axis: FlexAxis::Row, gap: 1.0, align: Align::End, justify: Justify::Start, wrap: false })
        .set(Size {
            w: Sizing::GROW,
            h: Sizing { kind: SizeKind::Percent, value: 1.0, min: 0.0, max: 0.0 },
        });

    w.prefab("hn::GenChartStack")
        .is_a(w.lookup("ui::Column"))
        .add(Hoverable::id())
        .set(Flex { axis: FlexAxis::Column, gap: 1.0, align: Align::Stretch, justify: Justify::End, wrap: false })
        .set(Size {
            w: Sizing::GROW,
            h: Sizing { kind: SizeKind::Percent, value: 0.0, min: 0.0, max: 0.0 },
        });

    w.prefab("hn::GenChartHit")
        .is_a(w.lookup("ui::Node"))
        .add(Hoverable::id())
        .set(Size { w: Sizing::GROW, h: Sizing::GROW });

    let chart_label = w
        .prefab("hn::GenChartLabel")
        .is_a(w.lookup("ui::Row"))
        .set(Flex { axis: FlexAxis::Row, gap: 0.0, align: Align::Center, justify: Justify::Center, wrap: false })
        .set(Size { w: Sizing::GROW, h: Sizing::GROW });
    chart_label
        .child("text")
        .is_a(w.lookup("ui::Line"))
        .set(tone_ink_muted)
        .set(TextStyle { size: size_caption, line: 14.0, role: 0, bold: 0, ..TextStyle::default() });

    let chart_legend = w
        .prefab("hn::GenChartLegend")
        .is_a(w.lookup("ui::Row"))
        .set(Flex { axis: FlexAxis::Row, gap: 12.0, align: Align::Center, justify: Justify::Start, wrap: true })
        .set(Size { w: Sizing::GROW, h: Sizing::FIT });

    let chart_key = w
        .prefab("hn::GenChartKey")
        .is_a(w.lookup("ui::Row"))
        .set(Flex { axis: FlexAxis::Row, gap: 6.0, align: Align::Center, justify: Justify::Start, wrap: false })
        .set(Size { w: Sizing::FIT, h: Sizing::FIT });
    chart_key
        .child("swatch")
        .is_a(w.lookup("ui::Node"))
        .set(tone_accent)
        .set(Shape { radius: 2.0, n: 4.0, border: 0.0, feather: 0.0 })
        .set(Size { w: Sizing::fixed(9.0), h: Sizing::fixed(9.0) });
    chart_key
        .child("label")
        .is_a(w.lookup("ui::Line"))
        .set(tone_ink)
        .set(TextStyle { size: size_caption, line: 16.0, role: 0, bold: 0, ..TextStyle::default() });
    chart_key
        .child("value")
        .is_a(w.lookup("ui::Line"))
        .set(tone_ink_muted)
        .set(TextStyle { size: size_caption, line: 16.0, role: 10, bold: 0, ..TextStyle::default() });

    let chart_pie = w
        .prefab("hn::GenChartPie")
        .is_a(w.lookup("ui::Row"))
        .set(Flex { axis: FlexAxis::Row, gap: 20.0, align: Align::Center, justify: Justify::Start, wrap: false })
        .set(Size { w: Sizing::GROW, h: Sizing::FIT });
    chart_pie
        .child("disc")
        .is_a(w.lookup("ui::Node"))
        .set(Size { w: Sizing::fixed(140.0), h: Sizing::fixed(140.0) });
    chart_pie
        .child("legend")
        .is_a(w.lookup("ui::Column"))
        .set(Flex { axis: FlexAxis::Column, gap: 5.0, align: Align::Start, justify: Justify::Start, wrap: false })
        .set(Size { w: Sizing::FIT, h: Sizing::FIT });

    let chart_segments = w
        .prefab("hn::GenChartSegments")
        .is_a(w.lookup("ui::Column"))
        .set(Flex { axis: FlexAxis::Column, gap: 10.0, align: Align::Stretch, justify: Justify::Start, wrap: false })
        .set(Size { w: Sizing::GROW, h: Sizing::FIT });
    chart_segments
        .child("bar")
        .is_a(w.lookup("ui::Row"))
        .set(Flex { axis: FlexAxis::Row, gap: 2.0, align: Align::Stretch, justify: Justify::Start, wrap: false })
        .set(Size { w: Sizing::GROW, h: Sizing::fixed(18.0) });
    chart_segments.child("legend").is_a(chart_legend);

    w.prefab("hn::GenSegment")
        .is_a(w.lookup("ui::Node"))
        .set(tone_accent)
        .set(Shape { radius: 4.0, n: 4.0, border: 0.0, feather: 0.0 })
        .set(Size {
            w: Sizing { kind: SizeKind::Grow, value: 1.0, min: 3.0, max: 0.0 },
            h: Sizing::GROW,
        });

    let chart_center = w
        .prefab("hn::GenChartCenter")
        .is_a(w.lookup("ui::Column"))
        .add(Overlay::id())
        .set(Flex { axis: FlexAxis::Column, gap: 0.0, align: Align::Center, justify: Justify::Center, wrap: false });
    chart_center
        .child("value")
        .is_a(w.lookup("ui::Line"))
        .set(tone_ink)
        .set(TextStyle { size: size_gen_stat, line: line_gen_stat, role: 10, bold: 1, ..TextStyle::default() });
    chart_center
        .child("caption")
        .is_a(w.lookup("ui::Line"))
        .set(tone_ink_muted)
        .set(TextStyle { size: size_caption, line: 14.0, role: 0, bold: 0, ..TextStyle::default() });
}

fn build_controls(w: WorldRef<'_>) {
    let tone_card = w.var::<Fill>("tone_card");
    let tone_raised = w.var::<Fill>("tone_raised");
    let tone_well = w.var::<Fill>("tone_well");
    let tone_clear = w.var::<Fill>("tone_clear");
    let tone_hover = w.var::<Fill>("tone_hover");
    let tone_press = w.var::<Fill>("tone_press");
    let tone_line = w.var::<Fill>("tone_line");
    let tone_line_strong = w.var::<Fill>("tone_line_strong");
    let tone_ink = w.var::<Fill>("tone_ink");
    let tone_ink_strong = w.var::<Fill>("tone_ink_strong");
    let tone_ink_muted = w.var::<Fill>("tone_ink_muted");
    let tone_ink_faint = w.var::<Fill>("tone_ink_faint");
    let tone_accent = w.var::<Fill>("tone_accent");
    let tone_on_accent = w.var::<Fill>("tone_on_accent");
    let tone_error = w.var::<Fill>("tone_error");
    let tone_error_wash = w.var::<Fill>("tone_error_wash");
    let tone_success = w.var::<Fill>("tone_success");
    let tone_success_wash = w.var::<Fill>("tone_success_wash");
    let tone_warning = w.var::<Fill>("tone_warning");
    let tone_warning_wash = w.var::<Fill>("tone_warning_wash");
    let tone_knob = w.var::<Fill>("tone_knob");

    let gen_inert_fade = tok(w, "gen_inert_fade");
    let size_caption = tok(w, "size_caption");
    let radius_control = tok(w, "radius_control");
    let gen_control_h = tok(w, "gen_control_h");
    let size_gen_control = tok(w, "size_gen_control");
    let gen_switch_w = tok(w, "gen_switch_w");
    let gen_switch_h = tok(w, "gen_switch_h");
    let gen_switch_knob = tok(w, "gen_switch_knob");
    let gen_box = tok(w, "gen_box");
    let gen_dot = tok(w, "gen_dot");
    let gen_field_w = tok(w, "gen_field_w");
    let gen_rail = tok(w, "gen_rail");
    let gen_slider_knob = tok(w, "gen_slider_knob");
    let gen_option_h = tok(w, "gen_option_h");
    let weight_label = tok_i32(w, "weight_label");

    w.prefab("hn::GenInert")
        .set(Pose { dx: 0.0, dy: 0.0, shrink: 0.0, fade: gen_inert_fade, cut: 0.0 });

    w.prefab("hn::GenLabel")
        .is_a(w.lookup("ui::Line"))
        .set(tone_ink_muted)
        .set(TextStyle { size: size_caption, line: 15.0, role: 0, bold: 0, weight: weight_label, ..TextStyle::default() });

    let btn = w
        .prefab("hn::GenButton")
        .is_a(w.lookup("ui::Row"))
        .set(tone_card)
        .set(Shape { radius: radius_control, n: 4.0, border: 0.0, feather: 0.0 })
        .set(hover_of(tone_hover, 0.0, -1.0))
        .set(press_of(tone_press))
        .set(Cursor { shape: Pointer::Arrow })
        .set(Flex { axis: FlexAxis::Row, gap: 6.0, align: Align::Center, justify: Justify::Center, wrap: false })
        .set(Size {
            w: Sizing { kind: SizeKind::Fit, value: 0.0, min: 56.0, max: 0.0 },
            h: Sizing::fixed(gen_control_h),
        })
        .set(Padding { l: 12.0, r: 12.0, t: 0.0, b: 0.0 });
    btn.child("label")
        .is_a(w.lookup("ui::Line"))
        .set(tone_ink)
        .set(TextStyle { size: size_gen_control, line: 16.0, role: 0, bold: 0, weight: 500, ..TextStyle::default() });

    for (name, plate, ink) in [
        ("hn::GenButtonAccent", tone_accent, tone_on_accent),
        ("hn::GenButtonError", tone_error_wash, tone_error),
        ("hn::GenButtonSuccess", tone_success_wash, tone_success),
        ("hn::GenButtonWarning", tone_warning_wash, tone_warning),
    ] {
        let p = w.prefab(name).is_a(btn).set(plate);
        p.child("label").is_a(w.lookup("ui::Line")).set(ink);
    }
    let btn_muted = w
        .prefab("hn::GenButtonMuted")
        .is_a(btn)
        .set(tone_clear)
        .set(Padding { l: 8.0, r: 8.0, t: 0.0, b: 0.0 });
    btn_muted.child("label").is_a(w.lookup("ui::Line")).set(tone_ink_muted);

    let toggle = w
        .prefab("hn::GenToggle")
        .is_a(w.lookup("ui::Row"))
        .set(Cursor { shape: Pointer::Arrow })
        .set(Flex { axis: FlexAxis::Row, gap: 8.0, align: Align::Start, justify: Justify::Start, wrap: false })
        .set(Size {
            w: Sizing::FIT,
            h: Sizing { kind: SizeKind::Fit, value: 0.0, min: 22.0, max: 0.0 },
        });
    let toggle_track = toggle
        .child("track")
        .is_a(w.lookup("ui::Row"))
        .set(tone_line_strong)
        .set(Shape { radius: 9.0, n: 2.0, border: 0.0, feather: 0.0 })
        .set(Flex { axis: FlexAxis::Row, gap: 0.0, align: Align::Center, justify: Justify::Start, wrap: false })
        .set(Size { w: Sizing::fixed(gen_switch_w), h: Sizing::fixed(gen_switch_h) })
        .set(Padding { l: 2.0, r: 2.0, t: 2.0, b: 2.0 });
    toggle_track
        .child("knob")
        .is_a(w.lookup("ui::Node"))
        .set(tone_knob)
        .set(Shape { radius: 7.0, n: 2.0, border: 0.0, feather: 0.0 })
        .set(Lift { blur: 2.0, alpha: 0.25, dy: 0.5 })
        .set(Size { w: Sizing::fixed(gen_switch_knob), h: Sizing::fixed(gen_switch_knob) });
    toggle
        .child("label")
        .is_a(w.lookup("ui::Words"))
        .set(tone_ink)
        .set(TextStyle { size: size_gen_control, line: 18.0, role: 0, bold: 0, ..TextStyle::default() });

    let toggle_on = w.prefab("hn::GenToggleOn").is_a(toggle);
    toggle_on
        .child("track")
        .is_a(w.lookup("ui::Row"))
        .set(tone_accent)
        .set(Flex { axis: FlexAxis::Row, gap: 0.0, align: Align::Center, justify: Justify::End, wrap: false });

    let checkbox = w
        .prefab("hn::GenCheckbox")
        .is_a(w.lookup("ui::Row"))
        .set(Cursor { shape: Pointer::Arrow })
        .set(Flex { axis: FlexAxis::Row, gap: 8.0, align: Align::Start, justify: Justify::Start, wrap: false })
        .set(Size {
            w: Sizing::FIT,
            h: Sizing { kind: SizeKind::Fit, value: 0.0, min: 22.0, max: 0.0 },
        });
    let cb_box = checkbox
        .child("box")
        .is_a(w.lookup("ui::Row"))
        .set(tone_well)
        .set(edge_of(tone_line))
        .set(Shape { radius: 4.0, n: 4.0, border: 1.0, feather: 0.0 })
        .set(Flex { axis: FlexAxis::Row, gap: 0.0, align: Align::Center, justify: Justify::Center, wrap: false })
        .set(Size { w: Sizing::fixed(gen_box), h: Sizing::fixed(gen_box) });
    cb_box
        .child("tick")
        .is_a(w.lookup("ui::Symbol"))
        .set(tone_clear)
        .set(Size { w: Sizing::fixed(12.0), h: Sizing::fixed(12.0) });
    checkbox
        .child("label")
        .is_a(w.lookup("ui::Words"))
        .set(tone_ink)
        .set(TextStyle { size: size_gen_control, line: 18.0, role: 0, bold: 0, ..TextStyle::default() });

    let checkbox_on = w.prefab("hn::GenCheckboxOn").is_a(checkbox);
    let cbo_box = checkbox_on
        .child("box")
        .is_a(w.lookup("ui::Row"))
        .set(tone_accent)
        .set(edge_of(tone_accent));
    cbo_box.child("tick").is_a(w.lookup("ui::Symbol")).set(tone_on_accent);

    w.prefab("hn::GenRadio")
        .is_a(w.lookup("ui::Column"))
        .set(Flex { axis: FlexAxis::Column, gap: 6.0, align: Align::Start, justify: Justify::Start, wrap: false })
        .set(Size { w: Sizing::FIT, h: Sizing::FIT });

    w.prefab("hn::GenRadioRow")
        .is_a(w.lookup("ui::Row"))
        .set(Flex { axis: FlexAxis::Row, gap: 16.0, align: Align::Center, justify: Justify::Start, wrap: true })
        .set(Size { w: Sizing::FIT, h: Sizing::FIT });

    let radio_item = w
        .prefab("hn::GenRadioItem")
        .is_a(w.lookup("ui::Row"))
        .set(Cursor { shape: Pointer::Arrow })
        .set(Flex { axis: FlexAxis::Row, gap: 8.0, align: Align::Center, justify: Justify::Start, wrap: false })
        .set(Size {
            w: Sizing::FIT,
            h: Sizing { kind: SizeKind::Fit, value: 0.0, min: 20.0, max: 0.0 },
        });
    let ri_dot = radio_item
        .child("dot")
        .is_a(w.lookup("ui::Row"))
        .set(tone_well)
        .set(edge_of(tone_line))
        .set(Shape { radius: 8.0, n: 2.0, border: 1.0, feather: 0.0 })
        .set(Flex { axis: FlexAxis::Row, gap: 0.0, align: Align::Center, justify: Justify::Center, wrap: false })
        .set(Size { w: Sizing::fixed(gen_box), h: Sizing::fixed(gen_box) });
    ri_dot
        .child("mark")
        .is_a(w.lookup("ui::Node"))
        .set(tone_clear)
        .set(Shape { radius: 3.0, n: 2.0, border: 0.0, feather: 0.0 })
        .set(Size { w: Sizing::fixed(gen_dot), h: Sizing::fixed(gen_dot) });
    radio_item
        .child("label")
        .is_a(w.lookup("ui::Line"))
        .set(tone_ink)
        .set(TextStyle { size: size_gen_control, line: 18.0, role: 0, bold: 0, ..TextStyle::default() });

    let radio_item_on = w.prefab("hn::GenRadioItemOn").is_a(radio_item);
    let rio_dot = radio_item_on
        .child("dot")
        .is_a(w.lookup("ui::Row"))
        .set(tone_accent)
        .set(edge_of(tone_accent));
    rio_dot.child("mark").is_a(w.lookup("ui::Node")).set(tone_on_accent);

    w.prefab("hn::GenChoice")
        .is_a(w.lookup("ui::Row"))
        .set(tone_card)
        .set(Shape { radius: 7.0, n: 4.0, border: 0.0, feather: 0.0 })
        .set(Flex { axis: FlexAxis::Row, gap: 2.0, align: Align::Center, justify: Justify::Start, wrap: true })
        .set(Size {
            w: Sizing::FIT,
            h: Sizing { kind: SizeKind::Fit, value: 0.0, min: gen_control_h, max: 0.0 },
        })
        .set(Padding { l: 2.0, r: 2.0, t: 2.0, b: 2.0 });

    let choice_item = w
        .prefab("hn::GenChoiceItem")
        .is_a(w.lookup("ui::Row"))
        .set(tone_clear)
        .set(Shape { radius: 5.0, n: 4.0, border: 0.0, feather: 0.0 })
        .set(hover_of(tone_hover, 0.0, -1.0))
        .set(Cursor { shape: Pointer::Arrow })
        .set(Flex { axis: FlexAxis::Row, gap: 0.0, align: Align::Center, justify: Justify::Center, wrap: false })
        .set(Size {
            w: Sizing { kind: SizeKind::Fit, value: 0.0, min: 40.0, max: 0.0 },
            h: Sizing { kind: SizeKind::Fit, value: 0.0, min: gen_control_h - 4.0, max: 0.0 },
        })
        .set(Padding { l: 11.0, r: 11.0, t: 4.0, b: 4.0 });
    choice_item
        .child("label")
        .is_a(w.lookup("ui::Words"))
        .set(tone_ink_muted)
        .set(TextStyle { size: size_gen_control, line: 16.0, role: 0, bold: 0, weight: 500, ..TextStyle::default() });

    let choice_item_on = w
        .prefab("hn::GenChoiceItemOn")
        .is_a(choice_item)
        .set(tone_raised)
        .set(Edge { dark: tone_clear.dark, light: tone_line.light })
        .set(Shape { radius: 5.0, n: 4.0, border: 0.5, feather: 0.0 })
        .set(Lift { blur: 2.0, alpha: 0.14, dy: 0.5 });
    choice_item_on.child("label").is_a(w.lookup("ui::Words")).set(tone_ink);

    let labelled = w
        .prefab("hn::GenLabelled")
        .is_a(w.lookup("ui::Column"))
        .set(Flex { axis: FlexAxis::Column, gap: 4.0, align: Align::Stretch, justify: Justify::Start, wrap: false })
        .set(Size {
            w: Sizing { kind: SizeKind::Grow, value: 1.0, min: 0.0, max: gen_field_w },
            h: Sizing::FIT,
        });

    w.prefab("hn::GenSlider").is_a(labelled);
    let slider_body = w
        .prefab("hn::GenSliderBody")
        .is_a(w.lookup("ui::Row"))
        .set(Flex { axis: FlexAxis::Row, gap: 10.0, align: Align::Center, justify: Justify::Start, wrap: false })
        .set(Size { w: Sizing::GROW, h: Sizing::fixed(20.0) });
    let sb_rail = slider_body
        .child("rail")
        .is_a(w.lookup("ui::Row"))
        .set(Cursor { shape: Pointer::Arrow })
        .set(Flex { axis: FlexAxis::Row, gap: 0.0, align: Align::Center, justify: Justify::Start, wrap: false })
        .set(Size { w: Sizing::GROW, h: Sizing::fixed(20.0) });
    sb_rail
        .child("fill")
        .is_a(w.lookup("ui::Node"))
        .set(tone_accent)
        .set(Shape { radius: 2.0, n: 2.0, border: 0.0, feather: 0.0 })
        .set(Size {
            w: Sizing { kind: SizeKind::Grow, value: 0.5, min: 0.0, max: 0.0 },
            h: Sizing::fixed(gen_rail),
        });
    sb_rail
        .child("knob")
        .is_a(w.lookup("ui::Node"))
        .set(tone_knob)
        .set(edge_of(tone_line_strong))
        .set(Shape { radius: 8.0, n: 2.0, border: 0.5, feather: 0.0 })
        .set(Lift { blur: 2.0, alpha: 0.25, dy: 0.5 })
        .set(Size { w: Sizing::fixed(gen_slider_knob), h: Sizing::fixed(gen_slider_knob) });
    sb_rail
        .child("rest")
        .is_a(w.lookup("ui::Node"))
        .set(tone_line_strong)
        .set(Shape { radius: 2.0, n: 2.0, border: 0.0, feather: 0.0 })
        .set(Size {
            w: Sizing { kind: SizeKind::Grow, value: 0.5, min: 0.0, max: 0.0 },
            h: Sizing::fixed(gen_rail),
        });
    slider_body
        .child("value")
        .is_a(w.lookup("ui::Line"))
        .set(tone_ink)
        .set(TextStyle { size: size_gen_control, line: 16.0, role: 10, bold: 0, ..TextStyle::default() })
        .set(Size {
            w: Sizing { kind: SizeKind::Fit, value: 0.0, min: 28.0, max: 0.0 },
            h: Sizing::FIT,
        });

    let edit_idle = TextEdit {
        caret: 0,
        anchor: 0,
        mark_lo: 0,
        mark_hi: 0,
        focused: false,
        caret_dark: tone_ink_strong.dark,
        caret_light: tone_ink_strong.light,
        ..TextEdit::default()
    };

    w.prefab("hn::GenInput").is_a(labelled);
    let input_box = w
        .prefab("hn::GenInputBox")
        .is_a(w.lookup("ui::Row"))
        .add(Clip::id())
        .set(Cursor { shape: Pointer::Text })
        .set(tone_well)
        .set(edge_of(tone_line))
        .set(Shape { radius: radius_control, n: 4.0, border: 1.0, feather: 0.0 })
        .set(Flex { axis: FlexAxis::Row, gap: 0.0, align: Align::Center, justify: Justify::Start, wrap: false })
        .set(Size { w: Sizing::GROW, h: Sizing::fixed(gen_control_h) })
        .set(Padding { l: 9.0, r: 9.0, t: 0.0, b: 0.0 });
    input_box
        .child("text")
        .is_a(w.lookup("ui::Line"))
        .set(tone_ink)
        .set(TextStyle { size: size_gen_control, line: 18.0, role: 0, bold: 0, ..TextStyle::default() })
        .set(edit_idle);
    input_box
        .child("hint")
        .is_a(w.lookup("ui::Line"))
        .set(tone_ink_faint)
        .set(TextStyle { size: size_gen_control, line: 18.0, role: 0, bold: 0, ..TextStyle::default() });

    w.prefab("hn::GenTextArea")
        .is_a(labelled)
        .set(Size {
            w: Sizing { kind: SizeKind::Grow, value: 1.0, min: 0.0, max: 520.0 },
            h: Sizing::FIT,
        });
    let textarea_box = w
        .prefab("hn::GenTextAreaBox")
        .is_a(w.lookup("ui::Column"))
        .add(Clip::id())
        .set(Cursor { shape: Pointer::Text })
        .set(tone_well)
        .set(edge_of(tone_line))
        .set(Shape { radius: radius_control, n: 4.0, border: 1.0, feather: 0.0 })
        .set(Flex { axis: FlexAxis::Column, gap: 0.0, align: Align::Stretch, justify: Justify::Start, wrap: false })
        .set(Size {
            w: Sizing::GROW,
            h: Sizing { kind: SizeKind::Fit, value: 0.0, min: 64.0, max: 0.0 },
        })
        .set(Padding { l: 9.0, r: 9.0, t: 6.0, b: 6.0 });
    textarea_box
        .child("text")
        .is_a(w.lookup("ui::Words"))
        .set(tone_ink)
        .set(TextStyle { size: size_gen_control, line: 19.0, role: 0, bold: 0, ..TextStyle::default() })
        .set(edit_idle);
    textarea_box
        .child("hint")
        .is_a(w.lookup("ui::Words"))
        .add(Overlay::id())
        .set(tone_ink_faint)
        .set(Pose { dx: 9.0, dy: 6.0, shrink: 0.0, fade: 0.0, cut: 0.0 })
        .set(TextStyle { size: size_gen_control, line: 19.0, role: 0, bold: 0, ..TextStyle::default() });

    let gen_step = w
        .prefab("hn::GenStep")
        .is_a(w.lookup("ui::Row"))
        .set(tone_clear)
        .set(Shape { radius: radius_control, n: 4.0, border: 0.0, feather: 0.0 })
        .set(hover_of(tone_hover, 0.0, -1.0))
        .set(press_of(tone_press))
        .set(Cursor { shape: Pointer::Arrow })
        .set(Flex { axis: FlexAxis::Row, gap: 0.0, align: Align::Center, justify: Justify::Center, wrap: false })
        .set(Size { w: Sizing::fixed(28.0), h: Sizing::GROW });
    gen_step
        .child("sign")
        .is_a(w.lookup("ui::Line"))
        .set(tone_ink)
        .set(TextStyle { size: 15.0, line: 18.0, role: 0, bold: 0, ..TextStyle::default() });

    w.prefab("hn::GenNumberField")
        .is_a(labelled)
        .set(Flex { axis: FlexAxis::Column, gap: 4.0, align: Align::Start, justify: Justify::Start, wrap: false })
        .set(Size { w: Sizing::FIT, h: Sizing::FIT });
    let num_body = w
        .prefab("hn::GenNumberBody")
        .is_a(w.lookup("ui::Row"))
        .set(tone_well)
        .set(edge_of(tone_line))
        .set(Shape { radius: radius_control, n: 4.0, border: 1.0, feather: 0.0 })
        .set(Flex { axis: FlexAxis::Row, gap: 0.0, align: Align::Stretch, justify: Justify::Start, wrap: false })
        .set(Size { w: Sizing::FIT, h: Sizing::fixed(gen_control_h) });
    num_body.child("minus").is_a(gen_step);
    let nb_box = num_body
        .child("box")
        .is_a(w.lookup("ui::Row"))
        .add(Clip::id())
        .set(Cursor { shape: Pointer::Text })
        .set(Flex { axis: FlexAxis::Row, gap: 0.0, align: Align::Center, justify: Justify::Center, wrap: false })
        .set(Size { w: Sizing::fixed(72.0), h: Sizing::GROW })
        .set(Padding { l: 6.0, r: 6.0, t: 0.0, b: 0.0 });
    nb_box
        .child("text")
        .is_a(w.lookup("ui::Line"))
        .set(tone_ink)
        .set(TextStyle { size: size_gen_control, line: 18.0, role: 10, bold: 0, ..TextStyle::default() })
        .set(edit_idle);
    nb_box
        .child("hint")
        .is_a(w.lookup("ui::Line"))
        .set(tone_ink_faint)
        .set(TextStyle { size: size_gen_control, line: 18.0, role: 0, bold: 0, ..TextStyle::default() });
    num_body.child("plus").is_a(gen_step);

    w.prefab("hn::GenSelect")
        .is_a(labelled)
        .set(Flex { axis: FlexAxis::Column, gap: 4.0, align: Align::Start, justify: Justify::Start, wrap: false })
        .set(Size { w: Sizing::FIT, h: Sizing::FIT });
    let select_btn = w
        .prefab("hn::GenSelectButton")
        .is_a(w.lookup("ui::Row"))
        .set(tone_well)
        .set(edge_of(tone_line))
        .set(Shape { radius: radius_control, n: 4.0, border: 1.0, feather: 0.0 })
        .set(hover_of(tone_hover, 0.0, -1.0))
        .set(press_of(tone_press))
        .set(Cursor { shape: Pointer::Arrow })
        .set(Flex { axis: FlexAxis::Row, gap: 8.0, align: Align::Center, justify: Justify::Start, wrap: false })
        .set(Size {
            w: Sizing { kind: SizeKind::Fit, value: 0.0, min: 160.0, max: gen_field_w },
            h: Sizing::fixed(gen_control_h),
        })
        .set(Padding { l: 9.0, r: 7.0, t: 0.0, b: 0.0 });
    select_btn
        .child("text")
        .is_a(w.lookup("ui::Lead"))
        .set(tone_ink)
        .set(Size { w: Sizing::GROW, h: Sizing::FIT })
        .set(TextStyle { size: size_gen_control, line: 18.0, role: 0, bold: 0, ..TextStyle::default() });
    select_btn
        .child("chevron")
        .is_a(w.lookup("ui::Symbol"))
        .set(tone_ink_muted)
        .set(Size { w: Sizing::fixed(12.0), h: Sizing::fixed(12.0) });

    w.prefab("hn::GenSelectMenu")
        .is_a(w.lookup("ui::Column"))
        .set(tone_well)
        .set(edge_of(tone_line))
        .set(Shape { radius: 8.0, n: 4.0, border: 1.0, feather: 0.0 })
        .set(Lift { blur: 10.0, alpha: 0.18, dy: 3.0 })
        .set(Flex { axis: FlexAxis::Column, gap: 0.0, align: Align::Stretch, justify: Justify::Start, wrap: false })
        .set(Size {
            w: Sizing { kind: SizeKind::Fit, value: 0.0, min: 160.0, max: gen_field_w },
            h: Sizing::FIT,
        })
        .set(Padding { l: 4.0, r: 4.0, t: 4.0, b: 4.0 });

    let select_opt = w
        .prefab("hn::GenSelectOption")
        .is_a(w.lookup("ui::Row"))
        .set(tone_clear)
        .set(Shape { radius: 5.0, n: 4.0, border: 0.0, feather: 0.0 })
        .set(hover_of(tone_hover, 0.0, -1.0))
        .set(press_of(tone_press))
        .set(Cursor { shape: Pointer::Arrow })
        .set(Flex { axis: FlexAxis::Row, gap: 6.0, align: Align::Center, justify: Justify::Start, wrap: false })
        .set(Size { w: Sizing::GROW, h: Sizing::fixed(gen_option_h) })
        .set(Padding { l: 6.0, r: 10.0, t: 0.0, b: 0.0 });
    select_opt
        .child("mark")
        .is_a(w.lookup("ui::Symbol"))
        .set(tone_clear)
        .set(Size { w: Sizing::fixed(12.0), h: Sizing::fixed(12.0) });
    select_opt
        .child("label")
        .is_a(w.lookup("ui::Lead"))
        .set(tone_ink)
        .set(TextStyle { size: size_gen_control, line: 18.0, role: 0, bold: 0, ..TextStyle::default() });

    let select_opt_on = w.prefab("hn::GenSelectOptionOn").is_a(select_opt);
    select_opt_on.child("mark").is_a(w.lookup("ui::Symbol")).set(tone_accent);
}

fn build_layout_and_floats(w: WorldRef<'_>) {
    let tone_clear = w.var::<Fill>("tone_clear");
    let tone_hover = w.var::<Fill>("tone_hover");
    let tone_press = w.var::<Fill>("tone_press");
    let tone_line = w.var::<Fill>("tone_line");
    let tone_line_strong = w.var::<Fill>("tone_line_strong");
    let tone_raised = w.var::<Fill>("tone_raised");
    let tone_scrim = w.var::<Fill>("tone_scrim");
    let tone_ink = w.var::<Fill>("tone_ink");
    let tone_ink_muted = w.var::<Fill>("tone_ink_muted");
    let tone_accent = w.var::<Fill>("tone_accent");
    let tone_error = w.var::<Fill>("tone_error");

    let gen_gap = tok(w, "gen_gap");
    let gen_split_hit = tok(w, "gen_split_hit");
    let gen_split_h = tok(w, "gen_split_h");
    let radius_control = tok(w, "radius_control");
    let gen_tab_h = tok(w, "gen_tab_h");
    let size_gen_control = tok(w, "size_gen_control");
    let size_gen_small = tok(w, "size_gen_small");
    let size_gen_title = tok(w, "size_gen_title");
    let gen_float_gap = tok(w, "gen_float_gap");
    let gen_float_w = tok(w, "gen_float_w");
    let gen_menu_w = tok(w, "gen_menu_w");
    let gen_control_h = tok(w, "gen_control_h");
    let gen_dialog_w = tok(w, "gen_dialog_w");
    let gen_toast_w = tok(w, "gen_toast_w");
    let weight_label = tok_i32(w, "weight_label");

    w.prefab("hn::GenGrid")
        .is_a(w.lookup("ui::Column"))
        .set(Flex { axis: FlexAxis::Column, gap: 12.0, align: Align::Stretch, justify: Justify::Start, wrap: false })
        .set(Size { w: Sizing::GROW, h: Sizing::FIT });

    w.prefab("hn::GenGridRow")
        .is_a(w.lookup("ui::Row"))
        .set(Flex { axis: FlexAxis::Row, gap: 12.0, align: Align::Stretch, justify: Justify::Start, wrap: false })
        .set(Size { w: Sizing::GROW, h: Sizing::FIT });

    w.prefab("hn::GenGridCell")
        .is_a(w.lookup("ui::Column"))
        .set(Flex { axis: FlexAxis::Column, gap: 0.0, align: Align::Stretch, justify: Justify::Start, wrap: false })
        .set(Size { w: Sizing::GROW, h: Sizing::FIT });

    w.prefab("hn::GenGridFit")
        .is_a(w.lookup("ui::AdaptiveGrid"))
        .set(GridColumns { min: 120.0, max: 0.0 })
        .set(Flex { axis: FlexAxis::Column, gap: 12.0, align: Align::Stretch, justify: Justify::Start, wrap: false });

    w.prefab("hn::GenStack")
        .is_a(w.lookup("ui::ZStack"))
        .set(Flex { axis: FlexAxis::Z, gap: 0.0, align: Align::Center, justify: Justify::Center, wrap: false })
        .set(Size { w: Sizing::FIT, h: Sizing::FIT });

    w.prefab("hn::GenLayer")
        .is_a(w.lookup("ui::Column"))
        .set(AlignSelf { align: Align::Stretch })
        .set(Flex { axis: FlexAxis::Column, gap: 0.0, align: Align::Start, justify: Justify::Start, wrap: false });

    w.prefab("hn::GenWrap")
        .is_a(w.lookup("ui::Row"))
        .set(Flex { axis: FlexAxis::Row, gap: 8.0, align: Align::Center, justify: Justify::Start, wrap: true })
        .set(Size { w: Sizing::GROW, h: Sizing::FIT });

    w.prefab("hn::GenScroll")
        .is_a(w.lookup("ui::Scroll"))
        .add(Hoverable::id())
        .set(Flex { axis: FlexAxis::Column, gap: gen_gap, align: Align::Start, justify: Justify::Start, wrap: false })
        .set(Size { w: Sizing::GROW, h: Sizing::fixed(240.0) });

    w.prefab("hn::GenScrollAcross")
        .is_a(w.lookup("ui::Scroll"))
        .add(Hoverable::id())
        .set(Flex { axis: FlexAxis::Row, gap: gen_gap, align: Align::Start, justify: Justify::Start, wrap: false })
        .set(Size { w: Sizing::GROW, h: Sizing::fixed(240.0) });

    let split = w
        .prefab("hn::GenSplit")
        .is_a(w.lookup("ui::Row"))
        .set(Flex { axis: FlexAxis::Row, gap: 0.0, align: Align::Stretch, justify: Justify::Start, wrap: false })
        .set(Size { w: Sizing::GROW, h: Sizing::FIT });
    split
        .child("a")
        .is_a(w.lookup("ui::Column"))
        .set(Flex { axis: FlexAxis::Column, gap: gen_gap, align: Align::Stretch, justify: Justify::Start, wrap: false })
        .set(Size {
            w: Sizing { kind: SizeKind::Grow, value: 0.5, min: 0.0, max: 0.0 },
            h: Sizing::FIT,
        });
    let split_rule = split
        .child("rule")
        .is_a(w.lookup("ui::Row"))
        .set(tone_clear)
        .set(Shape { radius: 3.0, n: 4.0, border: 0.0, feather: 0.0 })
        .set(hover_of(tone_hover, 0.0, -1.0))
        .set(Cursor { shape: Pointer::ResizeLeftRight })
        .set(Flex { axis: FlexAxis::Row, gap: 0.0, align: Align::Stretch, justify: Justify::Center, wrap: false })
        .set(Size { w: Sizing::fixed(gen_split_hit), h: Sizing::GROW });
    split_rule
        .child("line")
        .is_a(w.lookup("ui::Node"))
        .set(tone_line)
        .set(Size { w: Sizing::fixed(1.0), h: Sizing::GROW });
    split
        .child("b")
        .is_a(w.lookup("ui::Column"))
        .set(Flex { axis: FlexAxis::Column, gap: gen_gap, align: Align::Stretch, justify: Justify::Start, wrap: false })
        .set(Size {
            w: Sizing { kind: SizeKind::Grow, value: 0.5, min: 0.0, max: 0.0 },
            h: Sizing::FIT,
        });

    let split_down = w
        .prefab("hn::GenSplitDown")
        .is_a(w.lookup("ui::Column"))
        .set(Flex { axis: FlexAxis::Column, gap: 0.0, align: Align::Stretch, justify: Justify::Start, wrap: false })
        .set(Size { w: Sizing::GROW, h: Sizing::fixed(gen_split_h) });
    split_down
        .child("a")
        .is_a(w.lookup("ui::Column"))
        .add(Clip::id())
        .set(Flex { axis: FlexAxis::Column, gap: gen_gap, align: Align::Stretch, justify: Justify::Start, wrap: false })
        .set(Size {
            w: Sizing::GROW,
            h: Sizing { kind: SizeKind::Grow, value: 0.5, min: 0.0, max: 0.0 },
        });
    let sd_rule = split_down
        .child("rule")
        .is_a(w.lookup("ui::Column"))
        .set(tone_clear)
        .set(Shape { radius: 3.0, n: 4.0, border: 0.0, feather: 0.0 })
        .set(hover_of(tone_hover, 0.0, -1.0))
        .set(Cursor { shape: Pointer::ResizeUpDown })
        .set(Flex { axis: FlexAxis::Column, gap: 0.0, align: Align::Stretch, justify: Justify::Center, wrap: false })
        .set(Size { w: Sizing::GROW, h: Sizing::fixed(gen_split_hit) });
    sd_rule
        .child("line")
        .is_a(w.lookup("ui::Node"))
        .set(tone_line)
        .set(Size { w: Sizing::GROW, h: Sizing::fixed(1.0) });
    split_down
        .child("b")
        .is_a(w.lookup("ui::Column"))
        .add(Clip::id())
        .set(Flex { axis: FlexAxis::Column, gap: gen_gap, align: Align::Stretch, justify: Justify::Start, wrap: false })
        .set(Size {
            w: Sizing::GROW,
            h: Sizing { kind: SizeKind::Grow, value: 0.5, min: 0.0, max: 0.0 },
        });

    let tabs = w
        .prefab("hn::GenTabs")
        .is_a(w.lookup("ui::Column"))
        .set(Flex { axis: FlexAxis::Column, gap: 12.0, align: Align::Stretch, justify: Justify::Start, wrap: false })
        .set(Size { w: Sizing::GROW, h: Sizing::FIT });
    let tabs_bar = tabs
        .child("bar")
        .is_a(w.lookup("ui::Column"))
        .set(Flex { axis: FlexAxis::Column, gap: 0.0, align: Align::Stretch, justify: Justify::Start, wrap: false })
        .set(Size { w: Sizing::GROW, h: Sizing::FIT });
    tabs_bar
        .child("tabs")
        .is_a(w.lookup("ui::Row"))
        .set(Flex { axis: FlexAxis::Row, gap: 2.0, align: Align::End, justify: Justify::Start, wrap: false })
        .set(Size { w: Sizing::GROW, h: Sizing::FIT });
    tabs_bar
        .child("rule")
        .is_a(w.lookup("ui::Node"))
        .set(tone_line)
        .set(Size { w: Sizing::GROW, h: Sizing::fixed(1.0) });
    tabs.child("body")
        .is_a(w.lookup("ui::Column"))
        .set(Flex { axis: FlexAxis::Column, gap: gen_gap, align: Align::Start, justify: Justify::Start, wrap: false })
        .set(Size { w: Sizing::GROW, h: Sizing::FIT });

    let tab = w
        .prefab("hn::GenTab")
        .is_a(w.lookup("ui::Column"))
        .set(tone_clear)
        .set(Shape { radius: radius_control, n: 4.0, border: 0.0, feather: 0.0 })
        .set(hover_of(tone_hover, 0.0, -1.0))
        .set(press_of(tone_press))
        .set(Cursor { shape: Pointer::Arrow })
        .set(Flex { axis: FlexAxis::Column, gap: 0.0, align: Align::Stretch, justify: Justify::Start, wrap: false })
        .set(Size { w: Sizing::FIT, h: Sizing::FIT });
    let tab_head = tab
        .child("head")
        .is_a(w.lookup("ui::Row"))
        .set(Flex { axis: FlexAxis::Row, gap: 0.0, align: Align::Center, justify: Justify::Center, wrap: false })
        .set(Size { w: Sizing::FIT, h: Sizing::fixed(gen_tab_h) })
        .set(Padding { l: 10.0, r: 10.0, t: 0.0, b: 0.0 });
    tab_head
        .child("label")
        .is_a(w.lookup("ui::Line"))
        .set(tone_ink_muted)
        .set(TextStyle { size: size_gen_control, line: 18.0, role: 0, bold: 0, weight: 500, ..TextStyle::default() });
    tab.child("mark")
        .is_a(w.lookup("ui::Node"))
        .set(tone_clear)
        .set(Shape { radius: 1.0, n: 2.0, border: 0.0, feather: 0.0 })
        .set(Size { w: Sizing::GROW, h: Sizing::fixed(2.0) });

    let tab_on = w.prefab("hn::GenTabOn").is_a(tab);
    tab_on
        .child("head")
        .is_a(w.lookup("ui::Row"))
        .child("label")
        .is_a(w.lookup("ui::Line"))
        .set(tone_ink)
        .set(TextStyle {
            size: size_gen_control,
            line: 18.0,
            role: 0,
            bold: 0,
            weight: weight_label,
            ..TextStyle::default()
        });
    tab_on.child("mark").is_a(w.lookup("ui::Node")).set(tone_accent);

    w.prefab("hn::GenDisclosure")
        .is_a(w.lookup("ui::Column"))
        .set(Flex { axis: FlexAxis::Column, gap: 4.0, align: Align::Stretch, justify: Justify::Start, wrap: false })
        .set(Size { w: Sizing::GROW, h: Sizing::FIT });

    let disc_head = w
        .prefab("hn::GenDisclosureHead")
        .is_a(w.lookup("ui::Row"))
        .set(tone_clear)
        .set(Shape { radius: radius_control, n: 4.0, border: 0.0, feather: 0.0 })
        .set(hover_of(tone_hover, 0.0, -1.0))
        .set(press_of(tone_press))
        .set(Cursor { shape: Pointer::Arrow })
        .set(Flex { axis: FlexAxis::Row, gap: 6.0, align: Align::Center, justify: Justify::Start, wrap: false })
        .set(Size { w: Sizing::GROW, h: Sizing::fixed(gen_tab_h) })
        .set(Padding { l: 4.0, r: 8.0, t: 0.0, b: 0.0 });
    disc_head
        .child("chevron")
        .is_a(w.lookup("ui::Symbol"))
        .set(tone_ink_muted)
        .set(Size { w: Sizing::fixed(12.0), h: Sizing::fixed(12.0) });
    disc_head
        .child("title")
        .is_a(w.lookup("ui::Lead"))
        .set(tone_ink)
        .set(Size { w: Sizing::GROW, h: Sizing::FIT })
        .set(TextStyle {
            size: size_gen_control,
            line: 18.0,
            role: 0,
            bold: 0,
            weight: weight_label,
            ..TextStyle::default()
        });

    w.prefab("hn::GenDisclosureBody")
        .is_a(w.lookup("ui::Column"))
        .set(Flex { axis: FlexAxis::Column, gap: gen_gap, align: Align::Start, justify: Justify::Start, wrap: false })
        .set(Size { w: Sizing::GROW, h: Sizing::FIT })
        .set(Padding { l: 22.0, r: 0.0, t: 0.0, b: 6.0 });

    w.prefab("hn::GenAccordion")
        .is_a(w.lookup("ui::Column"))
        .set(Flex { axis: FlexAxis::Column, gap: 2.0, align: Align::Stretch, justify: Justify::Start, wrap: false })
        .set(Size { w: Sizing::GROW, h: Sizing::FIT });

    let popover = w
        .prefab("hn::GenPopover")
        .is_a(w.lookup("ui::Row"))
        .set(Flex { axis: FlexAxis::Row, gap: 0.0, align: Align::Start, justify: Justify::Start, wrap: false })
        .set(Size { w: Sizing::FIT, h: Sizing::FIT });

    w.prefab("hn::GenMenu").is_a(popover);

    w.prefab("hn::GenTrigger")
        .is_a(w.lookup("ui::Row"))
        .set(Cursor { shape: Pointer::Arrow })
        .set(Flex { axis: FlexAxis::Row, gap: 0.0, align: Align::Start, justify: Justify::Start, wrap: false })
        .set(Size { w: Sizing::FIT, h: Sizing::FIT });

    let float = w
        .prefab("hn::GenFloat")
        .is_a(w.lookup("ui::Column"))
        .add(Placed::id())
        .add(Windowed::id())
        .add(Hoverable::id())
        .set(Layer { level: Level::Overlay })
        .set(Side { edge: Opens::Bottom, dx: 0.0, dy: gen_float_gap, align: Align::Start })
        .set(tone_raised)
        .set(edge_of(tone_line_strong))
        .set(Shape { radius: 12.0, n: 4.0, border: 1.0, feather: 0.0 })
        .set(Lift { blur: 22.0, alpha: 0.32, dy: 6.0 })
        .set(Flex { axis: FlexAxis::Column, gap: gen_gap, align: Align::Start, justify: Justify::Start, wrap: false })
        .set(Size {
            w: Sizing { kind: SizeKind::Fit, value: 0.0, min: 0.0, max: gen_float_w },
            h: Sizing::FIT,
        })
        .set(Padding { l: 12.0, r: 12.0, t: 12.0, b: 12.0 });

    w.prefab("hn::GenMenuPlate")
        .is_a(float)
        .set(Shape { radius: 10.0, n: 4.0, border: 1.0, feather: 0.0 })
        .set(Flex { axis: FlexAxis::Column, gap: 0.0, align: Align::Stretch, justify: Justify::Start, wrap: false })
        .set(Size {
            w: Sizing { kind: SizeKind::Fit, value: 0.0, min: gen_menu_w, max: gen_float_w },
            h: Sizing::FIT,
        })
        .set(Padding { l: 4.0, r: 4.0, t: 4.0, b: 4.0 });

    let menu_item = w
        .prefab("hn::GenMenuItem")
        .is_a(w.lookup("ui::Row"))
        .set(tone_clear)
        .set(Shape { radius: radius_control, n: 4.0, border: 0.0, feather: 0.0 })
        .set(hover_of(tone_hover, 0.0, -1.0))
        .set(press_of(tone_press))
        .set(Cursor { shape: Pointer::Arrow })
        .set(Flex { axis: FlexAxis::Row, gap: 16.0, align: Align::Center, justify: Justify::Start, wrap: false })
        .set(Size { w: Sizing::GROW, h: Sizing::fixed(gen_control_h) })
        .set(Padding { l: 10.0, r: 10.0, t: 0.0, b: 0.0 });
    menu_item
        .child("label")
        .is_a(w.lookup("ui::Lead"))
        .set(tone_ink)
        .set(Size { w: Sizing::GROW, h: Sizing::FIT })
        .set(TextStyle { size: size_gen_control, line: 18.0, role: 0, bold: 0, ..TextStyle::default() });
    menu_item
        .child("keys")
        .is_a(w.lookup("ui::Line"))
        .set(tone_ink_muted)
        .set(TextStyle { size: size_gen_small, line: 16.0, role: 0, bold: 0, ..TextStyle::default() });

    let menu_danger = w.prefab("hn::GenMenuDanger").is_a(menu_item);
    menu_danger.child("label").is_a(w.lookup("ui::Lead")).set(tone_error);

    let menu_sep = w
        .prefab("hn::GenMenuSep")
        .is_a(w.lookup("ui::Column"))
        .set(Flex { axis: FlexAxis::Column, gap: 0.0, align: Align::Stretch, justify: Justify::Start, wrap: false })
        .set(Size { w: Sizing::GROW, h: Sizing::FIT })
        .set(Padding { l: 6.0, r: 6.0, t: 4.0, b: 4.0 });
    menu_sep
        .child("line")
        .is_a(w.lookup("ui::Node"))
        .set(tone_line)
        .set(Size { w: Sizing::GROW, h: Sizing::fixed(1.0) });

    let over_pane = w
        .prefab("hn::GenOverPane")
        .is_a(w.lookup("ui::Column"))
        .add(Placed::id())
        .set(Layer { level: Level::Overlay })
        .set(Flex { axis: FlexAxis::Column, gap: 0.0, align: Align::Stretch, justify: Justify::Start, wrap: false })
        .set(Size { w: Sizing::FIT, h: Sizing::FIT });

    w.prefab("hn::GenDialog").is_a(over_pane);
    w.prefab("hn::GenSheet").is_a(over_pane);

    let scrim = w
        .prefab("hn::GenScrim")
        .is_a(w.lookup("ui::Column"))
        .add(Hoverable::id())
        .set(tone_scrim)
        .set(Flex { axis: FlexAxis::Column, gap: 0.0, align: Align::Center, justify: Justify::Center, wrap: false })
        .set(Size { w: Sizing::GROW, h: Sizing::GROW })
        .set(Padding { l: 24.0, r: 24.0, t: 24.0, b: 24.0 });

    w.prefab("hn::GenScrimFoot")
        .is_a(scrim)
        .set(Flex { axis: FlexAxis::Column, gap: 0.0, align: Align::Stretch, justify: Justify::End, wrap: false })
        .set(Padding { l: 0.0, r: 0.0, t: 24.0, b: 0.0 });

    let dialog_plate = w
        .prefab("hn::GenDialogPlate")
        .is_a(w.lookup("ui::Column"))
        .add(Hoverable::id())
        .set(tone_raised)
        .set(edge_of(tone_line_strong))
        .set(Shape { radius: 14.0, n: 4.0, border: 1.0, feather: 0.0 })
        .set(Lift { blur: 40.0, alpha: 0.40, dy: 12.0 })
        .set(Flex { axis: FlexAxis::Column, gap: 12.0, align: Align::Stretch, justify: Justify::Start, wrap: false })
        .set(Size {
            w: Sizing { kind: SizeKind::Grow, value: 1.0, min: 0.0, max: gen_dialog_w },
            h: Sizing::FIT,
        })
        .set(Padding { l: 20.0, r: 20.0, t: 18.0, b: 20.0 });

    w.prefab("hn::GenSheetPlate")
        .is_a(dialog_plate)
        .set(Shape { radius: 14.0, n: 4.0, border: 1.0, feather: 0.0 })
        .set(Size { w: Sizing::GROW, h: Sizing::FIT })
        .set(Padding { l: 20.0, r: 20.0, t: 16.0, b: 22.0 });

    w.prefab("hn::GenFloatTitle")
        .is_a(w.lookup("ui::Words"))
        .set(tone_ink)
        .set(TextStyle { size: size_gen_title, line: 20.0, role: 0, bold: 1, ..TextStyle::default() });

    w.prefab("hn::GenFloatBody")
        .is_a(w.lookup("ui::Column"))
        .set(Flex { axis: FlexAxis::Column, gap: gen_gap, align: Align::Start, justify: Justify::Start, wrap: false })
        .set(Size { w: Sizing::GROW, h: Sizing::FIT });

    w.prefab("hn::GenToast")
        .is_a(over_pane)
        .set(Flex { axis: FlexAxis::Column, gap: 8.0, align: Align::Center, justify: Justify::End, wrap: false })
        .set(Padding { l: 16.0, r: 16.0, t: 16.0, b: 20.0 });

    let toast_plate = w
        .prefab("hn::GenToastPlate")
        .is_a(w.lookup("ui::Row"))
        .set(tone_raised)
        .set(edge_of(tone_line_strong))
        .set(Shape { radius: 12.0, n: 4.0, border: 1.0, feather: 0.0 })
        .set(Lift { blur: 22.0, alpha: 0.32, dy: 6.0 })
        .set(hover_of(tone_hover, 0.0, -1.0))
        .set(Cursor { shape: Pointer::Arrow })
        .set(Flex { axis: FlexAxis::Row, gap: 9.0, align: Align::Center, justify: Justify::Start, wrap: false })
        .set(Size {
            w: Sizing { kind: SizeKind::Fit, value: 0.0, min: 0.0, max: gen_toast_w },
            h: Sizing { kind: SizeKind::Fit, value: 0.0, min: 40.0, max: 0.0 },
        })
        .set(Padding { l: 14.0, r: 16.0, t: 8.0, b: 8.0 });
    toast_plate
        .child("mark")
        .is_a(w.lookup("ui::Node"))
        .set(tone_ink)
        .set(Shape { radius: 4.0, n: 2.0, border: 0.0, feather: 0.0 })
        .set(Size { w: Sizing::fixed(8.0), h: Sizing::fixed(8.0) });
    toast_plate
        .child("text")
        .is_a(w.lookup("ui::Words"))
        .set(tone_ink)
        .set(TextStyle { size: size_gen_control, line: 18.0, role: 0, bold: 0, ..TextStyle::default() });
}

fn build_media_and_misc(w: WorldRef<'_>) {
    let tone_ground = w.var::<Fill>("tone_ground");
    let tone_card = w.var::<Fill>("tone_card");
    let tone_well = w.var::<Fill>("tone_well");
    let tone_wash = w.var::<Fill>("tone_wash");
    let tone_clear = w.var::<Fill>("tone_clear");
    let tone_hover = w.var::<Fill>("tone_hover");
    let tone_press = w.var::<Fill>("tone_press");
    let tone_line = w.var::<Fill>("tone_line");
    let tone_line_strong = w.var::<Fill>("tone_line_strong");
    let tone_ink = w.var::<Fill>("tone_ink");
    let tone_ink_strong = w.var::<Fill>("tone_ink_strong");
    let tone_ink_muted = w.var::<Fill>("tone_ink_muted");
    let tone_ink_faint = w.var::<Fill>("tone_ink_faint");
    let tone_accent = w.var::<Fill>("tone_accent");
    let tone_accent_wash = w.var::<Fill>("tone_accent_wash");
    let tone_on_accent = w.var::<Fill>("tone_on_accent");
    let tone_error = w.var::<Fill>("tone_error");
    let tone_selection_focus = w.var::<Fill>("tone_selection_focus");
    let tone_knob = w.var::<Fill>("tone_knob");
    let tone_gen_video_bar = w.var::<Fill>("tone_gen_video_bar");
    let tone_gen_video_ink = w.var::<Fill>("tone_gen_video_ink");
    let tone_gen_video_ink_hover = w.var::<Fill>("tone_gen_video_ink_hover");
    let tone_gen_video_fill = w.var::<Fill>("tone_gen_video_fill");
    let tone_gen_video_track = w.var::<Fill>("tone_gen_video_track");

    let gen_glide_omega = tok(w, "gen_glide_omega");
    let gen_glide_zeta = tok(w, "gen_glide_zeta");
    let size_gen_small = tok(w, "size_gen_small");
    let size_gen_control = tok(w, "size_gen_control");
    let size_body = tok(w, "size_body");
    let gen_bone_h = tok(w, "gen_bone_h");
    let gen_icon = tok(w, "gen_icon");
    let gen_image_h = tok(w, "gen_image_h");
    let gen_shader_h = tok(w, "gen_shader_h");
    let radius_gen_media = tok(w, "radius_gen_media");
    let radius_control = tok(w, "radius_control");
    let gen_field_w = tok(w, "gen_field_w");
    let gen_video_bar_pad = tok(w, "gen_video_bar_pad");
    let radius_gen_video_bar = tok(w, "radius_gen_video_bar");
    let gen_video_bar_h = tok(w, "gen_video_bar_h");
    let gen_video_rail = tok(w, "gen_video_rail");
    let gen_video_knob = tok(w, "gen_video_knob");
    let gen_chip_h = tok(w, "gen_chip_h");
    let gen_file_h = tok(w, "gen_file_h");
    let gen_file_gap = tok(w, "gen_file_gap");
    let gen_file_row_h = tok(w, "gen_file_row_h");
    let gen_file_pad = tok(w, "gen_file_pad");
    let gen_file_radius = tok(w, "gen_file_radius");
    let gen_file_icon = tok(w, "gen_file_icon");
    let line_gen_file = tok(w, "line_gen_file");
    let line_gen_meta = tok(w, "line_gen_meta");
    let gen_cell_gap = tok(w, "gen_cell_gap");
    let gen_cell_head_gap = tok(w, "gen_cell_head_gap");
    let gen_gap = tok(w, "gen_gap");

    let gen_swatch_gap = tok(w, "gen_swatch_gap");
    let gen_swatch_ring_radius = tok(w, "gen_swatch_ring_radius");
    let gen_swatch_hover_pad = tok(w, "gen_swatch_hover_pad");
    let gen_swatch_hover_radius = tok(w, "gen_swatch_hover_radius");
    let gen_swatch_ring = tok(w, "gen_swatch_ring");
    let gen_swatch_radius = tok(w, "gen_swatch_radius");
    let gen_swatch = tok(w, "gen_swatch");
    let gen_swatch_ring_border = tok(w, "gen_swatch_ring_border");
    let spring_matched_omega = tok(w, "spring_matched_omega");
    let spring_matched_zeta = tok(w, "spring_matched_zeta");
    let gen_swatch_custom_radius = tok(w, "gen_swatch_custom_radius");
    let gen_swatch_custom = tok(w, "gen_swatch_custom");

    let gen_drop_radius = tok(w, "gen_drop_radius");
    let gen_drop_gap = tok(w, "gen_drop_gap");
    let gen_drop_min_h = tok(w, "gen_drop_min_h");
    let gen_drop_pad = tok(w, "gen_drop_pad");
    let gen_drop_hot_border = tok(w, "gen_drop_hot_border");
    let spring_transition_omega = tok(w, "spring_transition_omega");
    let spring_transition_zeta = tok(w, "spring_transition_zeta");

    let gen_sweep_period = tok(w, "gen_sweep_period");
    let gen_sweep_share = tok(w, "gen_sweep_share");
    let gen_sweep_low = tok(w, "gen_sweep_low");
    let gen_pending_delay = tok(w, "gen_pending_delay");
    let gen_pending_omega = tok(w, "gen_pending_omega");
    let gen_pending_zeta = tok(w, "gen_pending_zeta");
    let gen_match_radius = tok(w, "gen_match_radius");

    let gen_settle_rate = tok(w, "gen_settle_rate");
    let gen_settle_zeta = tok(w, "gen_settle_zeta");
    let gen_drag_slop = tok(w, "gen_drag_slop");
    let gen_shape_omega = tok(w, "gen_shape_omega");
    let gen_shape_zeta = tok(w, "gen_shape_zeta");

    let gen_browser_aspect = tok(w, "gen_browser_aspect");
    let gen_browser_load = tok(w, "gen_browser_load");
    let gen_map_aspect = tok(w, "gen_map_aspect");

    w.prefab("hn::GenProgress").is_a(w.lookup("hn::GenLabelled"));
    let prog_track = w
        .prefab("hn::GenProgressTrack")
        .is_a(w.lookup("ui::Row"))
        .set(tone_line_strong)
        .set(Shape { radius: 3.0, n: 2.0, border: 0.0, feather: 0.0 })
        .set(Flex { axis: FlexAxis::Row, gap: 0.0, align: Align::Stretch, justify: Justify::Start, wrap: false })
        .set(Size { w: Sizing::GROW, h: Sizing::fixed(6.0) });
    prog_track
        .child("fill")
        .is_a(w.lookup("ui::Node"))
        .add(Animate::id())
        .set(Motion { omega: gen_glide_omega, zeta: gen_glide_zeta })
        .set(tone_accent)
        .set(Shape { radius: 3.0, n: 2.0, border: 0.0, feather: 0.0 })
        .set(Size {
            w: Sizing { kind: SizeKind::Grow, value: 0.5, min: 0.0, max: 0.0 },
            h: Sizing::GROW,
        });
    prog_track
        .child("rest")
        .is_a(w.lookup("ui::Node"))
        .add(Animate::id())
        .set(Motion { omega: gen_glide_omega, zeta: gen_glide_zeta })
        .set(Size {
            w: Sizing { kind: SizeKind::Grow, value: 0.5, min: 0.0, max: 0.0 },
            h: Sizing::GROW,
        });
    let prog_sheen = prog_track
        .child("sheen")
        .is_a(w.lookup("ui::Row"))
        .add(Overlay::id())
        .set(Flex { axis: FlexAxis::Row, gap: 0.0, align: Align::Stretch, justify: Justify::Start, wrap: false })
        .set(Padding { l: 0.0, r: 0.0, t: 0.0, b: 0.0 });
    prog_sheen
        .child("band")
        .is_a(w.lookup("ui::Node"))
        .set(tone_press)
        .set(Shape { radius: 3.0, n: 2.0, border: 0.0, feather: 0.0 })
        .set(Size { w: Sizing::GROW, h: Sizing::GROW });

    let loading = w
        .prefab("hn::GenLoading")
        .is_a(w.lookup("ui::Row"))
        .set(Flex { axis: FlexAxis::Row, gap: 8.0, align: Align::Center, justify: Justify::Start, wrap: false })
        .set(Size { w: Sizing::FIT, h: Sizing::FIT });
    let spinner = loading
        .child("spinner")
        .is_a(w.lookup("ui::ZStack"))
        .set(Size { w: Sizing::fixed(16.0), h: Sizing::fixed(16.0) });
    spinner
        .child("ring")
        .is_a(w.lookup("ui::Node"))
        .add(Overlay::id())
        .set(tone_clear)
        .set(stroke_of(tone_ink_faint))
        .set(Vector {
            d: ScriptString::from("M8 1.5 A6.5 6.5 0 1 1 8 14.5 A6.5 6.5 0 1 1 8 1.5"),
            view_x: 0.0,
            view_y: 0.0,
            view_w: 16.0,
            view_h: 16.0,
            stroke_w: 2.0,
            ..Vector::default()
        });
    spinner
        .child("arc")
        .is_a(w.lookup("ui::Node"))
        .add(Overlay::id())
        .set(tone_clear)
        .set(stroke_of(tone_ink_muted))
        .set(Vector {
            d: ScriptString::from("M8 1.5 A6.5 6.5 0 0 1 14.18 10.01"),
            view_x: 0.0,
            view_y: 0.0,
            view_w: 16.0,
            view_h: 16.0,
            stroke_w: 2.0,
            ..Vector::default()
        });
    loading
        .child("label")
        .is_a(w.lookup("ui::Line"))
        .set(tone_ink_muted)
        .set(TextStyle { size: size_gen_small, line: 16.0, role: 0, bold: 0, ..TextStyle::default() });

    w.prefab("hn::GenSkeleton")
        .is_a(w.lookup("ui::Column"))
        .set(Flex { axis: FlexAxis::Column, gap: 10.0, align: Align::Start, justify: Justify::Start, wrap: false })
        .set(Size { w: Sizing::GROW, h: Sizing::FIT });

    let bone = w
        .prefab("hn::GenBone")
        .is_a(w.lookup("ui::Node"))
        .set(tone_wash)
        .set(Shape { radius: 5.0, n: 2.0, border: 0.0, feather: 0.0 })
        .set(Size { w: Sizing::GROW, h: Sizing::fixed(gen_bone_h) });

    w.prefab("hn::GenBoneShort")
        .is_a(bone)
        .set(Size {
            w: Sizing { kind: SizeKind::Percent, value: 0.6, min: 0.0, max: 0.0 },
            h: Sizing::fixed(gen_bone_h),
        });

    w.prefab("hn::GenIcon")
        .is_a(w.lookup("ui::Symbol"))
        .set(tone_ink)
        .set(Size { w: Sizing::fixed(gen_icon), h: Sizing::fixed(gen_icon) });

    let gen_image = w
        .prefab("hn::GenImage")
        .is_a(w.lookup("ui::ZStack"))
        .set(Flex { axis: FlexAxis::Z, gap: 0.0, align: Align::Center, justify: Justify::Center, wrap: false })
        .set(Size {
            w: Sizing::FIT,
            h: Sizing { kind: SizeKind::Fit, value: 0.0, min: 0.0, max: gen_image_h },
        });
    gen_image.child("pic").is_a(w.lookup("ui::Image"));

    w.prefab("hn::GenShader")
        .is_a(w.lookup("ui::ZStack"))
        .set(tone_wash)
        .set(Shape { radius: radius_gen_media, n: 4.0, border: 0.0, feather: 0.0 })
        .set(Flex { axis: FlexAxis::Z, gap: 0.0, align: Align::Center, justify: Justify::Center, wrap: false })
        .set(Size { w: Sizing::GROW, h: Sizing::fixed(gen_shader_h) });

    w.prefab("hn::GenShaderPic")
        .is_a(w.lookup("ui::Node"))
        .add(Hoverable::id())
        .set(Surface { key: 0, cover: 0 })
        .set(Shape { radius: radius_gen_media, n: 4.0, border: 0.0, feather: 0.0 })
        .set(Size { w: Sizing::GROW, h: Sizing::GROW });

    let shader_status = w
        .prefab("hn::GenShaderStatus")
        .is_a(w.lookup("ui::Column"))
        .add(Overlay::id())
        .set(Flex { axis: FlexAxis::Column, gap: 0.0, align: Align::Center, justify: Justify::Center, wrap: false })
        .set(Padding { l: 12.0, r: 12.0, t: 12.0, b: 12.0 });
    shader_status
        .child("text")
        .is_a(w.lookup("ui::Words"))
        .set(tone_ink_muted)
        .set(TextStyle { size: size_gen_small, line: 16.0, role: 0, bold: 0, ..TextStyle::default() });

    let shader_paused = w
        .prefab("hn::GenShaderPaused")
        .is_a(w.lookup("ui::Column"))
        .add(Overlay::id())
        .set(Flex { axis: FlexAxis::Column, gap: 0.0, align: Align::Center, justify: Justify::Center, wrap: false })
        .set(Padding { l: 12.0, r: 12.0, t: 12.0, b: 12.0 });
    let sp_plate = shader_paused
        .child("plate")
        .is_a(w.lookup("ui::Column"))
        .set(tone_card)
        .set(Shape { radius: radius_control, n: 4.0, border: 0.0, feather: 0.0 })
        .set(hover_of(tone_hover, 0.0, -1.0))
        .set(press_of(tone_press))
        .set(Cursor { shape: Pointer::Arrow })
        .set(Flex { axis: FlexAxis::Column, gap: 4.0, align: Align::Center, justify: Justify::Center, wrap: false })
        .set(Size {
            w: Sizing { kind: SizeKind::Fit, value: 0.0, min: 0.0, max: gen_field_w },
            h: Sizing::FIT,
        })
        .set(Padding { l: 12.0, r: 12.0, t: 8.0, b: 8.0 });
    sp_plate
        .child("text")
        .is_a(w.lookup("ui::Words"))
        .set(tone_ink_muted)
        .set(TextStyle { size: size_gen_small, line: 16.0, role: 0, bold: 0, ..TextStyle::default() });
    sp_plate
        .child("run")
        .is_a(w.lookup("ui::Line"))
        .set(tone_ink)
        .set(Text { s: ScriptString::from("Run again") })
        .set(TextStyle { size: size_gen_control, line: 16.0, role: 0, bold: 0, weight: 500, ..TextStyle::default() });

    w.prefab("hn::GenVideo")
        .is_a(w.lookup("ui::ZStack"))
        .set(tone_wash)
        .set(Shape { radius: radius_gen_media, n: 4.0, border: 0.0, feather: 0.0 })
        .set(Flex { axis: FlexAxis::Z, gap: 0.0, align: Align::Center, justify: Justify::Center, wrap: false })
        .set(Size { w: Sizing::GROW, h: Sizing::FIT });

    w.prefab("hn::GenVideoPic")
        .is_a(w.lookup("ui::Node"))
        .set(Surface { key: 0, cover: 0 })
        .set(Shape { radius: radius_gen_media, n: 4.0, border: 0.0, feather: 0.0 })
        .set(Cursor { shape: Pointer::Arrow })
        .set(Size { w: Sizing::GROW, h: Sizing::GROW });

    w.prefab("hn::GenVideoPoster")
        .is_a(w.lookup("ui::Image"))
        .set(Shape { radius: radius_gen_media, n: 4.0, border: 0.0, feather: 0.0 });

    let video_bar = w
        .prefab("hn::GenVideoBar")
        .is_a(w.lookup("ui::Column"))
        .add(Overlay::id())
        .set(Flex { axis: FlexAxis::Column, gap: 0.0, align: Align::Stretch, justify: Justify::End, wrap: false })
        .set(Padding { l: gen_video_bar_pad, r: gen_video_bar_pad, t: gen_video_bar_pad, b: gen_video_bar_pad });
    let vb_plate = video_bar
        .child("plate")
        .is_a(w.lookup("ui::Row"))
        .set(tone_gen_video_bar)
        .set(Shape { radius: radius_gen_video_bar, n: 4.0, border: 0.0, feather: 0.0 })
        .set(Flex { axis: FlexAxis::Row, gap: 8.0, align: Align::Center, justify: Justify::Start, wrap: false })
        .set(Size { w: Sizing::GROW, h: Sizing::fixed(gen_video_bar_h) })
        .set(Padding { l: 2.0, r: 2.0, t: 0.0, b: 0.0 });
    let vb_play = vb_plate
        .child("play")
        .is_a(w.lookup("ui::IconButton"))
        .set(AlignSelf { align: Align::Center })
        .set(Inks { rest: tone_gen_video_ink, hover: tone_gen_video_ink_hover });
    vb_play.child("icon").is_a(w.lookup("ui::Symbol"));
    let vb_rail = vb_plate
        .child("rail")
        .is_a(w.lookup("ui::Row"))
        .set(Cursor { shape: Pointer::Arrow })
        .set(Flex { axis: FlexAxis::Row, gap: 0.0, align: Align::Center, justify: Justify::Start, wrap: false })
        .set(Size { w: Sizing::GROW, h: Sizing::fixed(20.0) });
    vb_rail
        .child("fill")
        .is_a(w.lookup("ui::Node"))
        .set(tone_gen_video_fill)
        .set(Shape { radius: 2.0, n: 2.0, border: 0.0, feather: 0.0 })
        .set(Size {
            w: Sizing { kind: SizeKind::Grow, value: 0.0001, min: 0.0, max: 0.0 },
            h: Sizing::fixed(gen_video_rail),
        });
    vb_rail
        .child("knob")
        .is_a(w.lookup("ui::Node"))
        .set(tone_knob)
        .set(Shape { radius: 6.0, n: 2.0, border: 0.0, feather: 0.0 })
        .set(Lift { blur: 2.0, alpha: 0.25, dy: 0.5 })
        .set(Size { w: Sizing::fixed(gen_video_knob), h: Sizing::fixed(gen_video_knob) });
    vb_rail
        .child("rest")
        .is_a(w.lookup("ui::Node"))
        .set(tone_gen_video_track)
        .set(Shape { radius: 2.0, n: 2.0, border: 0.0, feather: 0.0 })
        .set(Size { w: Sizing::GROW, h: Sizing::fixed(gen_video_rail) });
    vb_plate
        .child("elapsed")
        .is_a(w.lookup("ui::Line"))
        .set(tone_gen_video_ink)
        .set(TextStyle { size: size_gen_small, line: 16.0, role: 10, bold: 0, ..TextStyle::default() });
    let vb_mute = vb_plate
        .child("mute")
        .is_a(w.lookup("ui::IconButton"))
        .set(AlignSelf { align: Align::Center })
        .set(Inks { rest: tone_gen_video_ink, hover: tone_gen_video_ink_hover });
    vb_mute.child("icon").is_a(w.lookup("ui::Symbol"));

    let chip = w
        .prefab("hn::GenChip")
        .is_a(w.lookup("ui::Row"))
        .set(tone_clear)
        .set(edge_of(tone_line_strong))
        .set(Shape { radius: 14.0, n: 4.0, border: 1.0, feather: 0.0 })
        .set(hover_of(tone_hover, 0.0, -1.0))
        .set(press_of(tone_press))
        .set(Cursor { shape: Pointer::Arrow })
        .set(Flex { axis: FlexAxis::Row, gap: 6.0, align: Align::Center, justify: Justify::Center, wrap: false })
        .set(Size { w: Sizing::FIT, h: Sizing::fixed(gen_chip_h) })
        .set(Padding { l: 12.0, r: 12.0, t: 0.0, b: 0.0 });
    chip.child("label")
        .is_a(w.lookup("ui::Line"))
        .set(tone_ink_muted)
        .set(TextStyle { size: size_gen_control, line: 16.0, role: 0, bold: 0, weight: 500, ..TextStyle::default() });

    let chip_on = w
        .prefab("hn::GenChipOn")
        .is_a(chip)
        .set(tone_selection_focus)
        .set(edge_of(tone_ink_faint));
    chip_on.child("label").is_a(w.lookup("ui::Line")).set(tone_ink);

    let tile = w
        .prefab("hn::GenTile")
        .is_a(w.lookup("ui::Column"))
        .set(tone_well)
        .set(edge_of(tone_line))
        .set(Shape { radius: 10.0, n: 4.0, border: 1.0, feather: 0.0 })
        .set(Flex { axis: FlexAxis::Column, gap: 8.0, align: Align::Start, justify: Justify::Start, wrap: false })
        .set(Size { w: Sizing::GROW, h: Sizing::FIT })
        .set(Padding { l: 12.0, r: 12.0, t: 12.0, b: 12.0 });

    w.prefab("hn::GenTileOn")
        .is_a(tile)
        .set(hover_of(tone_hover, 0.0, -1.0))
        .set(press_of(tone_press))
        .set(Cursor { shape: Pointer::Arrow });

    w.prefab("hn::GenKip")
        .is_a(w.lookup("ui::Mascot"))
        .set(AlignSelf { align: Align::Start });

    let file_ref = w
        .prefab("hn::GenFileRef")
        .is_a(w.lookup("ui::Row"))
        .set(tone_wash)
        .set(Shape { radius: radius_control, n: 4.0, border: 0.0, feather: 0.0 })
        .set(hover_of(tone_hover, 0.0, -1.0))
        .set(press_of(tone_press))
        .set(Cursor { shape: Pointer::Arrow })
        .set(Flex { axis: FlexAxis::Row, gap: 6.0, align: Align::Center, justify: Justify::Start, wrap: false })
        .set(Size {
            w: Sizing { kind: SizeKind::Fit, value: 0.0, min: 0.0, max: gen_field_w },
            h: Sizing::fixed(gen_file_h),
        })
        .set(Padding { l: 7.0, r: 8.0, t: 0.0, b: 0.0 });
    file_ref
        .child("icon")
        .is_a(w.lookup("ui::Art"))
        .set(Size { w: Sizing::fixed(14.0), h: Sizing::fixed(14.0) });
    file_ref
        .child("name")
        .is_a(w.lookup("ui::Lead"))
        .set(tone_ink)
        .set(TextStyle { size: size_gen_small, line: 16.0, role: 0, bold: 0, ..TextStyle::default() });
    file_ref
        .child("line")
        .is_a(w.lookup("ui::Line"))
        .set(tone_ink_muted)
        .set(TextStyle { size: size_gen_small, line: 16.0, role: 10, bold: 0, ..TextStyle::default() });

    let gallery = w
        .prefab("hn::GenGallery")
        .is_a(w.lookup("ui::Column"))
        .add(Clip::id())
        .set(ScrollState { x: 0.0, y: 0.0 })
        .set(tone_ground)
        .set(Size { w: Sizing::GROW, h: Sizing::GROW })
        .set(Flex { axis: FlexAxis::Column, gap: 0.0, align: Align::Start, justify: Justify::Start, wrap: false })
        .set(Padding { l: 40.0, r: 40.0, t: 24.0, b: 24.0 });
    gallery.child("ui").is_a(w.lookup("hn::ChatUi")).set(Size {
        w: Sizing { kind: SizeKind::Grow, value: 1.0, min: 0.0, max: 760.0 },
        h: Sizing::FIT,
    });

    w.prefab("hn::GenUnknown")
        .is_a(w.lookup("ui::Words"))
        .set(tone_error)
        .set(TextStyle { size: size_body, line: 19.0, role: 0, bold: 0, ..TextStyle::default() });

    let gen_file = w
        .prefab("hn::GenFile")
        .is_a(w.lookup("ui::Row"))
        .set(Flex { axis: FlexAxis::Row, gap: gen_file_gap, align: Align::Center, justify: Justify::Start, wrap: false })
        .set(Size { w: Sizing::GROW, h: Sizing::fixed(gen_file_row_h) })
        .set(Padding { l: gen_file_pad, r: gen_file_pad, t: 0.0, b: 0.0 })
        .set(Shape { radius: gen_file_radius, n: 4.0, border: 0.0, feather: 0.0 });
    gen_file
        .child("icon")
        .is_a(w.lookup("ui::Art"))
        .set(Size { w: Sizing::fixed(gen_file_icon), h: Sizing::fixed(gen_file_icon) });
    gen_file
        .child("name")
        .is_a(w.lookup("ui::Lead"))
        .set(tone_ink)
        .set(TextStyle { size: size_body, line: line_gen_file, role: 0, bold: 0, ..TextStyle::default() });
    gen_file
        .child("meta")
        .is_a(w.lookup("ui::Line"))
        .set(tone_ink_muted)
        .set(TextStyle { size: size_gen_small, line: line_gen_meta, role: 10, bold: 0, ..TextStyle::default() });

    w.prefab("hn::GenFileOn")
        .is_a(gen_file)
        .set(hover_of(tone_hover, 0.0, -1.0))
        .set(press_of(tone_press))
        .set(Cursor { shape: Pointer::Arrow });

    w.prefab("hn::GenCellRef")
        .is_a(w.lookup("hn::GenCard"))
        .set(Flex { axis: FlexAxis::Column, gap: gen_cell_gap, align: Align::Stretch, justify: Justify::Start, wrap: false });

    w.prefab("hn::GenCellRefHead")
        .is_a(w.lookup("ui::Row"))
        .set(Flex { axis: FlexAxis::Row, gap: gen_cell_head_gap, align: Align::Center, justify: Justify::Start, wrap: false })
        .set(Size { w: Sizing::GROW, h: Sizing::FIT });

    w.prefab("hn::GenCellRefBody")
        .is_a(w.lookup("ui::Column"))
        .set(Flex { axis: FlexAxis::Column, gap: gen_gap, align: Align::Start, justify: Justify::Start, wrap: false })
        .set(Size { w: Sizing::GROW, h: Sizing::FIT });

    w.prefab("hn::GenColorPicker")
        .is_a(w.lookup("hn::GenLabelled"))
        .set(Size { w: Sizing::FIT, h: Sizing::FIT });

    w.prefab("hn::GenColorRow")
        .is_a(w.lookup("ui::Row"))
        .set(Flex { axis: FlexAxis::Row, gap: gen_swatch_gap, align: Align::Center, justify: Justify::Start, wrap: false })
        .set(Size { w: Sizing::FIT, h: Sizing::FIT });

    w.prefab("hn::GenSwatch")
        .is_a(w.lookup("ui::ZStack"))
        .set(tone_clear)
        .set(Shape { radius: gen_swatch_ring_radius, n: 2.0, border: 0.0, feather: 0.0 })
        .set(hover_of(tone_hover, gen_swatch_hover_pad, gen_swatch_hover_radius))
        .set(press_of(tone_press))
        .set(Cursor { shape: Pointer::Arrow })
        .set(Flex { axis: FlexAxis::Z, gap: 0.0, align: Align::Center, justify: Justify::Center, wrap: false })
        .set(Size { w: Sizing::fixed(gen_swatch_ring), h: Sizing::fixed(gen_swatch_ring) });

    w.prefab("hn::GenSwatchDot")
        .is_a(w.lookup("ui::Node"))
        .set(tone_ink)
        .set(edge_of(tone_line_strong))
        .set(Shape { radius: gen_swatch_radius, n: 2.0, border: 1.0, feather: 0.0 })
        .set(Size { w: Sizing::fixed(gen_swatch), h: Sizing::fixed(gen_swatch) });

    w.prefab("hn::GenSwatchRing")
        .is_a(w.lookup("ui::Node"))
        .set(tone_clear)
        .set(edge_of(tone_ink_strong))
        .set(Shape { radius: gen_swatch_ring_radius, n: 2.0, border: gen_swatch_ring_border, feather: 0.0 })
        .set(Size { w: Sizing::fixed(gen_swatch_ring), h: Sizing::fixed(gen_swatch_ring) })
        .set(Motion { omega: spring_matched_omega, zeta: spring_matched_zeta });

    w.prefab("hn::GenSwatchWheel")
        .is_a(w.lookup("ui::Node"))
        .set(Size { w: Sizing::fixed(gen_swatch), h: Sizing::fixed(gen_swatch) });

    w.prefab("hn::GenSwatchCustom")
        .is_a(w.lookup("ui::Node"))
        .set(edge_of(tone_on_accent))
        .set(Shape { radius: gen_swatch_custom_radius, n: 2.0, border: 1.0, feather: 0.0 })
        .set(Size { w: Sizing::fixed(gen_swatch_custom), h: Sizing::fixed(gen_swatch_custom) });

    let wheel = w.prefab("hn::GenColorWheel");
    for (name, var) in [
        ("w0", "tone_gen_wheel_0"),
        ("w1", "tone_gen_wheel_1"),
        ("w2", "tone_gen_wheel_2"),
        ("w3", "tone_gen_wheel_3"),
        ("w4", "tone_gen_wheel_4"),
        ("w5", "tone_gen_wheel_5"),
        ("w6", "tone_gen_wheel_6"),
        ("w7", "tone_gen_wheel_7"),
        ("w8", "tone_gen_wheel_8"),
        ("w9", "tone_gen_wheel_9"),
        ("w10", "tone_gen_wheel_10"),
        ("w11", "tone_gen_wheel_11"),
    ] {
        wheel.child(name).set(w.var::<Fill>(var));
    }

    w.prefab("hn::GenDropZone")
        .is_a(w.lookup("ui::Column"))
        .set(tone_well)
        .set(edge_of(tone_line_strong))
        .set(Shape { radius: gen_drop_radius, n: 4.0, border: 1.0, feather: 0.0 })
        .set(Flex { axis: FlexAxis::Column, gap: gen_drop_gap, align: Align::Center, justify: Justify::Center, wrap: false })
        .set(Size {
            w: Sizing::GROW,
            h: Sizing { kind: SizeKind::Fit, value: 0.0, min: gen_drop_min_h, max: 0.0 },
        })
        .set(Padding { l: gen_drop_pad, r: gen_drop_pad, t: gen_drop_pad, b: gen_drop_pad });

    w.prefab("hn::GenDropHot")
        .is_a(w.lookup("ui::Node"))
        .add(Background::id())
        .set(tone_wash)
        .set(edge_of(tone_ink_muted))
        .set(Shape { radius: gen_drop_radius, n: 4.0, border: gen_drop_hot_border, feather: 0.0 })
        .set(Transition { kind: TransitionKind::Opacity, from: FromEdge::Top, scale: 1.0, fade: true })
        .set(Motion { omega: spring_transition_omega, zeta: spring_transition_zeta });

    w.prefab("hn::GenDropLabel")
        .is_a(w.lookup("ui::Line"))
        .set(tone_ink_muted)
        .set(TextStyle { size: size_body, line: line_gen_file, role: 0, bold: 0, ..TextStyle::default() });

    w.prefab("hn::GenDropBody")
        .is_a(w.lookup("ui::Column"))
        .set(Flex { axis: FlexAxis::Column, gap: gen_gap, align: Align::Start, justify: Justify::Start, wrap: false })
        .set(Size { w: Sizing::GROW, h: Sizing::FIT });

    w.prefab("hn::GenProgressSweep")
        .set(Sweep { period: gen_sweep_period, share: gen_sweep_share, low: gen_sweep_low })
        .set(tone_press);

    w.prefab("hn::GenPending")
        .set(ShowAfter { delay: gen_pending_delay })
        .set(Motion { omega: gen_pending_omega, zeta: gen_pending_zeta });

    w.prefab("hn::GenRegion")
        .is_a(w.lookup("ui::Column"))
        .add(Hoverable::id())
        .set(Flex { axis: FlexAxis::Column, gap: gen_gap, align: Align::Start, justify: Justify::Start, wrap: false })
        .set(Size { w: Sizing::FIT, h: Sizing::FIT });

    w.prefab("hn::GenPoint")
        .is_a(w.lookup("ui::Node"))
        .add(Placed::id())
        .set(Size { w: Sizing::fixed(0.0), h: Sizing::fixed(0.0) });

    w.prefab("hn::ChatTableMatch")
        .set(TextRange { from: 0, to: 0 })
        .set(tone_accent_wash)
        .set(Shape { radius: gen_match_radius, n: 2.0, border: 0.0, feather: 0.0 });

    w.prefab("hn::GenUniversal").set(GenFeel {
        settle_rate: gen_settle_rate,
        settle_zeta: gen_settle_zeta,
        drag_slop: gen_drag_slop,
        shape_omega: gen_shape_omega,
        shape_zeta: gen_shape_zeta,
    });

    let browser = w
        .prefab("hn::GenBrowser")
        .is_a(w.lookup("ui::Column"))
        .add(Pressable::id())
        .set(Action { name: ScriptString::default() })
        .set(Cursor { shape: Pointer::Arrow })
        .set(tone_wash)
        .set(Shape { radius: radius_gen_media, n: 4.0, border: 0.0, feather: 0.0 })
        .set(Flex { axis: FlexAxis::Column, gap: 0.0, align: Align::Stretch, justify: Justify::Start, wrap: false })
        .set(Size { w: Sizing::GROW, h: Sizing::FIT });
    browser
        .child("page")
        .is_a(w.lookup("ui::Browser"))
        .set(tone_clear)
        .set(Aspect { ratio: gen_browser_aspect })
        .set(Size { w: Sizing::GROW, h: Sizing::FIT });
    browser
        .child("load")
        .is_a(w.lookup("ui::Node"))
        .set(tone_accent)
        .set(Size { w: Sizing::fixed(0.0), h: Sizing::fixed(gen_browser_load) });
    let b_meta = browser
        .child("meta")
        .is_a(w.lookup("ui::Column"))
        .set(Flex { axis: FlexAxis::Column, gap: 1.0, align: Align::Stretch, justify: Justify::Start, wrap: false })
        .set(Size { w: Sizing::GROW, h: Sizing::FIT })
        .set(Padding { l: 10.0, r: 10.0, t: 6.0, b: 8.0 });
    b_meta
        .child("title")
        .is_a(w.lookup("ui::Line"))
        .set(tone_ink)
        .set(TextStyle { size: size_gen_small, line: 16.0, role: 0, bold: 0, weight: 500, ..TextStyle::default() });
    b_meta
        .child("url")
        .is_a(w.lookup("ui::LineMiddle"))
        .set(tone_ink_muted)
        .set(TextStyle { size: size_gen_small, line: 16.0, role: 0, bold: 0, ..TextStyle::default() });

    w.prefab("hn::GenMap")
        .is_a(w.lookup("ui::Node"))
        .set(tone_wash)
        .set(Shape { radius: radius_gen_media, n: 4.0, border: 0.0, feather: 0.0 })
        .set(Aspect { ratio: gen_map_aspect })
        .set(Size { w: Sizing::GROW, h: Sizing::FIT });
}

fn build_questions(w: WorldRef<'_>) {
    let tone_clear = w.var::<Fill>("tone_clear");
    let tone_wash = w.var::<Fill>("tone_wash");
    let tone_hover = w.var::<Fill>("tone_hover");
    let tone_press = w.var::<Fill>("tone_press");
    let tone_line = w.var::<Fill>("tone_line");
    let tone_line_strong = w.var::<Fill>("tone_line_strong");
    let tone_ink_strong = w.var::<Fill>("tone_ink_strong");
    let tone_ink_muted = w.var::<Fill>("tone_ink_muted");
    let tone_ink_faint = w.var::<Fill>("tone_ink_faint");

    let question_gap = tok(w, "question_gap");
    let question_max_w = tok(w, "question_max_w");
    let question_detail_size = tok(w, "question_detail_size");
    let question_detail_line = tok(w, "question_detail_line");
    let question_heading_gap = tok(w, "question_heading_gap");
    let question_eyebrow_size = tok(w, "question_eyebrow_size");
    let question_eyebrow_line = tok(w, "question_eyebrow_line");
    let question_title_size = tok(w, "question_title_size");
    let question_title_line = tok(w, "question_title_line");
    let question_options_max_h = tok(w, "question_options_max_h");
    let question_radius = tok(w, "question_radius");
    let question_border = tok(w, "question_border");
    let question_option_gap = tok(w, "question_option_gap");
    let question_option_min_h = tok(w, "question_option_min_h");
    let question_option_pad = tok(w, "question_option_pad");
    let question_action_gap = tok(w, "question_action_gap");
    let question_label_size = tok(w, "question_label_size");
    let question_label_line = tok(w, "question_label_line");
    let question_field_h = tok(w, "question_field_h");
    let question_submit_min_w = tok(w, "question_submit_min_w");
    let question_submit_h = tok(w, "question_submit_h");
    let question_receipt_gap = tok(w, "question_receipt_gap");
    let tree_chevron = tok(w, "tree_chevron");
    let weight_label = tok_i32(w, "weight_label");

    w.prefab("hn::GenQuestion")
        .is_a(w.lookup("ui::Column"))
        .set(Flex { axis: FlexAxis::Column, gap: question_gap, align: Align::Stretch, justify: Justify::Start, wrap: false })
        .set(Size {
            w: Sizing { kind: SizeKind::Grow, value: 1.0, min: 0.0, max: question_max_w },
            h: Sizing::FIT,
        });

    let q_detail = w
        .prefab("hn::GenQuestionDetail")
        .is_a(w.lookup("ui::Words"))
        .set(tone_ink_muted)
        .set(TextStyle { size: question_detail_size, line: question_detail_line, role: 0, bold: 0, ..TextStyle::default() })
        .set(Size { w: Sizing::GROW, h: Sizing::FIT });

    let q_heading = w
        .prefab("hn::GenQuestionHeading")
        .is_a(w.lookup("ui::Column"))
        .set(Flex { axis: FlexAxis::Column, gap: question_heading_gap, align: Align::Stretch, justify: Justify::Start, wrap: false })
        .set(Size { w: Sizing::GROW, h: Sizing::FIT });
    q_heading
        .child("eyebrow")
        .is_a(w.lookup("ui::Line"))
        .set(tone_ink_faint)
        .set(Text { s: ScriptString::from("YOUR INPUT") })
        .set(TextStyle {
            size: question_eyebrow_size,
            line: question_eyebrow_line,
            role: 0,
            bold: 0,
            weight: weight_label,
            ..TextStyle::default()
        });
    q_heading
        .child("title")
        .is_a(w.lookup("ui::Words"))
        .set(tone_ink_strong)
        .set(TextStyle {
            size: question_title_size,
            line: question_title_line,
            role: 0,
            bold: 0,
            weight: weight_label,
            ..TextStyle::default()
        })
        .set(Size { w: Sizing::GROW, h: Sizing::FIT });
    q_heading.child("detail").is_a(q_detail);

    w.prefab("hn::GenQuestionOptions")
        .is_a(w.lookup("hn::GenScroll"))
        .set(Flex { axis: FlexAxis::Column, gap: question_heading_gap, align: Align::Stretch, justify: Justify::Start, wrap: false })
        .set(Size {
            w: Sizing::GROW,
            h: Sizing { kind: SizeKind::Fit, value: 0.0, min: 0.0, max: question_options_max_h },
        });

    let q_opt = w
        .prefab("hn::GenQuestionOption")
        .is_a(w.lookup("ui::Column"))
        .set(tone_clear)
        .set(edge_of(tone_line))
        .set(Shape { radius: question_radius, n: 4.0, border: question_border, feather: 0.0 })
        .set(hover_of(tone_hover, 0.0, -1.0))
        .set(press_of(tone_press))
        .set(Cursor { shape: Pointer::Arrow })
        .set(Flex { axis: FlexAxis::Column, gap: question_option_gap, align: Align::Stretch, justify: Justify::Center, wrap: false })
        .set(Size {
            w: Sizing::GROW,
            h: Sizing { kind: SizeKind::Fit, value: 0.0, min: question_option_min_h, max: 0.0 },
        })
        .set(Padding {
            l: question_option_pad,
            r: question_option_pad,
            t: question_option_pad,
            b: question_option_pad,
        });
    let qo_head = q_opt
        .child("head")
        .is_a(w.lookup("ui::Row"))
        .set(Flex { axis: FlexAxis::Row, gap: question_action_gap, align: Align::Center, justify: Justify::Start, wrap: false })
        .set(Size { w: Sizing::GROW, h: Sizing::FIT });
    qo_head
        .child("label")
        .is_a(w.lookup("ui::Words"))
        .set(tone_ink_strong)
        .set(TextStyle {
            size: question_label_size,
            line: question_label_line,
            role: 0,
            bold: 0,
            weight: weight_label,
            ..TextStyle::default()
        })
        .set(Size { w: Sizing::GROW, h: Sizing::FIT });
    qo_head
        .child("recommendation")
        .is_a(w.lookup("ui::Line"))
        .set(tone_ink_muted)
        .set(TextStyle {
            size: question_eyebrow_size,
            line: question_eyebrow_line,
            role: 0,
            bold: 0,
            weight: weight_label,
            ..TextStyle::default()
        });
    qo_head
        .child("arrow")
        .is_a(w.lookup("ui::Symbol"))
        .set(tone_ink_faint)
        .set(Icon { glyph: ScriptString::from("\u{EAB6}") })
        .set(Size { w: Sizing::fixed(tree_chevron), h: Sizing::fixed(tree_chevron) });
    q_opt.child("detail").is_a(q_detail);

    w.prefab("hn::GenQuestionOptionRecommended")
        .is_a(q_opt)
        .set(tone_wash)
        .set(edge_of(tone_line_strong));

    w.prefab("hn::GenQuestionResponse")
        .is_a(w.lookup("hn::GenLabelled"))
        .set(Flex { axis: FlexAxis::Column, gap: question_heading_gap, align: Align::Stretch, justify: Justify::Start, wrap: false })
        .set(Size { w: Sizing::GROW, h: Sizing::FIT });

    w.prefab("hn::GenQuestionField")
        .is_a(w.lookup("hn::GenInputBox"))
        .set(Size { w: Sizing::GROW, h: Sizing::fixed(question_field_h) })
        .set(Padding { l: question_option_pad, r: question_option_pad, t: 0.0, b: 0.0 });

    let q_actions = w
        .prefab("hn::GenQuestionActions")
        .is_a(w.lookup("ui::Row"))
        .set(Flex { axis: FlexAxis::Row, gap: question_action_gap, align: Align::Center, justify: Justify::End, wrap: false })
        .set(Size { w: Sizing::GROW, h: Sizing::FIT });
    q_actions.child("hint").is_a(q_detail).set(tone_ink_faint);
    q_actions
        .child("submit")
        .is_a(w.lookup("hn::GenButtonAccent"))
        .set(Size {
            w: Sizing { kind: SizeKind::Fit, value: 0.0, min: question_submit_min_w, max: 0.0 },
            h: Sizing::fixed(question_submit_h),
        })
        .set(Padding { l: question_option_pad, r: question_option_pad, t: 0.0, b: 0.0 });

    let q_receipt = w
        .prefab("hn::GenQuestionReceipt")
        .is_a(w.lookup("ui::Column"))
        .set(Flex { axis: FlexAxis::Column, gap: question_receipt_gap, align: Align::Stretch, justify: Justify::Start, wrap: false })
        .set(Size { w: Sizing::GROW, h: Sizing::FIT });
    q_receipt.child("question").is_a(q_detail);
    q_receipt
        .child("answer")
        .is_a(w.lookup("ui::Words"))
        .set(tone_ink_strong)
        .set(TextStyle {
            size: question_label_size,
            line: question_label_line,
            role: 0,
            bold: 0,
            weight: weight_label,
            ..TextStyle::default()
        })
        .set(Size { w: Sizing::GROW, h: Sizing::FIT });
    q_receipt
        .child("status")
        .is_a(w.lookup("ui::Line"))
        .set(tone_ink_faint)
        .set(Text { s: ScriptString::from("Answered") })
        .set(TextStyle { size: question_eyebrow_size, line: question_eyebrow_line, role: 0, bold: 0, ..TextStyle::default() });
}

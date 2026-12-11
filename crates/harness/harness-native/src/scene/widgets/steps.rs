//! Turn step prefabs (`hn::Step*`, `hn::StepKind.*`, ported from `scene/widgets/steps.flecs`).

use crate::look::HoverShow;
use harness_native_flecs::prelude::*;
use harness_native_ui_input_api::{Action, Cursor, Pointer, Pressable, Tooltip};
use harness_native_ui_layout_api::{Align, AlignSelf, FixedSize, Flex, FlexAxis, Justify, Padding, Size, Sizing};
use harness_native_ui_look_api::{Fill, HoverLook, PressLook, Shape, TextStyle};
use harness_native_ui_text_api::Icon;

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
    let tone_ink = w.var::<Fill>("tone_ink");
    let tone_ink_muted = w.var::<Fill>("tone_ink_muted");
    let tone_ink_faint = w.var::<Fill>("tone_ink_faint");
    let tone_error = w.var::<Fill>("tone_error");
    let tone_clear = w.var::<Fill>("tone_clear");
    let tone_hover = w.var::<Fill>("tone_hover");
    let tone_press = w.var::<Fill>("tone_press");
    let tone_accent = w.var::<Fill>("tone_accent");

    let chat_line_word_gap = tok(w, "chat_line_word_gap");
    let chat_tool_h = tok(w, "chat_tool_h");
    let chat_line_pad = tok(w, "chat_line_pad");
    let chat_line_icon = tok(w, "chat_line_icon");
    let size_body = tok(w, "size_body");
    let size_caption = tok(w, "size_caption");
    let chat_line_chevron = tok(w, "chat_line_chevron");
    let radius_control = tok(w, "radius_control");
    let chat_tally_gap = tok(w, "chat_tally_gap");
    let chat_tally_between = tok(w, "chat_tally_between");
    let block_size = tok(w, "block_size");
    let chat_line_inset = tok(w, "chat_line_inset");

    let step_kind = w.prefab("hn::StepKind");
    for (name, glyph) in [
        ("exec", "\u{EA85}"),
        ("read", "\u{EA7B}"),
        ("edit", "\u{EA73}"),
        ("write", "\u{EA7F}"),
        ("delete", "\u{EA81}"),
        ("search", "\u{EA6D}"),
        ("list", "\u{EB17}"),
        ("build", "\u{EB29}"),
        ("net", "\u{EB01}"),
        ("sql", "\u{EACE}"),
        ("spawn", "\u{EB44}"),
        ("skill", "\u{EAA4}"),
        ("wait", "\u{EA82}"),
        ("cell", "\u{EB2C}"),
        ("tool", "\u{EB6D}"),
    ] {
        step_kind.child(name).set(Icon { glyph: ScriptString::from(glyph) });
    }

    let step_look = w
        .prefab("hn::StepLook")
        .is_a(w.lookup("ui::Row"))
        .set(Flex { axis: FlexAxis::Row, gap: chat_line_word_gap, align: Align::Center, justify: Justify::Start, wrap: false })
        .set(Size { w: Sizing::FIT, h: Sizing::fixed(chat_tool_h) })
        .set(AlignSelf { align: Align::Start })
        .set(Padding { l: chat_line_pad, r: chat_line_pad, t: 0.0, b: 0.0 });
    step_look
        .child("icon")
        .is_a(w.lookup("ui::Symbol"))
        .set(tone_ink_muted)
        .set(Size { w: Sizing::fixed(chat_line_icon), h: Sizing::fixed(chat_line_icon) });
    step_look
        .child("words")
        .is_a(w.lookup("ui::Lead"))
        .set(tone_ink_muted)
        .set(TextStyle { size: size_body, line: 16.0, role: 0, bold: 0, ..TextStyle::default() });

    let step_mark = w
        .prefab("hn::StepMark")
        .is_a(w.lookup("ui::Node"))
        .set(tone_error)
        .set(Shape { radius: 2.5, n: 4.0, border: 0.0, feather: 0.0 })
        .set(Size { w: Sizing::fixed(5.0), h: Sizing::fixed(5.0) })
        .set(Cursor { shape: Pointer::Arrow });

    let step_chevron = w
        .prefab("hn::StepChevron")
        .is_a(w.lookup("ui::Symbol"))
        .set(tone_ink_muted)
        .set(HoverShow { row: 0, keep: false, away: false })
        .set(Size { w: Sizing::fixed(chat_line_chevron), h: Sizing::fixed(chat_line_chevron) });

    w.prefab("hn::StepPress")
        .is_a(step_look)
        .add(Pressable::id())
        .set(Action { name: ScriptString::default() })
        .set(Cursor { shape: Pointer::Arrow })
        .set(tone_clear)
        .set(Shape { radius: radius_control, n: 4.0, border: 0.0, feather: 0.0 })
        .set(hover_of(tone_hover, 0.0, -1.0))
        .set(press_of(tone_press));

    let step_tally = w
        .prefab("hn::StepTally")
        .is_a(w.lookup("ui::Row"))
        .set(Flex { axis: FlexAxis::Row, gap: chat_tally_gap, align: Align::Center, justify: Justify::Start, wrap: false })
        .set(Size { w: Sizing::FIT, h: Sizing::FIT });
    step_tally
        .child("icon")
        .is_a(w.lookup("ui::Symbol"))
        .set(tone_ink_faint)
        .set(Size { w: Sizing::fixed(chat_line_icon), h: Sizing::fixed(chat_line_icon) });
    step_tally
        .child("n")
        .is_a(w.lookup("ui::Line"))
        .set(tone_ink_faint)
        .set(FixedSize { h: true, v: false })
        .set(TextStyle { size: size_caption, line: 14.0, role: 0, bold: 0, ..TextStyle::default() });

    let step_sum = w
        .prefab("hn::StepSum")
        .is_a(w.lookup("ui::Row"))
        .add(Pressable::id())
        .set(Action { name: ScriptString::default() })
        .set(Cursor { shape: Pointer::Arrow })
        .set(tone_clear)
        .set(Shape { radius: radius_control, n: 4.0, border: 0.0, feather: 0.0 })
        .set(hover_of(tone_hover, 0.0, -1.0))
        .set(press_of(tone_press))
        .set(Flex { axis: FlexAxis::Row, gap: chat_line_word_gap, align: Align::Center, justify: Justify::Start, wrap: false })
        .set(Size { w: Sizing::FIT, h: Sizing::fixed(chat_tool_h) })
        .set(AlignSelf { align: Align::Start })
        .set(Padding { l: chat_line_pad, r: chat_line_pad, t: 0.0, b: 0.0 });
    step_sum
        .child("items")
        .is_a(w.lookup("ui::Row"))
        .set(Flex { axis: FlexAxis::Row, gap: chat_tally_between, align: Align::Center, justify: Justify::Start, wrap: false })
        .set(Size { w: Sizing::FIT, h: Sizing::FIT });

    let step_line = w
        .prefab("hn::StepLine")
        .is_a(w.lookup("ui::Column"))
        .set(Flex { axis: FlexAxis::Column, gap: 0.0, align: Align::Stretch, justify: Justify::Start, wrap: false })
        .set(Size { w: Sizing::GROW, h: Sizing::FIT })
        .set(Padding { l: 0.0, r: 0.0, t: 1.0, b: 1.0 });
    step_line.child("guide").is_a(w.lookup("hn::ChatGuideOff"));
    let sl_head = step_line.child("head").is_a(step_sum);
    sl_head.child("chevron").is_a(step_chevron);

    let step_line_live = w
        .prefab("hn::StepLineLive")
        .is_a(w.lookup("ui::Row"))
        .set(Flex { axis: FlexAxis::Row, gap: 0.0, align: Align::Center, justify: Justify::Start, wrap: false })
        .set(Size { w: Sizing::GROW, h: Sizing::FIT })
        .set(Padding { l: 0.0, r: 0.0, t: 6.0, b: 2.0 });
    step_line_live.child("guide").is_a(w.lookup("hn::ChatGuideOff"));
    let live_head = step_line_live
        .child("head")
        .is_a(w.lookup("ui::Row"))
        .add(Pressable::id())
        .set(Action { name: ScriptString::default() })
        .set(Cursor { shape: Pointer::Arrow })
        .set(Flex { axis: FlexAxis::Row, gap: 0.0, align: Align::Center, justify: Justify::Start, wrap: false })
        .set(Size { w: Sizing::FIT, h: Sizing::fixed(block_size) });
    live_head.child("block").is_a(w.lookup("ui::Block"));
    step_line_live.child("room").is_a(w.lookup("ui::Spacer"));
    let tuck = step_line_live
        .child("tuck")
        .is_a(w.lookup("ui::IconButton"))
        .set(Action { name: ScriptString::from("chat:tuck") })
        .set(Tooltip { text: ScriptString::from("Tuck away until this is done") })
        .set(AlignSelf { align: Align::Center })
        .set(Size { w: Sizing::fixed(24.0), h: Sizing::fixed(24.0) });
    tuck.child("icon")
        .is_a(w.lookup("ui::Symbol"))
        .set(Icon { glyph: ScriptString::from("\u{EABA}") })
        .set(Size { w: Sizing::fixed(14.0), h: Sizing::fixed(14.0) });

    let step_line_failed = w.prefab("hn::StepLineFailed").is_a(step_line);
    let slf_head = step_line_failed.child("head").is_a(step_sum);
    let slf_items = slf_head.child("items");
    let slf_mark = slf_head.child("mark").is_a(step_mark);
    let slf_chevron = slf_head.child("chevron").is_a(step_chevron);
    slf_head.set_child_order(&[*slf_items.id(), *slf_mark.id(), *slf_chevron.id()]);

    let step_out = w
        .prefab("hn::StepOut")
        .is_a(w.lookup("ui::Column"))
        .set(Flex { axis: FlexAxis::Column, gap: 2.0, align: Align::Stretch, justify: Justify::Start, wrap: false })
        .set(Size { w: Sizing::GROW, h: Sizing::FIT })
        .set(Padding { l: chat_line_inset, r: 0.0, t: 1.0, b: 1.0 });
    step_out.child("guide").is_a(w.lookup("hn::ChatGuide"));

    let step_head = w.prefab("hn::StepHead").is_a(step_out);
    step_head.child("line").is_a(step_look);

    let step_head_failed = w.prefab("hn::StepHeadFailed").is_a(step_out);
    let shf_line = step_head_failed.child("line").is_a(step_look);
    shf_line.child("mark").is_a(step_mark);
    shf_line
        .child("why")
        .is_a(w.lookup("ui::Lead"))
        .set(tone_ink_muted)
        .set(TextStyle { size: size_body, line: 16.0, role: 0, bold: 0, ..TextStyle::default() });

    let step_page = w.prefab("hn::StepPage").is_a(step_out);
    let sp_line = step_page.child("line").is_a(step_look);
    sp_line
        .child("link")
        .is_a(w.lookup("ui::Lead"))
        .add(Pressable::id())
        .set(Action { name: ScriptString::default() })
        .set(Cursor { shape: Pointer::Hand })
        .set(tone_accent)
        .set(TextStyle { size: size_body, line: 16.0, role: 0, bold: 0, ..TextStyle::default() });
    sp_line
        .child("path")
        .is_a(w.lookup("ui::Lead"))
        .set(tone_ink_muted)
        .set(TextStyle { size: size_caption, line: 14.0, role: 0, bold: 0, ..TextStyle::default() });

    let step_file = w.prefab("hn::StepFile").is_a(step_out);
    let sf_line = step_file.child("line").is_a(step_look);
    sf_line
        .child("chip")
        .is_a(w.lookup("hn::GenFileRef"))
        .add(Pressable::id())
        .set(Action { name: ScriptString::default() });

    let step_result = w
        .prefab("hn::StepResult")
        .is_a(w.lookup("ui::Column"))
        .set(Flex { axis: FlexAxis::Column, gap: 0.0, align: Align::Start, justify: Justify::Start, wrap: false })
        .set(Size { w: Sizing::GROW, h: Sizing::FIT });
    step_result
        .child("title")
        .is_a(w.lookup("ui::Lead"))
        .add(Pressable::id())
        .set(Action { name: ScriptString::default() })
        .set(Cursor { shape: Pointer::Hand })
        .set(tone_accent)
        .set(TextStyle { size: size_body, line: 18.0, role: 0, bold: 0, ..TextStyle::default() });
    step_result
        .child("host")
        .is_a(w.lookup("ui::Line"))
        .set(tone_ink_muted)
        .set(TextStyle { size: size_caption, line: 14.0, role: 0, bold: 0, ..TextStyle::default() });

    let step_results = w.prefab("hn::StepResults").is_a(step_out);
    step_results
        .child("list")
        .is_a(w.lookup("ui::ResultList"))
        .set(Flex { axis: FlexAxis::Column, gap: 4.0, align: Align::Stretch, justify: Justify::Start, wrap: false });
    step_results
        .child("foot")
        .is_a(w.lookup("ui::Line"))
        .is_a(w.lookup("Faint"))
        .set(TextStyle { size: size_caption, line: 14.0, role: 0, bold: 0, ..TextStyle::default() });

    let step_results_query = w
        .prefab("hn::StepResultsQuery")
        .is_a(step_out)
        .set(Padding { l: chat_line_inset, r: 0.0, t: 4.0, b: 2.0 });
    step_results_query
        .child("query")
        .is_a(w.lookup("ui::Line"))
        .set(tone_ink_muted)
        .set(TextStyle { size: size_caption, line: 14.0, role: 0, bold: 0, ..TextStyle::default() });
    step_results_query
        .child("list")
        .is_a(w.lookup("ui::ResultList"))
        .set(Flex { axis: FlexAxis::Column, gap: 4.0, align: Align::Stretch, justify: Justify::Start, wrap: false });
    step_results_query
        .child("foot")
        .is_a(w.lookup("ui::Line"))
        .is_a(w.lookup("Faint"))
        .set(TextStyle { size: size_caption, line: 14.0, role: 0, bold: 0, ..TextStyle::default() });

    let step_text = w.prefab("hn::StepText").is_a(step_out);
    step_text
        .child("text")
        .is_a(w.lookup("ui::Words"))
        .set(tone_ink)
        .set(TextStyle { size: size_body, line: 19.0, role: 0, bold: 0, ..TextStyle::default() });

    w.prefab("hn::StepCode").is_a(w.lookup("hn::ChatOutput"));

    let step_value = w.prefab("hn::StepValue").is_a(step_out);
    let sv_head = step_value
        .child("head")
        .is_a(w.lookup("ui::Row"))
        .set(Flex { axis: FlexAxis::Row, gap: chat_line_word_gap, align: Align::Center, justify: Justify::Start, wrap: false })
        .set(Size { w: Sizing::FIT, h: Sizing::fixed(chat_tool_h) })
        .set(AlignSelf { align: Align::Start })
        .set(Padding { l: chat_line_pad, r: chat_line_pad, t: 0.0, b: 0.0 })
        .add(Pressable::id())
        .set(Action { name: ScriptString::default() })
        .set(Cursor { shape: Pointer::Arrow })
        .set(tone_clear)
        .set(Shape { radius: radius_control, n: 4.0, border: 0.0, feather: 0.0 })
        .set(hover_of(tone_hover, 0.0, -1.0))
        .set(press_of(tone_press));
    sv_head
        .child("words")
        .is_a(w.lookup("ui::Lead"))
        .set(tone_ink_muted)
        .set(TextStyle { size: size_body, line: 16.0, role: 0, bold: 0, ..TextStyle::default() });
    sv_head.child("chevron").is_a(step_chevron);

    w.prefab("hn::StepGrid").is_a(w.lookup("hn::ChatGrid"));

    let step_fail = w.prefab("hn::StepFail").is_a(step_out);
    let fail_line = step_fail
        .child("line")
        .is_a(w.lookup("ui::Row"))
        .set(Flex { axis: FlexAxis::Row, gap: 6.0, align: Align::Center, justify: Justify::Start, wrap: false })
        .set(Size { w: Sizing::GROW, h: Sizing::FIT })
        .set(Padding { l: chat_line_pad, r: 0.0, t: 2.0, b: 2.0 });
    fail_line.child("mark").is_a(step_mark);
    fail_line
        .child("why")
        .is_a(w.lookup("ui::Words"))
        .set(tone_ink_muted)
        .set(TextStyle { size: size_body, line: 18.0, role: 0, bold: 0, ..TextStyle::default() });

    let step_note = w.prefab("hn::StepNote").is_a(step_out);
    step_note
        .child("text")
        .is_a(w.lookup("ui::Line"))
        .is_a(w.lookup("Faint"))
        .set(Padding { l: chat_line_pad, r: 0.0, t: 0.0, b: 0.0 })
        .set(TextStyle { size: size_caption, line: 14.0, role: 0, bold: 0, ..TextStyle::default() });
}

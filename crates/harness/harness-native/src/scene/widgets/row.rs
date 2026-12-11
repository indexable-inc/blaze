//! Row indent helper and `hn::Hang` tree disclosure template (ported from `scene/widgets/row.flecs`).

use crate::app::script::ClickAct;
use crate::look::Disclose;
use harness_native_flecs::prelude::*;
use harness_native_ui_input_api::{Focusable, Hoverable, Pressable};
use harness_native_ui_layout_api::{Align, Flex, FlexAxis, Justify, Overlay, Padding, Size, Sizing};
use harness_native_ui_look_api::Fill;
use harness_native_ui_text_api::{Icon, Mark};

/// Where a tree row's chevron gutter starts: in by its depth.
#[must_use]
pub(crate) fn indent(depth: i32, pad: f32, step: f32) -> f32 {
    pad + depth as f32 * step
}

static HANG_PROPS: &[PropDef] = &[
    PropDef { name: "obj", kind: PropKind::Uint, default: Prop::Uint(0) },
    PropDef { name: "name", kind: PropKind::Str, default: Prop::Str("") },
    PropDef { name: "selected", kind: PropKind::Bool, default: Prop::Bool(false) },
    PropDef { name: "depth", kind: PropKind::Int, default: Prop::Int(0) },
    PropDef { name: "kids", kind: PropKind::Bool, default: Prop::Bool(false) },
    PropDef { name: "open", kind: PropKind::Bool, default: Prop::Bool(false) },
    PropDef { name: "mark", kind: PropKind::Str, default: Prop::Str("") },
];

fn ensure_is_a(e: EntityView<'_>, base: EntityView<'_>) {
    if !e.owns((flecs::IsA::ID, base)) {
        e.is_a(base);
    }
}

fn apply_hang(e: EntityView<'_>, props: &PropValues) {
    let w = e.world();
    let tree_pad = w.var::<f32>("tree_pad");
    let tree_guides = w.var::<i32>("tree_guides");
    let indent_step = w.var::<f32>("indent_step");
    let tree_guide_w = w.var::<f32>("tree_guide_w");
    let tree_gutter = w.var::<f32>("tree_gutter");
    let tree_chevron = w.var::<f32>("tree_chevron");
    let tree_mark = w.var::<f32>("tree_mark");

    let tone_guide = w.var::<Fill>("tone_guide");
    let tone_clear = w.var::<Fill>("tone_clear");
    let tone_ink_muted = w.var::<Fill>("tone_ink_muted");
    let tone_error = w.var::<Fill>("tone_error");

    let ui_row = w.lookup("ui::Row");
    let ui_node = w.lookup("ui::Node");
    let ui_icon = w.lookup("ui::Icon");
    let ui_symbol = w.lookup("ui::Symbol");

    let obj = props.u64("obj");
    let depth = props.i32("depth");
    let kids = props.bool("kids");
    let open = props.bool("open");
    let mark = props.str("mark");

    ensure_is_a(e, ui_row);
    e.add(Overlay::id())
        .set(Flex { axis: FlexAxis::Row, gap: 0.0, align: Align::Stretch, justify: Justify::Start, wrap: false })
        .set(Padding { l: tree_pad, r: 0.0, t: 0.0, b: 0.0 });

    for i in 0..tree_guides {
        let g = e.child(&format!("g{i}"));
        ensure_is_a(g, ui_row);
        g.set(Flex { axis: FlexAxis::Row, gap: 0.0, align: Align::Stretch, justify: Justify::Center, wrap: false })
            .set(Size {
                w: Sizing::fixed(if depth > i { indent_step } else { 0.0 }),
                h: Sizing::GROW,
            });
        let line = g.child("line");
        ensure_is_a(line, ui_node);
        line.set(Size { w: Sizing::fixed(tree_guide_w), h: Sizing::GROW })
            .set(if depth > i { tone_guide } else { tone_clear });
    }

    let disclose = e.child("disclose");
    ensure_is_a(disclose, ui_row);
    disclose
        .set(Flex { axis: FlexAxis::Row, gap: 0.0, align: Align::Center, justify: Justify::Center, wrap: false })
        .set(Size { w: Sizing::fixed(tree_gutter), h: Sizing::GROW })
        .set(Padding { l: 0.0, r: 0.0, t: 0.0, b: 0.0 })
        .set(ClickAct { action: ScriptString::from(format!("toggle:{obj}")) });

    if kids {
        disclose.add(Pressable::id()).add(Hoverable::id()).add(Focusable::id());
    } else {
        if disclose.has(Pressable::id()) {
            disclose.remove(Pressable::id());
        }
        if disclose.has(Hoverable::id()) {
            disclose.remove(Hoverable::id());
        }
        if disclose.has(Focusable::id()) {
            disclose.remove(Focusable::id());
        }
    }

    let icon = disclose.child("icon");
    ensure_is_a(icon, ui_icon);
    let chevron_sz = if kids { tree_chevron } else { 0.0 };
    icon.set(Size { w: Sizing::fixed(chevron_sz), h: Sizing::fixed(chevron_sz) })
        .set(Mark { name: ScriptString::from("chevron") })
        .set(Disclose { open })
        .set(if kids { tone_ink_muted } else { tone_clear });

    let done = disclose.child("done");
    ensure_is_a(done, ui_symbol);
    if !kids && mark == "fail" {
        done.set(Icon { glyph: ScriptString::from("\u{EA76}") })
            .set(tone_error)
            .set(Size { w: Sizing::fixed(tree_mark), h: Sizing::fixed(tree_mark) });
    } else {
        done.set(Icon { glyph: ScriptString::from("") })
            .set(tone_clear)
            .set(Size { w: Sizing::fixed(0.0), h: Sizing::fixed(0.0) });
    }
}

pub fn build(w: WorldRef<'_>) {
    w.define_template("hn::Hang", HANG_PROPS, apply_hang);
}

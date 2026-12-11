//! Pane list row native template `hn::PaneRow` (ported from `scene/widgets/panes.flecs`).

use harness_native_flecs::prelude::*;
use harness_native_ui_input_api::{Action, Pressable};
use harness_native_ui_layout_api::{Align, Flex, FlexAxis, Justify, Padding, Size, Sizing};
use harness_native_ui_look_api::{Fill, HoverLook, PressLook, Shape, TextStyle};
use harness_native_ui_text_api::Text;

static PANE_ROW_PROPS: &[PropDef] = &[
    PropDef { name: "obj", kind: PropKind::Uint, default: Prop::Uint(0) },
    PropDef { name: "name", kind: PropKind::Str, default: Prop::Str("") },
    PropDef { name: "selected", kind: PropKind::Bool, default: Prop::Bool(false) },
    PropDef { name: "depth", kind: PropKind::Int, default: Prop::Int(0) },
    PropDef { name: "kids", kind: PropKind::Bool, default: Prop::Bool(false) },
    PropDef { name: "open", kind: PropKind::Bool, default: Prop::Bool(false) },
    PropDef { name: "id", kind: PropKind::Str, default: Prop::Str("") },
    PropDef { name: "state", kind: PropKind::Str, default: Prop::Str("") },
    PropDef { name: "meta", kind: PropKind::Str, default: Prop::Str("") },
];

fn ensure_is_a(e: EntityView<'_>, base: EntityView<'_>) {
    if !e.owns((flecs::IsA::ID, base)) {
        e.is_a(base);
    }
}

fn apply_pane_row(e: EntityView<'_>, props: &PropValues) {
    let w = e.world();
    let radius_control = w.var::<f32>("radius_control");
    let size_caption = w.var::<f32>("size_caption");

    let tone_selection = w.var::<Fill>("tone_selection");
    let tone_clear = w.var::<Fill>("tone_clear");
    let tone_hover = w.var::<Fill>("tone_hover");
    let tone_press = w.var::<Fill>("tone_press");
    let tone_success = w.var::<Fill>("tone_success");
    let tone_warning = w.var::<Fill>("tone_warning");
    let tone_error = w.var::<Fill>("tone_error");
    let tone_ink_faint = w.var::<Fill>("tone_ink_faint");

    let obj = props.u64("obj");
    let name_str = props.str("name");
    let selected = props.bool("selected");
    let id_str = props.str("id");
    let state = props.str("state");
    let meta_str = props.str("meta");

    let ui_words = w.lookup("ui::Words");
    let faint = w.lookup("Faint");
    let ink = w.lookup("Ink");

    ensure_is_a(e, w.lookup("ui::Row"));
    e.add(Pressable::id())
        .set(Action { name: ScriptString::from(format!("select:{obj}")) })
        .set(if selected { tone_selection } else { tone_clear })
        .set(Shape { radius: radius_control, n: 4.0, border: 0.0, feather: 0.0 })
        .set(HoverLook { dark: tone_hover.dark, light: tone_hover.light, pad: 0.0, radius: -1.0 })
        .set(PressLook { dark: tone_press.dark, light: tone_press.light })
        .set(Flex { axis: FlexAxis::Row, gap: 8.0, align: Align::Center, justify: Justify::Start, wrap: false })
        .set(Size { w: Sizing::GROW, h: Sizing::fixed(24.0) })
        .set(Padding { l: 8.0, r: 8.0, t: 0.0, b: 0.0 });

    let dot = e.child("dot");
    ensure_is_a(dot, w.lookup("hn::Dot"));
    dot.set(match state {
        "running" => tone_success,
        "lost" => tone_warning,
        "failed" => tone_error,
        _ => tone_ink_faint,
    });

    let id = e.child("id");
    ensure_is_a(id, ui_words);
    ensure_is_a(id, faint);
    id.set(TextStyle { size: size_caption, line: 14.0, role: 9, bold: 0, ..TextStyle::default() })
        .set(Text { s: ScriptString::from(id_str) });

    let name = e.child("name");
    ensure_is_a(name, ui_words);
    ensure_is_a(name, ink);
    name.set(TextStyle { size: size_caption, line: 14.0, role: 9, bold: 0, ..TextStyle::default() })
        .set(Text { s: ScriptString::from(name_str) });

    let spacer = e.child("spacer");
    ensure_is_a(spacer, w.lookup("ui::Spacer"));

    let meta = e.child("meta");
    ensure_is_a(meta, ui_words);
    ensure_is_a(meta, faint);
    meta.set(TextStyle { size: size_caption, line: 14.0, role: 0, bold: 0, ..TextStyle::default() })
        .set(Text { s: ScriptString::from(meta_str) });
}

pub fn build(w: WorldRef<'_>) {
    w.define_template("hn::PaneRow", PANE_ROW_PROPS, apply_pane_row);
}

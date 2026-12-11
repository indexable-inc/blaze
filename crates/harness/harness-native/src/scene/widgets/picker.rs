//! New-object picker row native template (`hn::PickRow`, ported from `scene/widgets/picker.flecs`).

use harness_native_flecs::prelude::*;
use harness_native_ui_input_api::Action;
use harness_native_ui_layout_api::{Size, Sizing};
use harness_native_ui_look_api::{Fill, TextStyle};
use harness_native_ui_text_api::{Icon, Mark, Text};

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

static PICK_ROW_PROPS: &[PropDef] = &[
    PropDef { name: "obj", kind: PropKind::Uint, default: Prop::Uint(0) },
    PropDef { name: "name", kind: PropKind::Str, default: Prop::Str("") },
    PropDef { name: "selected", kind: PropKind::Bool, default: Prop::Bool(false) },
    PropDef { name: "depth", kind: PropKind::Int, default: Prop::Int(0) },
    PropDef { name: "kids", kind: PropKind::Bool, default: Prop::Bool(false) },
    PropDef { name: "open", kind: PropKind::Bool, default: Prop::Bool(false) },
    PropDef { name: "kind", kind: PropKind::Str, default: Prop::Str("shell") },
    PropDef { name: "hint", kind: PropKind::Str, default: Prop::Str("") },
    PropDef { name: "cap", kind: PropKind::Str, default: Prop::Str("") },
];

fn ensure_is_a(e: EntityView<'_>, base: EntityView<'_>) {
    if !e.owns((flecs::IsA::ID, base)) {
        e.is_a(base);
    }
}

fn apply_pick_row(e: EntityView<'_>, props: &PropValues) {
    let w = e.world();
    let picker_mark = tok(w, "picker_mark");
    let size_body = tok(w, "size_body");
    let size_caption = tok(w, "size_caption");
    let weight_row = tok_i32(w, "weight_row");

    let obj = props.u64("obj");
    let name = props.str("name");
    let selected = props.bool("selected");
    let kind = props.str("kind");
    let hint = props.str("hint");
    let cap_str = props.str("cap");

    ensure_is_a(e, w.lookup("hn::PickRowLook"));
    e.set(Action { name: ScriptString::from(format!("pal:{obj}")) });

    let glyph = e.child("glyph");
    ensure_is_a(glyph, w.lookup("ui::Symbol"));
    glyph.set(Size { w: Sizing::fixed(picker_mark), h: Sizing::fixed(picker_mark) });

    let kind_path = match kind {
        "claude" => "hn::Kind::claude",
        "codex" => "hn::Kind::codex",
        "cursor" => "hn::Kind::cursor",
        "shell" => "hn::Kind::shell",
        _ => "hn::Kind::other",
    };
    if let Some(k) = w.try_lookup(kind_path) {
        if let Some(fill) = k.try_cloned::<&Fill>() {
            glyph.set(fill);
        }
        if let Some(mark) = k.try_cloned::<&Mark>() {
            glyph.remove(Icon::id());
            glyph.set(mark);
        } else if let Some(icon) = k.try_cloned::<&Icon>() {
            glyph.remove(Mark::id());
            glyph.set(icon);
        }
    }

    let name_node = e.child("name");
    ensure_is_a(name_node, w.lookup("ui::Lead"));
    ensure_is_a(name_node, w.lookup("Strong"));
    name_node
        .set(TextStyle { size: size_body, line: 16.0, role: 0, bold: 0, weight: weight_row, ..TextStyle::default() })
        .set(Text { s: ScriptString::from(name) });

    let spacer = e.child("spacer");
    ensure_is_a(spacer, w.lookup("ui::Spacer"));

    let hint_node = e.child("hint");
    ensure_is_a(hint_node, w.lookup("ui::Line"));
    ensure_is_a(hint_node, w.lookup("Faint"));
    hint_node
        .set(TextStyle { size: size_caption, line: 14.0, role: 0, bold: 0, ..TextStyle::default() })
        .set(Text { s: ScriptString::from(hint) });

    if !cap_str.is_empty() {
        let cap = e.child("cap");
        ensure_is_a(cap, w.lookup("hn::Keycap"));
        cap.child("label").set(Text { s: ScriptString::from(cap_str) });
    } else if let Some(cap) = e.lookup_child("cap") {
        cap.destruct();
    }

    if selected {
        let pill = e.child("pill");
        ensure_is_a(pill, w.lookup("hn::PickPill"));
    } else if let Some(pill) = e.lookup_child("pill") {
        pill.destruct();
    }
}

pub fn build(w: WorldRef<'_>) {
    w.define_template("hn::PickRow", PICK_ROW_PROPS, apply_pick_row);
}

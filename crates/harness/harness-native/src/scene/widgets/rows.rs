//! Sidebar row native templates: `hn::ObjRow`, `hn::RunRow`, and `hn::ArchiveRow`
//! (ported from `scene/widgets/rows.flecs`).

use super::row::indent;
use crate::app::script::ClickAct;
use crate::look::HoverShow;
use harness_native_flecs::prelude::*;
use harness_native_ui_input_api::{Action, Tooltip};
use harness_native_ui_layout_api::{Align, FixedSize, Flex, FlexAxis, Justify, Overlay, Padding, Size, Sizing};
use harness_native_ui_look_api::{Edge, Fill, Inks, TextStyle};
use harness_native_ui_text_api::{Icon, Text};

static OBJ_ROW_PROPS: &[PropDef] = &[
    PropDef { name: "obj", kind: PropKind::Uint, default: Prop::Uint(0) },
    PropDef { name: "name", kind: PropKind::Str, default: Prop::Str("") },
    PropDef { name: "selected", kind: PropKind::Bool, default: Prop::Bool(false) },
    PropDef { name: "depth", kind: PropKind::Int, default: Prop::Int(0) },
    PropDef { name: "kids", kind: PropKind::Bool, default: Prop::Bool(false) },
    PropDef { name: "open", kind: PropKind::Bool, default: Prop::Bool(false) },
    PropDef { name: "look", kind: PropKind::Str, default: Prop::Str("rest") },
    PropDef { name: "under", kind: PropKind::Str, default: Prop::Str("") },
    PropDef { name: "mark", kind: PropKind::Str, default: Prop::Str("") },
    PropDef { name: "meta", kind: PropKind::Str, default: Prop::Str("") },
    PropDef { name: "why", kind: PropKind::Str, default: Prop::Str("") },
    PropDef { name: "hint", kind: PropKind::Str, default: Prop::Str("") },
    PropDef { name: "focus", kind: PropKind::Bool, default: Prop::Bool(false) },
    PropDef { name: "edit", kind: PropKind::Bool, default: Prop::Bool(false) },
    PropDef { name: "menu", kind: PropKind::Bool, default: Prop::Bool(false) },
];

static RUN_ROW_PROPS: &[PropDef] = &[
    PropDef { name: "obj", kind: PropKind::Uint, default: Prop::Uint(0) },
    PropDef { name: "name", kind: PropKind::Str, default: Prop::Str("") },
    PropDef { name: "selected", kind: PropKind::Bool, default: Prop::Bool(false) },
    PropDef { name: "depth", kind: PropKind::Int, default: Prop::Int(0) },
    PropDef { name: "kids", kind: PropKind::Bool, default: Prop::Bool(false) },
    PropDef { name: "open", kind: PropKind::Bool, default: Prop::Bool(false) },
    PropDef { name: "look", kind: PropKind::Str, default: Prop::Str("rest") },
    PropDef { name: "mark", kind: PropKind::Str, default: Prop::Str("") },
    PropDef { name: "busy", kind: PropKind::Bool, default: Prop::Bool(false) },
    PropDef { name: "alarm", kind: PropKind::Bool, default: Prop::Bool(false) },
    PropDef { name: "meta", kind: PropKind::Str, default: Prop::Str("") },
    PropDef { name: "keep", kind: PropKind::Bool, default: Prop::Bool(false) },
    PropDef { name: "focus", kind: PropKind::Bool, default: Prop::Bool(false) },
    PropDef { name: "menu", kind: PropKind::Bool, default: Prop::Bool(false) },
];

static ARCHIVE_ROW_PROPS: &[PropDef] = &[
    PropDef { name: "obj", kind: PropKind::Uint, default: Prop::Uint(0) },
    PropDef { name: "name", kind: PropKind::Str, default: Prop::Str("") },
    PropDef { name: "selected", kind: PropKind::Bool, default: Prop::Bool(false) },
    PropDef { name: "depth", kind: PropKind::Int, default: Prop::Int(0) },
    PropDef { name: "kids", kind: PropKind::Bool, default: Prop::Bool(false) },
    PropDef { name: "open", kind: PropKind::Bool, default: Prop::Bool(false) },
];

fn ensure_is_a(e: EntityView<'_>, base: EntityView<'_>) -> bool {
    if e.owns((flecs::IsA::ID, base)) {
        false
    } else {
        e.is_a(base);
        true
    }
}

fn keep_child_order(parent: EntityView<'_>, preferred: &[&str]) {
    let mut order = Vec::new();
    for name in preferred {
        if let Some(c) = parent.lookup_child(name) {
            order.push(*c.id());
        }
    }
    parent.each_child(|c| {
        let id = *c.id();
        if !order.contains(&id) {
            order.push(id);
        }
    });
    let _ = parent.set_child_order(&order);
}

fn apply_obj_row(e: EntityView<'_>, props: &PropValues) {
    let w = e.world();
    let tree_row_h = w.var::<f32>("tree_row_h");
    let tree_pad = w.var::<f32>("tree_pad");
    let indent_step = w.var::<f32>("indent_step");
    let tree_gutter = w.var::<f32>("tree_gutter");
    let tree_pad_r = w.var::<f32>("tree_pad_r");
    let tree_gap = w.var::<f32>("tree_gap");
    let size_row = w.var::<f32>("size_row");
    let line_row = w.var::<f32>("line_row");
    let weight_tree_on = w.var::<i32>("weight_tree_on");
    let weight_tree = w.var::<i32>("weight_tree");
    let tree_under_gap = w.var::<f32>("tree_under_gap");
    let tree_under_dot = w.var::<f32>("tree_under_dot");

    let tone_ink_strong = w.var::<Fill>("tone_ink_strong");
    let tone_ink_muted = w.var::<Fill>("tone_ink_muted");
    let tone_ink = w.var::<Fill>("tone_ink");
    let tone_ink_faint = w.var::<Fill>("tone_ink_faint");
    let tone_accent = w.var::<Fill>("tone_accent");
    let tone_clear = w.var::<Fill>("tone_clear");
    let tone_well = w.var::<Fill>("tone_well");
    let tone_selection_focus = w.var::<Fill>("tone_selection_focus");
    let tone_selection = w.var::<Fill>("tone_selection");

    let obj = props.u64("obj");
    let name_str = props.str("name");
    let selected = props.bool("selected");
    let depth = props.i32("depth");
    let kids = props.bool("kids");
    let open = props.bool("open");
    let look = props.str("look");
    let under_str = props.str("under");
    let mark = props.str("mark");
    let meta_str = props.str("meta");
    let why = props.str("why");
    let hint_str = props.str("hint");
    let focus = props.bool("focus");
    let edit = props.bool("edit");
    let menu = props.bool("menu");

    let row_look = w.lookup("hn::TreeRowLook");
    ensure_is_a(e, row_look);
    e.set(Flex { axis: FlexAxis::Row, gap: 0.0, align: Align::Center, justify: Justify::Start, wrap: false })
        .set(Action { name: ScriptString::from(format!("select:{obj}")) })
        .set(Size { w: Sizing::GROW, h: Sizing::fixed(tree_row_h) })
        .set(Padding { l: indent(depth, tree_pad, indent_step) + tree_gutter, r: tree_pad_r, t: 0.0, b: 0.0 });

    let hang = e.child("hang");
    if let Some(tmpl) = w.try_lookup("hn::Hang") {
        let _ = hang.set_props(
            tmpl.id(),
            &[
                ("obj", Prop::Uint(obj)),
                ("depth", Prop::Int(i64::from(depth))),
                ("kids", Prop::Bool(kids)),
                ("open", Prop::Bool(open)),
                ("mark", Prop::Str(mark)),
            ],
        );
    }

    let kind_icon = e.child("kind_icon");
    ensure_is_a(kind_icon, w.lookup("hn::tree::Kind"));

    let name = e.child("name");
    ensure_is_a(name, w.lookup("hn::tree::Head"));
    name.set(Text { s: ScriptString::from(name_str) })
        .set(Padding { l: 0.0, r: tree_gap, t: 0.0, b: 0.0 })
        .set(Tooltip { text: ScriptString::from(why) });
    if look == "on" {
        name.set(tone_ink_strong).set(TextStyle {
            size: size_row,
            line: line_row,
            role: 0,
            bold: 0,
            weight: weight_tree_on,
            ..TextStyle::default()
        });
    } else {
        name.set(if look == "done" { tone_ink_muted } else { tone_ink }).set(TextStyle {
            size: size_row,
            line: line_row,
            role: 0,
            bold: 0,
            weight: weight_tree,
            ..TextStyle::default()
        });
    }

    let spacer = e.child("spacer");
    ensure_is_a(spacer, w.lookup("ui::Spacer"));

    let mut under_inserted = false;
    if !under_str.is_empty() {
        let had_under = e.lookup_child("under").is_some();
        let under = e.child("under");
        ensure_is_a(under, w.lookup("ui::Row"));
        under
            .set(Padding { l: 0.0, r: tree_gap, t: 0.0, b: 0.0 })
            .set(Flex { axis: FlexAxis::Row, gap: tree_under_gap, align: Align::Center, justify: Justify::End, wrap: false })
            .set(FixedSize { h: true, v: false })
            .set(Tooltip { text: ScriptString::from(format!("{under_str} at work under it")) });
        let dot = under.child("dot");
        ensure_is_a(dot, w.lookup("ui::Symbol"));
        dot.set(Size { w: Sizing::fixed(tree_under_dot), h: Sizing::fixed(tree_under_dot) })
            .set(Icon { glyph: ScriptString::from("\u{EB8A}") })
            .set(tone_ink_faint);
        let count = under.child("count");
        ensure_is_a(count, w.lookup("hn::tree::Trail"));
        count.set(Text { s: ScriptString::from(under_str) });
        under_inserted = !had_under;
    } else if let Some(under) = e.lookup_child("under") {
        under.destruct();
    }

    let meta = e.child("meta");
    ensure_is_a(meta, w.lookup("hn::tree::Trail"));
    meta.set(Text { s: ScriptString::from(meta_str) })
        .set(Tooltip { text: ScriptString::from(why) })
        .set(Padding { l: 0.0, r: if meta_str.is_empty() { 0.0 } else { tree_gap }, t: 0.0, b: 0.0 })
        .set(if hint_str.is_empty() {
            HoverShow { row: 0, keep: true, away: false }
        } else {
            HoverShow { row: 0, keep: false, away: true }
        });

    let keys = e.child("keys");
    ensure_is_a(keys, w.lookup("ui::Row"));
    keys.add(Overlay::id())
        .set(Flex { axis: FlexAxis::Row, gap: 0.0, align: Align::Center, justify: Justify::End, wrap: false })
        .set(Padding { l: 0.0, r: tree_pad_r, t: 0.0, b: 0.0 });
    let hint = keys.child("hint");
    ensure_is_a(hint, w.lookup("hn::tree::Trail"));
    hint.set(Text { s: ScriptString::from(hint_str) })
        .set(HoverShow { row: 0, keep: false, away: false });

    let ring = e.child("ring");
    ensure_is_a(ring, w.lookup("hn::RowMenuMark"));
    ring.child("plate").set(if menu {
        Edge { dark: tone_accent.dark, light: tone_accent.light }
    } else {
        Edge { dark: tone_clear.dark, light: tone_clear.light }
    });

    if selected {
        let pill = e.child("pill");
        ensure_is_a(pill, w.lookup("hn::Selection"));
        pill.child("plate").set(if edit {
            tone_well
        } else if focus {
            tone_selection_focus
        } else {
            tone_selection
        });
    } else if let Some(pill) = e.lookup_child("pill") {
        pill.destruct();
    }

    if under_inserted {
        keep_child_order(e, &["hang", "kind_icon", "name", "spacer", "under", "meta", "keys", "ring", "pill"]);
    }
}

fn apply_run_row(e: EntityView<'_>, props: &PropValues) {
    let w = e.world();
    let tree_run_h = w.var::<f32>("tree_run_h");
    let tree_pad = w.var::<f32>("tree_pad");
    let indent_step = w.var::<f32>("indent_step");
    let tree_gutter = w.var::<f32>("tree_gutter");
    let tree_pad_r = w.var::<f32>("tree_pad_r");

    let tone_ink_strong = w.var::<Fill>("tone_ink_strong");
    let tone_ink = w.var::<Fill>("tone_ink");
    let tone_ink_muted = w.var::<Fill>("tone_ink_muted");
    let tone_error = w.var::<Fill>("tone_error");
    let tone_ink_faint = w.var::<Fill>("tone_ink_faint");
    let tone_accent = w.var::<Fill>("tone_accent");
    let tone_clear = w.var::<Fill>("tone_clear");
    let tone_selection_focus = w.var::<Fill>("tone_selection_focus");
    let tone_selection = w.var::<Fill>("tone_selection");

    let obj = props.u64("obj");
    let name_str = props.str("name");
    let selected = props.bool("selected");
    let depth = props.i32("depth");
    let kids = props.bool("kids");
    let open = props.bool("open");
    let look = props.str("look");
    let mark = props.str("mark");
    let busy = props.bool("busy");
    let alarm = props.bool("alarm");
    let meta_str = props.str("meta");
    let keep = props.bool("keep");
    let focus = props.bool("focus");
    let menu = props.bool("menu");

    ensure_is_a(e, w.lookup("hn::TreeRowLook"));
    e.set(Action { name: ScriptString::from(format!("select:{obj}")) })
        .set(Size { w: Sizing::GROW, h: Sizing::fixed(tree_run_h) })
        .set(Padding { l: indent(depth, tree_pad, indent_step) + tree_gutter, r: tree_pad_r, t: 0.0, b: 0.0 });

    let hang = e.child("hang");
    if let Some(tmpl) = w.try_lookup("hn::Hang") {
        let _ = hang.set_props(
            tmpl.id(),
            &[
                ("obj", Prop::Uint(obj)),
                ("depth", Prop::Int(i64::from(depth))),
                ("kids", Prop::Bool(kids)),
                ("open", Prop::Bool(open)),
                ("mark", Prop::Str(mark)),
            ],
        );
    }

    let kind_icon = e.child("kind_icon");
    ensure_is_a(kind_icon, w.lookup("hn::tree::CmdKind"));

    let name = e.child("name");
    ensure_is_a(name, w.lookup("hn::tree::Cmd"));
    name.set(Text { s: ScriptString::from(name_str) }).set(if look == "on" {
        tone_ink_strong
    } else if busy {
        tone_ink
    } else {
        tone_ink_muted
    });

    let spacer = e.child("spacer");
    ensure_is_a(spacer, w.lookup("ui::Spacer"));

    let meta = e.child("meta");
    ensure_is_a(meta, w.lookup("hn::tree::Trail"));
    meta.set(Text { s: ScriptString::from(meta_str) })
        .set(if alarm { tone_error } else { tone_ink_faint })
        .set(HoverShow { row: 0, keep, away: false });

    let ring = e.child("ring");
    ensure_is_a(ring, w.lookup("hn::RowMenuMark"));
    ring.child("plate").set(if menu {
        Edge { dark: tone_accent.dark, light: tone_accent.light }
    } else {
        Edge { dark: tone_clear.dark, light: tone_clear.light }
    });

    if selected {
        let pill = e.child("pill");
        ensure_is_a(pill, w.lookup("hn::Selection"));
        pill.child("plate").set(if focus { tone_selection_focus } else { tone_selection });
    } else if let Some(pill) = e.lookup_child("pill") {
        pill.destruct();
    }
}

fn apply_archive_row(e: EntityView<'_>, props: &PropValues) {
    let w = e.world();
    let tree_icon = w.var::<f32>("tree_icon");
    let tone_ink_strong = w.var::<Fill>("tone_ink_strong");
    let tone_ink_muted = w.var::<Fill>("tone_ink_muted");

    let selected = props.bool("selected");

    ensure_is_a(e, w.lookup("ui::IconButton"));
    e.set(Tooltip { text: ScriptString::from("Archive") })
        .set(if selected {
            Inks { rest: tone_ink_strong, hover: tone_ink_strong }
        } else {
            Inks { rest: tone_ink_muted, hover: tone_ink_strong }
        })
        .set(ClickAct { action: ScriptString::from("archive:open") });

    let icon = e.child("icon");
    if ensure_is_a(icon, w.lookup("ui::Symbol")) {
        icon.set(Icon { glyph: ScriptString::from("") });
    }
    icon.set(Size { w: Sizing::fixed(tree_icon), h: Sizing::fixed(tree_icon) });
}

pub fn build(w: WorldRef<'_>) {
    w.define_template("hn::ObjRow", OBJ_ROW_PROPS, apply_obj_row);
    w.define_template("hn::RunRow", RUN_ROW_PROPS, apply_run_row);
    w.define_template("hn::ArchiveRow", ARCHIVE_ROW_PROPS, apply_archive_row);
}

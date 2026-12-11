//! Context meter popover native templates (ported from `scene/widgets/context.flecs`).

use harness_native_flecs::prelude::*;
use harness_native_ui_layout_api::{Align, Flex, FlexAxis, Justify, Overlay, Padding, Size, Sizing};
use harness_native_ui_look_api::{Fill, Shape, TextStyle};
use harness_native_ui_motion_api::Pose;
use harness_native_ui_text_api::{Text, Vector};

fn tok(w: WorldRef<'_>, name: &str) -> f32 {
    w.try_var::<f32>(name)
        .or_else(|| w.try_var::<f64>(name).map(|v| v as f32))
        .or_else(|| w.try_var::<i32>(name).map(|v| v as f32))
        .unwrap_or_else(|| panic!("missing numeric token {name}"))
}

fn context_ink(w: WorldRef<'_>, ink: &str) -> Fill {
    match ink {
        "s1" => w.var::<Fill>("tone_series1"),
        "s2" => w.var::<Fill>("tone_series2"),
        "s3" => w.var::<Fill>("tone_series3"),
        "s4" => w.var::<Fill>("tone_series4"),
        "s5" => w.var::<Fill>("tone_series5"),
        "s6" => w.var::<Fill>("tone_series6"),
        "s7" => w.var::<Fill>("tone_series7"),
        "s8" => w.var::<Fill>("tone_series8"),
        "rest" => w.var::<Fill>("tone_ink_faint"),
        _ => w.var::<Fill>("tone_clear"),
    }
}

static INK_PROPS: &[PropDef] = &[
    PropDef { name: "ink", kind: PropKind::Str, default: Prop::Str("") },
];

static HEAD_PROPS: &[PropDef] = &[
    PropDef { name: "used", kind: PropKind::Str, default: Prop::Str("") },
    PropDef { name: "window", kind: PropKind::Str, default: Prop::Str("") },
    PropDef { name: "pct", kind: PropKind::Str, default: Prop::Str("") },
];

static SLICE_PROPS: &[PropDef] = &[
    PropDef { name: "d", kind: PropKind::Str, default: Prop::Str("") },
    PropDef { name: "ink", kind: PropKind::Str, default: Prop::Str("") },
    PropDef { name: "dim", kind: PropKind::Bool, default: Prop::Bool(false) },
];

static ROW_PROPS: &[PropDef] = &[
    PropDef { name: "name", kind: PropKind::Str, default: Prop::Str("") },
    PropDef { name: "tokens", kind: PropKind::Str, default: Prop::Str("") },
    PropDef { name: "share", kind: PropKind::Str, default: Prop::Str("") },
    PropDef { name: "ink", kind: PropKind::Str, default: Prop::Str("") },
    PropDef { name: "split", kind: PropKind::Bool, default: Prop::Bool(false) },
    PropDef { name: "estimate", kind: PropKind::Bool, default: Prop::Bool(false) },
];

static FOOT_PROPS: &[PropDef] = &[
    PropDef { name: "cache", kind: PropKind::Str, default: Prop::Str("") },
    PropDef { name: "how", kind: PropKind::Str, default: Prop::Str("") },
];

fn ensure_is_a(e: EntityView<'_>, base: EntityView<'_>) {
    if !e.owns((flecs::IsA::ID, base)) {
        e.is_a(base);
    }
}

fn apply_ink(e: EntityView<'_>, props: &PropValues) {
    let w = e.world();
    e.set(context_ink(w, props.str("ink")));
}

fn apply_head(e: EntityView<'_>, props: &PropValues) {
    let w = e.world();
    let chat_ctx_row_h = tok(w, "chat_ctx_row_h");
    let size_chat_status = tok(w, "size_chat_status");
    let line_chat_status = tok(w, "line_chat_status");

    ensure_is_a(e, w.lookup("ui::Row"));
    e.set(Flex { axis: FlexAxis::Row, gap: 0.0, align: Align::Center, justify: Justify::Start, wrap: false })
        .set(Size { w: Sizing::GROW, h: Sizing::fixed(chat_ctx_row_h) });

    let title = e.child("title");
    ensure_is_a(title, w.lookup("ui::Line"));
    ensure_is_a(title, w.lookup("Strong"));
    title
        .set(Text { s: ScriptString::from("Context") })
        .set(TextStyle { size: size_chat_status, line: line_chat_status, role: 0, bold: 1, ..TextStyle::default() });

    let spacer = e.child("spacer");
    ensure_is_a(spacer, w.lookup("ui::Spacer"));

    let used = props.str("used");
    let window = props.str("window");
    let pct = props.str("pct");
    let total_text = if window.is_empty() {
        format!("{used} tokens")
    } else {
        format!("{used} of {window} \u{00B7} {pct}")
    };

    let total = e.child("total");
    ensure_is_a(total, w.lookup("ui::Line"));
    ensure_is_a(total, w.lookup("Muted"));
    total
        .set(TextStyle { size: size_chat_status, line: line_chat_status, role: 0, bold: 0, ..TextStyle::default() })
        .set(Text { s: ScriptString::from(total_text) });
}

fn apply_slice(e: EntityView<'_>, props: &PropValues) {
    let w = e.world();
    let d = props.str("d");
    let ink = props.str("ink");
    let dim = props.bool("dim");
    let fade = if dim { tok(w, "chat_ctx_dim") } else { 0.0 };

    ensure_is_a(e, w.lookup("ui::Node"));
    e.add(Overlay::id())
        .set(context_ink(w, ink))
        .set(Vector {
            d: ScriptString::from(d),
            view_x: 0.0,
            view_y: 0.0,
            view_w: 100.0,
            view_h: 100.0,
            stroke_w: 0.0,
            ..Vector::default()
        })
        .set(Pose { dx: 0.0, dy: 0.0, shrink: 0.0, fade, cut: 0.0 });
}

fn apply_row(e: EntityView<'_>, props: &PropValues) {
    let w = e.world();
    let chat_ctx_row_h = tok(w, "chat_ctx_row_h");
    let chat_ctx_dot = tok(w, "chat_ctx_dot");
    let chat_ctx_dot_gap = tok(w, "chat_ctx_dot_gap");
    let chat_ctx_share_w = tok(w, "chat_ctx_share_w");
    let size_chat_status = tok(w, "size_chat_status");
    let line_chat_status = tok(w, "line_chat_status");

    let name_str = props.str("name");
    let tokens_str = props.str("tokens");
    let share_str = props.str("share");
    let ink = props.str("ink");
    let split = props.bool("split");
    let estimate = props.bool("estimate");

    let name_fill = if split { w.var::<Fill>("tone_ink_muted") } else { w.var::<Fill>("tone_ink_strong") };
    let tokens_fill = if split { w.var::<Fill>("tone_ink_muted") } else { w.var::<Fill>("tone_ink") };
    let tokens_text = if estimate {
        ScriptString::from(format!("\u{2248} {tokens_str}"))
    } else {
        ScriptString::from(tokens_str)
    };

    ensure_is_a(e, w.lookup("ui::Row"));
    e.set(Flex { axis: FlexAxis::Row, gap: 0.0, align: Align::Center, justify: Justify::Start, wrap: false })
        .set(Size { w: Sizing::GROW, h: Sizing::fixed(chat_ctx_row_h) });

    let dot = e.child("dot");
    ensure_is_a(dot, w.lookup("ui::Node"));
    dot.set(Shape { radius: chat_ctx_dot / 2.0, n: 4.0, border: 0.0, feather: 0.0 })
        .set(Size { w: Sizing::fixed(chat_ctx_dot), h: Sizing::fixed(chat_ctx_dot) })
        .set(context_ink(w, ink));

    let lead = e.child("lead");
    ensure_is_a(lead, w.lookup("ui::Node"));
    lead.set(Size { w: Sizing::fixed(chat_ctx_dot_gap), h: Sizing::fixed(1.0) });

    let name = e.child("name");
    ensure_is_a(name, w.lookup("ui::Lead"));
    name.set(Text { s: ScriptString::from(name_str) })
        .set(TextStyle { size: size_chat_status, line: line_chat_status, role: 0, bold: 0, ..TextStyle::default() })
        .set(name_fill);

    let spacer = e.child("spacer");
    ensure_is_a(spacer, w.lookup("ui::Spacer"));

    let tokens = e.child("tokens");
    ensure_is_a(tokens, w.lookup("ui::Line"));
    tokens
        .set(TextStyle { size: size_chat_status, line: line_chat_status, role: 0, bold: 0, ..TextStyle::default() })
        .set(Text { s: tokens_text })
        .set(tokens_fill);

    let share = e.child("share");
    ensure_is_a(share, w.lookup("ui::Row"));
    share
        .set(Flex { axis: FlexAxis::Row, gap: 0.0, align: Align::Center, justify: Justify::End, wrap: false })
        .set(Size { w: Sizing::fixed(chat_ctx_share_w), h: Sizing::FIT });

    let words = share.child("words");
    ensure_is_a(words, w.lookup("ui::Line"));
    ensure_is_a(words, w.lookup("Faint"));
    words
        .set(Text { s: ScriptString::from(share_str) })
        .set(TextStyle { size: size_chat_status, line: line_chat_status, role: 0, bold: 0, ..TextStyle::default() });
}

fn apply_foot(e: EntityView<'_>, props: &PropValues) {
    let w = e.world();
    let chat_ctx_foot_gap = tok(w, "chat_ctx_foot_gap");
    let chat_ctx_foot_pad = tok(w, "chat_ctx_foot_pad");
    let size_caption = tok(w, "size_caption");

    ensure_is_a(e, w.lookup("ui::Column"));
    e.set(Flex { axis: FlexAxis::Column, gap: chat_ctx_foot_gap, align: Align::Stretch, justify: Justify::Start, wrap: false })
        .set(Size { w: Sizing::GROW, h: Sizing::FIT })
        .set(Padding { l: 0.0, r: 0.0, t: chat_ctx_foot_pad, b: 0.0 });

    let cache = e.child("cache");
    ensure_is_a(cache, w.lookup("ui::Line"));
    ensure_is_a(cache, w.lookup("Muted"));
    cache
        .set(Text { s: ScriptString::from(props.str("cache")) })
        .set(TextStyle { size: size_caption, line: 14.0, role: 0, bold: 0, ..TextStyle::default() });

    let how = e.child("how");
    ensure_is_a(how, w.lookup("ui::Words"));
    ensure_is_a(how, w.lookup("Faint"));
    how.set(Text { s: ScriptString::from(props.str("how")) })
        .set(TextStyle { size: size_caption, line: 14.0, role: 0, bold: 0, ..TextStyle::default() });
}

pub fn build(w: WorldRef<'_>) {
    w.define_template("hn::ChatContextInk", INK_PROPS, apply_ink);
    w.define_template("hn::ChatContextHead", HEAD_PROPS, apply_head);
    w.define_template("hn::ChatContextSlice", SLICE_PROPS, apply_slice);
    w.define_template("hn::ChatContextRow", ROW_PROPS, apply_row);
    w.define_template("hn::ChatContextFoot", FOOT_PROPS, apply_foot);
}

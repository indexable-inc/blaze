//! F3 debug stats overlay native template `hn::Stats` (ported from `scene/widgets/stats.flecs`).

use crate::app::stats::StatsSpark;
use harness_native_flecs::prelude::*;
use harness_native_ui_layout_api::{Align, Flex, FlexAxis, Justify, Overlay, Padding, Size, Sizing};
use harness_native_ui_look_api::{Fill, Shape, TextStyle};
use harness_native_ui_text_api::Text;

static STATS_PROPS: &[PropDef] = &[
    PropDef { name: "top", kind: PropKind::Float, default: Prop::Float(0.0) },
    PropDef { name: "fps", kind: PropKind::Float, default: Prop::Float(0.0) },
    PropDef { name: "frames", kind: PropKind::Float, default: Prop::Float(0.0) },
    PropDef { name: "cpu", kind: PropKind::Float, default: Prop::Float(0.0) },
    PropDef { name: "cpu50", kind: PropKind::Float, default: Prop::Float(0.0) },
    PropDef { name: "cpu99", kind: PropKind::Float, default: Prop::Float(0.0) },
    PropDef { name: "gpu", kind: PropKind::Float, default: Prop::Float(0.0) },
    PropDef { name: "gpu50", kind: PropKind::Float, default: Prop::Float(0.0) },
    PropDef { name: "gpu99", kind: PropKind::Float, default: Prop::Float(0.0) },
    PropDef { name: "state", kind: PropKind::Str, default: Prop::Str("") },
    PropDef { name: "asked", kind: PropKind::Float, default: Prop::Float(0.0) },
    PropDef { name: "why", kind: PropKind::Str, default: Prop::Str("") },
    PropDef { name: "ents", kind: PropKind::Float, default: Prop::Float(0.0) },
    PropDef { name: "nodes", kind: PropKind::Float, default: Prop::Float(0.0) },
    PropDef { name: "laid", kind: PropKind::Float, default: Prop::Float(0.0) },
    PropDef { name: "panels", kind: PropKind::Float, default: Prop::Float(0.0) },
    PropDef { name: "glyphs", kind: PropKind::Float, default: Prop::Float(0.0) },
    PropDef { name: "sprites", kind: PropKind::Float, default: Prop::Float(0.0) },
    PropDef { name: "atlas", kind: PropKind::Float, default: Prop::Float(0.0) },
    PropDef { name: "glyph_hit", kind: PropKind::Str, default: Prop::Str("") },
    PropDef { name: "shape_hit", kind: PropKind::Str, default: Prop::Str("") },
    PropDef { name: "term", kind: PropKind::Str, default: Prop::Str("") },
    PropDef { name: "cols", kind: PropKind::Float, default: Prop::Float(0.0) },
    PropDef { name: "rows", kind: PropKind::Float, default: Prop::Float(0.0) },
    PropDef { name: "cw", kind: PropKind::Float, default: Prop::Float(0.0) },
    PropDef { name: "ch", kind: PropKind::Float, default: Prop::Float(0.0) },
    PropDef { name: "sb", kind: PropKind::Float, default: Prop::Float(0.0) },
    PropDef { name: "pty_rate", kind: PropKind::Str, default: Prop::Str("") },
    PropDef { name: "pty_total", kind: PropKind::Str, default: Prop::Str("") },
    PropDef { name: "link", kind: PropKind::Str, default: Prop::Str("") },
    PropDef { name: "rtt", kind: PropKind::Str, default: Prop::Str("") },
    PropDef { name: "pid", kind: PropKind::Str, default: Prop::Str("") },
    PropDef { name: "rss", kind: PropKind::Str, default: Prop::Str("") },
    PropDef { name: "pointer", kind: PropKind::Str, default: Prop::Str("") },
];

fn ensure_is_a(e: EntityView<'_>, base: EntityView<'_>) {
    if !e.owns((flecs::IsA::ID, base)) {
        e.is_a(base);
    }
}

fn apply_stats(e: EntityView<'_>, props: &PropValues) {
    let w = e.world();
    let radius_stats = w.var::<f32>("radius_stats");
    let size_stats = w.var::<f32>("size_stats");
    let line_stats = w.var::<f32>("line_stats");

    let tone_stats_plate = w.var::<Fill>("tone_stats_plate");
    let tone_stats_ink = w.var::<Fill>("tone_stats_ink");
    let tone_stats_bar = w.var::<Fill>("tone_stats_bar");
    let tone_stats_hot = w.var::<Fill>("tone_stats_hot");

    let ui_column = w.lookup("ui::Column");
    let ui_words = w.lookup("ui::Words");
    let ui_node = w.lookup("ui::Node");

    let top = props.f32("top");
    let fps = props.f64("fps");
    let frames = props.f64("frames");
    let cpu = props.f64("cpu");
    let cpu50 = props.f64("cpu50");
    let cpu99 = props.f64("cpu99");
    let gpu = props.f64("gpu");
    let gpu50 = props.f64("gpu50");
    let gpu99 = props.f64("gpu99");
    let state = props.str("state");
    let asked = props.f64("asked");
    let why = props.str("why");
    let ents = props.f64("ents");
    let nodes = props.f64("nodes");
    let laid = props.f64("laid");
    let panels = props.f64("panels");
    let glyphs = props.f64("glyphs");
    let sprites = props.f64("sprites");
    let atlas = props.f64("atlas");
    let glyph_hit = props.str("glyph_hit");
    let shape_hit = props.str("shape_hit");
    let term = props.str("term");
    let cols = props.f64("cols");
    let rows = props.f64("rows");
    let cw = props.f64("cw");
    let ch = props.f64("ch");
    let sb = props.f64("sb");
    let pty_rate = props.str("pty_rate");
    let pty_total = props.str("pty_total");
    let link = props.str("link");
    let rtt = props.str("rtt");
    let pid = props.str("pid");
    let rss = props.str("rss");
    let pointer = props.str("pointer");

    ensure_is_a(e, ui_column);
    e.add(Overlay::id())
        .set(Flex { axis: FlexAxis::Column, gap: 0.0, align: Align::End, justify: Justify::Start, wrap: false })
        .set(Padding { l: 0.0, r: 10.0, t: 8.0 + top, b: 0.0 });

    let plate = e.child("plate");
    ensure_is_a(plate, ui_column);
    plate
        .set(tone_stats_plate)
        .set(Shape { radius: radius_stats, n: 4.0, border: 0.0, feather: 0.0 })
        .set(Size { w: Sizing::FIT, h: Sizing::FIT })
        .set(Flex { axis: FlexAxis::Column, gap: 6.0, align: Align::Start, justify: Justify::Start, wrap: false })
        .set(Padding { l: 9.0, r: 9.0, t: 7.0, b: 8.0 });

    let head = format!(
        "fps   {fps:>5.0} now  {frames:>5.0} in 1s\n\
         cpu   {cpu:>5.2} ms  p50 {cpu50:>5.2}  p99 {cpu99:>5.2}\n\
         gpu   {gpu:>5.2} ms  p50 {gpu50:>5.2}  p99 {gpu99:>5.2}\n\
         state {state}  ({asked:.0} of {frames:.0} frames asked for in 1s)\n\
         why   {why}\n\
         ecs  {ents:.0} entities  {nodes:.0} nodes  {laid:.0} laid\n\
         draw  {panels:.0} panels  {glyphs:.0} glyphs  {sprites:.0} sprites\n\
         atlas {atlas:.1}% full  glyph hit {glyph_hit}  shape hit {shape_hit}"
    );
    let tail = format!(
        "link  {link}  rtt {rtt}  harnessd {pid}\n\
         mem   rss {rss}\n\
         ptr   {pointer}"
    );
    let caption = if cols > 0.0 {
        format!(
            "{head}\n\
             term  {term} {cols:.0}x{rows:.0}  cell {cw:.0}x{ch:.0}px  sb {sb:.0}\n\
             pty   {pty_rate}/s  ({pty_total} total)\n\
             {tail}"
        )
    } else {
        format!("{head}\nterm  -\n{tail}")
    };

    let text = plate.child("text");
    ensure_is_a(text, ui_words);
    text.set(tone_stats_ink)
        .set(TextStyle { size: size_stats, line: line_stats, role: 9, bold: 0, ..TextStyle::default() })
        .set(Text { s: ScriptString::from(caption) });

    let spark = plate.child("spark");
    ensure_is_a(spark, ui_node);
    spark
        .set(StatsSpark { budget_ms: 16.67 })
        .set(tone_stats_bar)
        .set(Size { w: Sizing::fixed(240.0), h: Sizing::fixed(26.0) });
    spark.child("hot").set(tone_stats_hot);
}

pub fn build(w: WorldRef<'_>) {
    w.define_template("hn::Stats", STATS_PROPS, apply_stats);
}

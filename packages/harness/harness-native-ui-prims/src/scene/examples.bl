//! SwiftUI-vocabulary example prefabs and `swiftui_gallery` (ported from `scene/examples/*.flecs`).

use super::{
    drawing, edge, fill, fit, fit_bounds, fixed, flex_col, flex_row, grow, grow_w, icon, mark, pad, shape, size, text,
    text_style, var_f32,
};
use harness_native_api::Lit;
use harness_native_flecs::prelude::*;
use harness_native_ui_browser_api::BrowserView;
use harness_native_ui_layout_api::{
    Align, AlignSelf, AlignmentGuide, Aspect, Background, FixedSize, Flex, FlexAxis, Grid, GridColumn, GridColumns,
    Justify, LayoutPriority, Lazy, LazyStack, Overlay, SafeAreaInset, SafeAreaPadding, ScrollState,
};
use harness_native_ui_look_api::Sheen;
use harness_native_ui_motion_api::{Animate, FromEdge, MatchedGeometry, Transition, TransitionKind};
use harness_native_ui_node_api::Clip;
use harness_native_ui_text_api::{PixelBlock, TextEdit, Truncate, TruncateMode};

pub(crate) fn build(w: WorldRef<'_>) {
    build_card(w);
    build_grid(w);
    build_lazy(w);
    build_align(w);
    build_truncate(w);
    build_compose(w);
    build_motion(w);
    build_stack(w);
    build_table(w);
    build_bubble(w);
    build_scroller(w);
    build_menu(w);
    build_search_menu(w);
    build_level(w);
    build_browser(w);
    build_art(w);
    build_sheen(w);
    build_block(w);
    build_swiftui_gallery(w);
}

fn build_card(w: WorldRef<'_>) {
    let ui_box = w.lookup("ui::Box");
    let ui_node = w.lookup("ui::Node");
    let ui_row = w.lookup("ui::Row");
    let ui_line = w.lookup("ui::Line");
    let accent = w.lookup("Accent");

    let tone_accent_wash = fill(w, "tone_accent_wash");
    let tone_accent = fill(w, "tone_accent");
    let size_caption = var_f32(w, "size_caption");

    w.prefab("ex::Card")
        .is_a(ui_box)
        .set(flex_col(10.0, Align::Start, Justify::Start))
        .set(size(grow(), fit()))
        .set(pad(14.0, 14.0, 12.0, 14.0));

    let ex_plate = w
        .prefab("ex::Plate")
        .is_a(ui_node)
        .set(tone_accent_wash)
        .set(shape(7.0, 4.0, 0.0, 0.0));

    let pill = w
        .prefab("ex::Pill")
        .is_a(ui_row)
        .set(flex_row(0.0, Align::Center, Justify::Center))
        .set(pad(7.0, 7.0, 2.0, 2.0));
    pill.child("bg").is_a(ex_plate).add(Background::id());
    pill.child("words")
        .is_a(ui_line)
        .is_a(accent)
        .set(text("badge"))
        .set(text_style(size_caption, 15.0, 0, 1, 0));

    w.prefab("ex::Outline")
        .is_a(ui_node)
        .set(edge(tone_accent))
        .set(shape(7.0, 4.0, 1.0, 0.0));
}

fn build_grid(w: WorldRef<'_>) {
    let ex_card = w.lookup("ex::Card");
    let ex_pill = w.lookup("ex::Pill");
    let ui_label = w.lookup("ui::Label");
    let ui_grid = w.lookup("ui::Grid");
    let ui_grid_col = w.lookup("ui::GridColumn");
    let ui_grid_row = w.lookup("ui::GridRow");
    let ui_divider = w.lookup("ui::Divider");
    let ui_words = w.lookup("ui::Words");
    let ui_symbol = w.lookup("ui::Symbol");
    let ui_adaptive_grid = w.lookup("ui::AdaptiveGrid");
    let accent = w.lookup("Accent");

    let demo = w.prefab("ex::GridDemo").is_a(ex_card);
    demo.child("label")
        .is_a(ui_label)
        .set(text("GRID, GRIDROW, GRIDCOLUMN"));
    let table = demo
        .child("table")
        .is_a(ui_grid)
        .set(Grid { hgap: 16.0, vgap: 6.0, align: Align::Start, valign: Align::Center });
    table.child("c0").is_a(ui_grid_col);
    table
        .child("c1")
        .is_a(ui_grid_col)
        .set(GridColumn { align: Align::End, w: fit() });
    table
        .child("c2")
        .is_a(ui_grid_col)
        .set(GridColumn { align: Align::Center, w: fit() });

    let head = table.child("head").is_a(ui_grid_row);
    head.child("a").is_a(ui_label).set(text("SESSION"));
    head.child("b").is_a(ui_label).set(text("RUNS"));
    head.child("c").is_a(ui_label).set(text("STATE"));

    table.child("rule").is_a(ui_divider);

    let r1 = table.child("r1").is_a(ui_grid_row);
    r1.child("a").is_a(ui_words).set(text("hydra"));
    r1.child("b").is_a(ui_words).set(text("128"));
    r1.child("c")
        .is_a(ui_symbol)
        .is_a(accent)
        .set(icon("\u{2713}"));

    let r2 = table.child("r2").is_a(ui_grid_row);
    r2.child("a").is_a(ui_words).set(text("fold-lane"));
    r2.child("b").is_a(ui_words).set(text("7"));
    r2.child("c").is_a(ui_symbol).set(icon("\u{2715}"));

    let r3 = table.child("r3").is_a(ui_grid_row);
    r3.child("a").is_a(ui_words).set(text("swiftui"));
    r3.child("b").is_a(ui_words).set(text("12 004"));
    r3.child("c")
        .is_a(ui_symbol)
        .is_a(accent)
        .set(icon("\u{2713}"));

    let adaptive = w.prefab("ex::AdaptiveDemo").is_a(ex_card);
    adaptive
        .child("label")
        .is_a(ui_label)
        .set(text("GRIDCOLUMNS MIN 52, MAX 80"));
    let tiles = adaptive
        .child("tiles")
        .is_a(ui_adaptive_grid)
        .set(GridColumns { min: 52.0, max: 80.0 })
        .set(flex_col(6.0, Align::Stretch, Justify::Start));
    for (name, label) in [
        ("t1", "1"),
        ("t2", "2"),
        ("t3", "3"),
        ("t4", "4"),
        ("t5", "5"),
        ("t6", "6"),
        ("t7", "7"),
        ("t8", "8"),
        ("t9", "9"),
        ("t10", "10"),
    ] {
        let tile = tiles
            .child(name)
            .is_a(ex_pill)
            .set(size(grow(), fixed(26.0)));
        tile.child("words").set(text(label));
    }
}

fn build_lazy(w: WorldRef<'_>) {
    let ex_card = w.lookup("ex::Card");
    let ui_label = w.lookup("ui::Label");
    let ui_words = w.lookup("ui::Words");
    let ui_scroll = w.lookup("ui::Scroll");
    let ui_lazy_col = w.lookup("ui::LazyColumn");
    let muted = w.lookup("Muted");

    let demo = w.prefab("ex::LazyDemo").is_a(ex_card);
    demo.child("label")
        .is_a(ui_label)
        .set(text("LAZY 10 000 ROWS"));
    demo.child("status")
        .is_a(ui_words)
        .is_a(muted)
        .set(text(""));
    let scroll = demo
        .child("scroll")
        .is_a(ui_scroll)
        .set(ScrollState { x: 0.0, y: 182000.0 })
        .set(size(grow(), fixed(132.0)));
    scroll
        .child("rows")
        .is_a(ui_lazy_col)
        .set(Lazy { count: 10000, row: 22.0, overscan: 2 });
}

fn build_align(w: WorldRef<'_>) {
    let ex_card = w.lookup("ex::Card");
    let ex_pill = w.lookup("ex::Pill");
    let ui_label = w.lookup("ui::Label");
    let ui_row = w.lookup("ui::Row");
    let ui_col = w.lookup("ui::Column");
    let ui_words = w.lookup("ui::Words");
    let strong = w.lookup("Strong");
    let muted = w.lookup("Muted");
    let size_caption = var_f32(w, "size_caption");

    let baseline = w.prefab("ex::BaselineDemo").is_a(ex_card);
    baseline
        .child("label")
        .is_a(ui_label)
        .set(text("ALIGN FIRSTBASELINE VS CENTER"));
    for (name, align) in [("base", Align::FirstBaseline), ("centre", Align::Center)] {
        let row = baseline
            .child(name)
            .is_a(ui_row)
            .set(flex_row(6.0, align, Justify::Start));
        row.child("big")
            .is_a(ui_words)
            .is_a(strong)
            .set(text("42"))
            .set(text_style(56.0, 64.0, 0, 1, 0));
        row.child("small")
            .is_a(ui_words)
            .is_a(muted)
            .set(text("runs today"))
            .set(text_style(size_caption, 14.0, 0, 0, 0));
        row.child("mid")
            .is_a(ui_words)
            .set(text("since nine hundred"))
            .set(text_style(13.0, 16.0, 0, 0, 0))
            .set(size(fixed(64.0), fit()));
    }

    let align_self = w.prefab("ex::AlignSelfDemo").is_a(ex_card);
    align_self
        .child("label")
        .is_a(ui_label)
        .set(text("ALIGNSELF, ALIGNMENTGUIDE"));
    let col = align_self
        .child("col")
        .is_a(ui_col)
        .set(flex_col(6.0, Align::Start, Justify::Start))
        .set(size(grow(), fit()));
    col.child("a")
        .is_a(ex_pill)
        .child("words")
        .set(text("the column's Start"));
    let b = col
        .child("b")
        .is_a(ex_pill)
        .set(AlignSelf { align: Align::Center });
    b.child("words").set(text("AlignSelf Center"));
    let c = col
        .child("c")
        .is_a(ex_pill)
        .set(AlignSelf { align: Align::End });
    c.child("words").set(text("AlignSelf End"));
    let d = col
        .child("d")
        .is_a(ex_pill)
        .set(AlignmentGuide { dx: -40.0, dy: 0.0 });
    d.child("words").set(text("AlignmentGuide dx -40"));
}

fn build_truncate(w: WorldRef<'_>) {
    let ex_card = w.lookup("ex::Card");
    let ex_pill = w.lookup("ex::Pill");
    let ui_row = w.lookup("ui::Row");
    let ui_line = w.lookup("ui::Line");
    let ui_label = w.lookup("ui::Label");

    let trunc_row = w
        .prefab("ex::TruncRow")
        .is_a(ui_row)
        .set(flex_row(8.0, Align::Center, Justify::Start))
        .set(size(fixed(250.0), fit()));
    trunc_row
        .child("name")
        .is_a(ui_line)
        .set(text("harness-native-swiftui-vocabulary-lane.flecs"));
    let badge = trunc_row
        .child("badge")
        .is_a(ex_pill)
        .set(LayoutPriority { value: 1.0 });
    badge.child("words").set(text("12 runs"));

    let demo = w.prefab("ex::TruncateDemo").is_a(ex_card);
    demo.child("label")
        .is_a(ui_label)
        .set(text("LAYOUTPRIORITY, TRUNCATE, FIXEDSIZE"));
    demo.child("tail")
        .is_a(trunc_row)
        .child("name")
        .set(Truncate { mode: TruncateMode::Tail });
    demo.child("middle")
        .is_a(trunc_row)
        .child("name")
        .set(Truncate { mode: TruncateMode::Middle });
    demo.child("head")
        .is_a(trunc_row)
        .child("name")
        .set(Truncate { mode: TruncateMode::Head });
    let fixed_row = demo.child("fixed").is_a(trunc_row);
    fixed_row
        .child("name")
        .set(Truncate { mode: TruncateMode::Tail });
    let fixed_badge = fixed_row
        .child("badge")
        .set(LayoutPriority { value: 0.0 })
        .set(FixedSize { h: true, v: false });
    fixed_badge.child("words").set(text("FixedSize"));
}

fn build_compose(w: WorldRef<'_>) {
    let ex_card = w.lookup("ex::Card");
    let ex_plate = w.lookup("ex::Plate");
    let ex_outline = w.lookup("ex::Outline");
    let ui_label = w.lookup("ui::Label");
    let ui_row = w.lookup("ui::Row");
    let ui_col = w.lookup("ui::Column");
    let ui_symbol = w.lookup("ui::Symbol");
    let ui_words = w.lookup("ui::Words");
    let ui_vtf = w.lookup("ui::ViewThatFits");
    let accent = w.lookup("Accent");
    let muted = w.lookup("Muted");
    let tone_wash = fill(w, "tone_wash");

    let compose = w.prefab("ex::ComposeDemo").is_a(ex_card);
    compose
        .child("label")
        .is_a(ui_label)
        .set(text("BACKGROUND, OVERLAY"));
    let tag = compose
        .child("tag")
        .is_a(ui_row)
        .set(flex_row(6.0, Align::Center, Justify::Start))
        .set(pad(10.0, 12.0, 6.0, 6.0));
    tag.child("background")
        .is_a(ex_plate)
        .add(Background::id());
    tag.child("icon")
        .is_a(ui_symbol)
        .is_a(accent)
        .set(icon("\u{2713}"));
    tag.child("words")
        .is_a(ui_words)
        .set(text("background ex.Plate"));

    let ring = compose
        .child("ring")
        .is_a(ui_row)
        .set(flex_row(6.0, Align::Center, Justify::Start))
        .set(pad(10.0, 12.0, 6.0, 6.0));
    ring.child("words")
        .is_a(ui_words)
        .set(text("overlay ex.Outline"));
    ring.child("overlay")
        .is_a(ex_outline)
        .add(Overlay::id());

    let safe_area = w.prefab("ex::SafeAreaDemo").is_a(ex_card);
    safe_area
        .child("label")
        .is_a(ui_label)
        .set(text("SAFEAREAINSET T 26, SAFEAREAPADDING"));
    let win = safe_area
        .child("window")
        .is_a(ui_col)
        .set(SafeAreaInset { l: 0.0, r: 0.0, t: 26.0, b: 0.0 })
        .set(size(grow(), fixed(96.0)))
        .set(tone_wash)
        .set(shape(8.0, 4.0, 0.0, 0.0));
    let strip = win.child("strip").is_a(ui_col).add(Background::id());
    let band = strip
        .child("band")
        .is_a(ex_plate)
        .set(size(grow(), fixed(26.0)));
    band.child("title")
        .is_a(ui_label)
        .set(text("  title bar"))
        .set(pad(8.0, 0.0, 6.0, 0.0));
    let content = win
        .child("content")
        .is_a(ui_col)
        .set(SafeAreaPadding { l: false, r: false, t: true, b: false })
        .set(pad(10.0, 10.0, 6.0, 0.0))
        .set(size(grow(), grow()));
    content
        .child("one")
        .is_a(ui_words)
        .set(text("Content starts under the strip"));
    content
        .child("two")
        .is_a(ui_words)
        .is_a(muted)
        .set(text("with no hardcoded top padding."));

    let fits = w
        .prefab("ex::Fits")
        .is_a(ui_vtf)
        .set(size(fixed(250.0), fit()));
    let wide = fits
        .child("wide")
        .is_a(ui_row)
        .set(flex_row(6.0, Align::Center, Justify::Start));
    wide.child("icon")
        .is_a(ui_symbol)
        .is_a(accent)
        .set(icon("\u{25c6}"));
    wide.child("words")
        .is_a(ui_words)
        .set(text("Wide icon, title and detail"));
    let medium = fits
        .child("medium")
        .is_a(ui_row)
        .set(flex_row(6.0, Align::Center, Justify::Start));
    medium
        .child("icon")
        .is_a(ui_symbol)
        .is_a(accent)
        .set(icon("\u{25c6}"));
    medium
        .child("words")
        .is_a(ui_words)
        .set(text("Medium title"));
    fits.child("narrow")
        .is_a(ui_symbol)
        .is_a(accent)
        .set(icon("\u{25c6}"));

    let fits_demo = w.prefab("ex::FitsDemo").is_a(ex_card);
    fits_demo
        .child("label")
        .is_a(ui_label)
        .set(text("VIEWTHATFITS IN 250, 130, 34"));
    let w300 = fits_demo.child("w300").is_a(fits);
    w300.child("overlay").is_a(ex_outline).add(Overlay::id());
    let w150 = fits_demo
        .child("w150")
        .is_a(fits)
        .set(size(fixed(130.0), fit()));
    w150.child("overlay").is_a(ex_outline).add(Overlay::id());
    let w40 = fits_demo
        .child("w40")
        .is_a(fits)
        .set(size(fixed(34.0), fit()));
    w40.child("overlay").is_a(ex_outline).add(Overlay::id());
}

fn build_motion(w: WorldRef<'_>) {
    let ex_card = w.lookup("ex::Card");
    let ex_pill = w.lookup("ex::Pill");
    let ex_plate = w.lookup("ex::Plate");
    let ui_node = w.lookup("ui::Node");
    let ui_row = w.lookup("ui::Row");
    let ui_col = w.lookup("ui::Column");
    let ui_symbol = w.lookup("ui::Symbol");
    let ui_words = w.lookup("ui::Words");
    let ui_line = w.lookup("ui::Line");
    let ui_label = w.lookup("ui::Label");
    let muted = w.lookup("Muted");
    let tone_selection = fill(w, "tone_selection");
    let tone_wash = fill(w, "tone_wash");

    let ex_selection = w
        .prefab("ex::Selection")
        .is_a(ui_node)
        .add(Background::id())
        .set(MatchedGeometry { id: ScriptString::from("ex.selection"), jump: 0.0 })
        .set(tone_selection)
        .set(shape(6.0, 4.0, 0.0, 0.0));

    let sel_row = w
        .prefab("ex::SelRow")
        .is_a(ui_row)
        .set(flex_row(8.0, Align::Center, Justify::Start))
        .set(size(grow(), fixed(26.0)))
        .set(pad(8.0, 8.0, 0.0, 0.0));
    sel_row
        .child("icon")
        .is_a(ui_symbol)
        .set(icon("\u{25c6}"));
    sel_row.child("name").is_a(ui_words).set(text("row"));

    let matched = w.prefab("ex::MatchedDemo").is_a(ex_card);
    matched
        .child("label")
        .is_a(ui_label)
        .set(text("MATCHEDGEOMETRY ID EX.SELECTION"));
    let m_rows = matched
        .child("rows")
        .is_a(ui_col)
        .set(flex_col(2.0, Align::Stretch, Justify::Start))
        .set(size(grow(), fit()));
    let r0 = m_rows.child("r0").is_a(sel_row);
    r0.child("name").set(text("hydra"));
    r0.child("pill").is_a(ex_selection);
    m_rows
        .child("r1")
        .is_a(sel_row)
        .child("name")
        .set(text("fold-lane"));
    m_rows
        .child("r2")
        .is_a(sel_row)
        .child("name")
        .set(text("archive-live"));
    m_rows
        .child("r3")
        .is_a(sel_row)
        .child("name")
        .set(text("swiftui"));

    let chip = w.prefab("ex::Chip").is_a(ex_pill).set(Transition {
        kind: TransitionKind::Opacity,
        from: FromEdge::Top,
        scale: 1.0,
        fade: false,
    });
    w.prefab("ex::ChipSlide").is_a(chip).set(Transition {
        kind: TransitionKind::Slide,
        from: FromEdge::Top,
        scale: 1.0,
        fade: false,
    });
    w.prefab("ex::ChipScale").is_a(chip).set(Transition {
        kind: TransitionKind::Scale,
        from: FromEdge::Top,
        scale: 0.2,
        fade: true,
    });
    w.prefab("ex::ChipMove").is_a(chip).set(Transition {
        kind: TransitionKind::Move,
        from: FromEdge::Top,
        scale: 1.0,
        fade: true,
    });

    let transition_demo = w.prefab("ex::TransitionDemo").is_a(ex_card);
    transition_demo
        .child("label")
        .is_a(ui_label)
        .set(text("TRANSITION OPACITY, SLIDE, SCALE, MOVE"));
    let chips = transition_demo
        .child("chips")
        .is_a(ui_row)
        .set(Flex { axis: FlexAxis::Row, gap: 6.0, align: Align::Center, justify: Justify::Start, wrap: true })
        .set(size(grow(), fit()))
        .add(Clip::id());
    chips
        .child("first")
        .is_a(chip)
        .child("words")
        .set(text("leaving"));
    chips
        .child("kept")
        .is_a(chip)
        .child("words")
        .set(text("kept"));

    let animate_demo = w.prefab("ex::AnimateDemo").is_a(ex_card);
    animate_demo
        .child("label")
        .is_a(ui_label)
        .set(text("ANIMATE SIZE, PADDING, FILL"));
    let bar = animate_demo
        .child("bar")
        .is_a(ui_row)
        .add(Animate::id())
        .set(flex_row(0.0, Align::Center, Justify::Start))
        .set(size(fixed(60.0), fixed(28.0)))
        .set(pad(6.0, 6.0, 0.0, 0.0))
        .set(tone_wash)
        .set(shape(8.0, 4.0, 0.0, 0.0));
    bar.child("words").is_a(ui_line).set(text("eases"));
    animate_demo
        .child("after")
        .is_a(ui_words)
        .is_a(muted)
        .set(text("a sibling below moves with it"));

    let list_row = w
        .prefab("ex::ListRow")
        .is_a(sel_row)
        .set(Transition {
            kind: TransitionKind::Opacity,
            from: FromEdge::Top,
            scale: 1.0,
            fade: false,
        });
    list_row.child("bg").is_a(ex_plate).add(Background::id());

    let removal_demo = w.prefab("ex::RemovalDemo").is_a(ex_card);
    removal_demo
        .child("label")
        .is_a(ui_label)
        .set(text("REMOVAL FOLDS AWAY, NEIGHBOURS SLIDE"));
    let rem_rows = removal_demo
        .child("rows")
        .is_a(ui_col)
        .set(flex_col(2.0, Align::Stretch, Justify::Start))
        .set(size(grow(), fit()));
    for (name, label) in [
        ("a", "above"),
        ("b", "removed"),
        ("c", "below one"),
        ("d", "below two"),
    ] {
        rem_rows
            .child(name)
            .is_a(list_row)
            .child("name")
            .set(text(label));
    }
}

fn build_stack(w: WorldRef<'_>) {
    let ex_card = w.lookup("ex::Card");
    let ui_label = w.lookup("ui::Label");
    let ui_words = w.lookup("ui::Words");
    let ui_scroll = w.lookup("ui::Scroll");
    let ui_lazy_list = w.lookup("ui::LazyList");
    let ui_text_area = w.lookup("ui::TextArea");
    let muted = w.lookup("Muted");
    let tone_ink_strong = fill(w, "tone_ink_strong");

    let demo = w.prefab("ex::StackDemo").is_a(ex_card);
    demo.child("label")
        .is_a(ui_label)
        .set(text("LAZY STACK, ROWS OF ANY HEIGHT"));
    demo.child("status")
        .is_a(ui_words)
        .is_a(muted)
        .set(text(""));
    let scroll = demo
        .child("scroll")
        .is_a(ui_scroll)
        .set(size(grow(), fixed(132.0)));
    scroll
        .child("rows")
        .is_a(ui_lazy_list)
        .set(LazyStack { estimate: 22.0, overscan: 60.0 });
    let area = demo.child("area").is_a(ui_text_area);
    area.child("text")
        .set(text(
            "A text area wraps its words at its width and grows with them, a few lines tall at most, then scrolls.",
        ))
        .set(TextEdit {
            caret: 24,
            anchor: 2,
            mark_lo: 0,
            mark_hi: 0,
            focused: true,
            blink: false,
            since: 0.0,
            caret_dark: tone_ink_strong.dark,
            caret_light: tone_ink_strong.light,
        });
}

fn build_table(w: WorldRef<'_>) {
    let ex_card = w.lookup("ex::Card");
    let ui_label = w.lookup("ui::Label");
    let ui_scroll = w.lookup("ui::Scroll");
    let ui_table = w.lookup("ui::Table");

    let demo = w.prefab("ex::TableDemo").is_a(ex_card);
    demo.child("label")
        .is_a(ui_label)
        .set(text("TABLE 1 000 ROWS"));
    let scroll = demo
        .child("scroll")
        .is_a(ui_scroll)
        .set(size(grow(), fixed(154.0)));
    scroll.child("grid").is_a(ui_table);
}

fn build_bubble(w: WorldRef<'_>) {
    let ex_card = w.lookup("ex::Card");
    let ex_outline = w.lookup("ex::Outline");
    let ui_row = w.lookup("ui::Row");
    let ui_col = w.lookup("ui::Column");
    let ui_bubble = w.lookup("ui::Bubble");
    let ui_words = w.lookup("ui::Words");
    let ui_label = w.lookup("ui::Label");

    let bubble_row = w
        .prefab("ex::BubbleRow")
        .is_a(ui_row)
        .set(flex_row(0.0, Align::Start, Justify::End))
        .set(size(grow(), fit()));
    let b = bubble_row
        .child("bubble")
        .is_a(ui_bubble)
        .set(size(fit_bounds(0.0, 220.0), fit()));
    b.child("text").is_a(ui_words).set(text("Short."));

    let demo = w.prefab("ex::BubbleDemo").is_a(ex_card);
    demo.child("label")
        .is_a(ui_label)
        .set(text("BUBBLE, WIDTH PROPOSAL"));
    demo.child("short").is_a(bubble_row);
    demo.child("long")
        .is_a(bubble_row)
        .child("bubble")
        .child("text")
        .set(text(
            "A long message stops at the bubble's max width and wraps inside it, the plate around every line.",
        ));
    demo.child("paras")
        .is_a(bubble_row)
        .child("bubble")
        .child("text")
        .set(text("Two paragraphs:\nthe break between them stays."));

    let narrow = demo
        .child("narrow")
        .is_a(ui_col)
        .set(flex_col(6.0, Align::Stretch, Justify::Start))
        .set(size(fixed(160.0), fit()));
    narrow.child("edge").is_a(ex_outline).add(Overlay::id());
    narrow
        .child("row")
        .is_a(bubble_row)
        .child("bubble")
        .child("text")
        .set(text("In a narrow column the room is the cap, not the max."));
}

fn build_scroller(w: WorldRef<'_>) {
    let ex_card = w.lookup("ex::Card");
    let ui_label = w.lookup("ui::Label");
    let ui_scroll = w.lookup("ui::Scroll");
    let ui_line = w.lookup("ui::Line");
    let ui_button = w.lookup("ui::Button");

    let demo = w.prefab("ex::ScrollerDemo").is_a(ex_card);
    demo.child("label")
        .is_a(ui_label)
        .set(text("OVERLAY SCROLLER"));

    let list = demo
        .child("list")
        .is_a(ui_scroll)
        .set(ScrollState { x: 0.0, y: 60.0 })
        .set(flex_col(2.0, Align::Stretch, Justify::Start))
        .set(size(grow(), fixed(96.0)));
    for (name, label) in [
        ("a", "Inbox"),
        ("b", "Drafts"),
        ("c", "Sent"),
        ("d", "Archive"),
        ("e", "Junk"),
        ("f", "Trash"),
        ("g", "Receipts"),
        ("h", "Travel"),
        ("i", "Family"),
        ("j", "Work"),
    ] {
        list.child(name).is_a(ui_line).set(text(label));
    }

    let wide = demo
        .child("wide")
        .is_a(ui_scroll)
        .set(ScrollState { x: 80.0, y: 0.0 })
        .set(flex_row(8.0, Align::Center, Justify::Start))
        .set(size(grow(), fixed(40.0)));
    for (name, label) in [
        ("a", "Monday"),
        ("b", "Tuesday"),
        ("c", "Wednesday"),
        ("d", "Thursday"),
        ("e", "Friday"),
        ("f", "Saturday"),
    ] {
        let btn = wide.child(name).is_a(ui_button);
        btn.child("label").is_a(ui_line).set(text(label));
    }
}

fn build_menu(w: WorldRef<'_>) {
    let ex_card = w.lookup("ex::Card");
    let ui_label = w.lookup("ui::Label");
    let ui_menu_plate = w.lookup("ui::MenuPlate");
    let ui_menu_head = w.lookup("ui::MenuHead");
    let ui_menu_item = w.lookup("ui::MenuItem");
    let ui_menu_item_on = w.lookup("ui::MenuItemOn");
    let ui_menu_sep = w.lookup("ui::MenuSep");
    let ui_menu_note = w.lookup("ui::MenuNote");

    let demo = w.prefab("ex::MenuDemo").is_a(ex_card);
    demo.child("label").is_a(ui_label).set(text("MENU"));

    let menu = demo.child("menu").is_a(ui_menu_plate);
    menu.child("model")
        .is_a(ui_menu_head)
        .child("label")
        .set(text("Model"));
    let opus = menu.child("opus").is_a(ui_menu_item);
    opus.child("label").set(text("Opus"));
    opus.child("about").set(text("Best for complex tasks"));
    let sonnet = menu.child("sonnet").is_a(ui_menu_item_on);
    sonnet.child("label").set(text("Sonnet"));
    sonnet
        .child("about")
        .set(text("Efficient for routine tasks"));
    let haiku = menu.child("haiku").is_a(ui_menu_item);
    haiku.child("label").set(text("Haiku"));
    haiku.child("about").set(text("Fastest"));
    menu.child("sep").is_a(ui_menu_sep);
    menu.child("effort")
        .is_a(ui_menu_head)
        .child("label")
        .set(text("Effort"));
    menu.child("low")
        .is_a(ui_menu_item)
        .child("label")
        .set(text("Low"));
    let medium = menu.child("medium").is_a(ui_menu_item_on).add(Lit::id());
    medium.child("label").set(text("Medium"));
    let high = menu.child("high").is_a(ui_menu_item);
    high.child("label").set(text("High"));
    high.child("keys").set(text("\u{21e7}\u{2318}/"));

    let short = demo.child("short").is_a(ui_menu_plate);
    short
        .child("low")
        .is_a(ui_menu_item)
        .child("label")
        .set(text("Low"));
    short
        .child("medium")
        .is_a(ui_menu_item_on)
        .child("label")
        .set(text("Medium"));
    short
        .child("high")
        .is_a(ui_menu_item)
        .child("label")
        .set(text("High"));

    let none = demo.child("none").is_a(ui_menu_plate);
    none.child("note")
        .is_a(ui_menu_note)
        .child("label")
        .set(text("Model list arrives when a Claude chat starts."));
}

fn build_search_menu(w: WorldRef<'_>) {
    let ex_card = w.lookup("ex::Card");
    let ui_label = w.lookup("ui::Label");
    let ui_menu_plate = w.lookup("ui::MenuPlate");
    let ui_menu_filter = w.lookup("ui::MenuFilter");
    let ui_menu_sep = w.lookup("ui::MenuSep");
    let ui_col = w.lookup("ui::Column");
    let ui_menu_head = w.lookup("ui::MenuHead");
    let ui_menu_item_marked = w.lookup("ui::MenuItemMarked");

    let demo = w.prefab("ex::SearchMenuDemo").is_a(ex_card);
    demo.child("label").is_a(ui_label).set(text("SEARCH MENU"));
    let menu = demo.child("menu").is_a(ui_menu_plate);
    menu.child("filter")
        .is_a(ui_menu_filter)
        .child("text")
        .set(text("son"));
    menu.child("rule").is_a(ui_menu_sep);
    let items = menu
        .child("items")
        .is_a(ui_col)
        .set(flex_col(0.0, Align::Stretch, Justify::Start))
        .set(size(grow(), fit()));
    items
        .child("claude")
        .is_a(ui_menu_head)
        .child("label")
        .set(text("Claude"));
    let sonnet = items
        .child("sonnet")
        .is_a(ui_menu_item_marked)
        .add(Lit::id());
    sonnet.child("label").set(text("Sonnet"));
    sonnet
        .child("about")
        .set(text("Efficient for routine tasks"));
    sonnet
        .child("lead")
        .child("icon")
        .set(mark("claude"));
}

fn build_level(w: WorldRef<'_>) {
    let ex_card = w.lookup("ex::Card");
    let ui_label = w.lookup("ui::Label");
    let ui_level_slider = w.lookup("ui::LevelSlider");
    let ui_level_tick = w.lookup("ui::LevelTick");
    let level_groove_h = var_f32(w, "level_groove_h");

    let demo = w.prefab("ex::LevelDemo").is_a(ex_card);
    demo.child("label")
        .is_a(ui_label)
        .set(text("LEVEL SLIDER"));
    let effort = demo.child("effort").is_a(ui_level_slider);
    let head = effort.child("head");
    head.child("label").set(text("Effort"));
    head.child("value").set(text("High"));

    let track = effort.child("track");
    let ticks = track.child("ticks");
    for name in ["t0", "t1", "t2", "t3", "t4"] {
        ticks.child(name).is_a(ui_level_tick);
    }
    track
        .child("fill")
        .set(size(grow_w(0.75, 0.0, 0.0), fixed(level_groove_h)));
    track
        .child("rest")
        .set(size(grow_w(0.25, 0.0, 0.0), fixed(1.0)));

    let scale = effort.child("scale");
    scale.child("lo").set(text("Faster"));
    scale.child("hi").set(text("Smarter"));
}

fn build_browser(w: WorldRef<'_>) {
    let ex_card = w.lookup("ex::Card");
    let ui_label = w.lookup("ui::Label");
    let ui_browser = w.lookup("ui::Browser");

    let demo = w.prefab("ex::BrowserDemo").is_a(ex_card);
    demo.child("label")
        .is_a(ui_label)
        .set(text("BROWSER, NOT CONNECTED"));
    demo.child("view")
        .is_a(ui_browser)
        .set(BrowserView { view: 4242, src: ScriptString::from("") })
        .set(Aspect { ratio: var_f32(w, "gen_browser_aspect") })
        .set(size(fixed(320.0), fit()));
}

fn build_art(w: WorldRef<'_>) {
    let ex_card = w.lookup("ex::Card");
    let ui_row = w.lookup("ui::Row");
    let ui_col = w.lookup("ui::Column");
    let ui_art = w.lookup("ui::Art");
    let ui_lead = w.lookup("ui::Lead");
    let ui_label = w.lookup("ui::Label");
    let ink = w.lookup("Ink");

    let art_entry = w
        .prefab("ex::ArtEntry")
        .is_a(ui_row)
        .set(flex_row(6.0, Align::Center, Justify::Start))
        .set(size(grow(), fit()));
    art_entry
        .child("icon")
        .is_a(ui_art)
        .set(size(fixed(14.0), fixed(14.0)));
    art_entry
        .child("name")
        .is_a(ui_lead)
        .is_a(ink)
        .set(text(""));

    let demo = w.prefab("ex::ArtDemo").is_a(ex_card);
    demo.child("label")
        .is_a(ui_label)
        .set(text("ART, FILE ICONS"));
    let list = demo
        .child("list")
        .is_a(ui_col)
        .set(flex_col(2.0, Align::Stretch, Justify::Start))
        .set(size(grow(), fit()));
    for (child, icon_name, label) in [
        ("github", "folderGithub", ".github"),
        ("crates", "folder", "crates"),
        ("cargo", "toml", "Cargo.toml"),
        ("lock", "lockFile", "Cargo.lock"),
        ("flake", "nix", "flake.nix"),
        ("agents", "markdown", "AGENTS.md"),
        ("lib", "rust", "lib.rs"),
        ("license", "text", "LICENSE"),
    ] {
        let entry = list.child(child).is_a(art_entry);
        entry.child("icon").set(drawing(icon_name));
        entry.child("name").set(text(label));
    }

    let sizes = demo
        .child("sizes")
        .is_a(ui_row)
        .set(flex_row(10.0, Align::Center, Justify::Start));
    sizes
        .child("small")
        .is_a(ui_art)
        .set(drawing("rust"))
        .set(size(fixed(12.0), fixed(12.0)));
    sizes.child("body").is_a(ui_art).set(drawing("typeScript"));
    sizes
        .child("large")
        .is_a(ui_art)
        .set(drawing("docker"))
        .set(size(fixed(32.0), fixed(32.0)));
}

fn build_sheen(w: WorldRef<'_>) {
    let ex_card = w.lookup("ex::Card");
    let ui_label = w.lookup("ui::Label");
    let ui_shimmer = w.lookup("ui::Shimmer");
    let tone_sheen = fill(w, "tone_sheen");

    let demo = w.prefab("ex::SheenDemo").is_a(ex_card);
    demo.child("label")
        .is_a(ui_label)
        .set(text("SHEEN, A BAND OF LIGHT THROUGH WORDS"));
    demo.child("think")
        .is_a(ui_shimmer)
        .set(text("Thinking through the tree's fold"));
    demo.child("rest")
        .is_a(ui_shimmer)
        .set(text("At rest, its own ink"))
        .set(Sheen {
            period: 0.0,
            rest: 0.0,
            band: 0.0,
            strength: 0.0,
            still: 0.0,
            ease: 0.0,
            bands: 1,
            phase: 0.0,
            scatter: false,
            dark: tone_sheen.dark,
            light: tone_sheen.light,
        });
}

fn build_block(w: WorldRef<'_>) {
    let ex_card = w.lookup("ex::Card");
    let ui_label = w.lookup("ui::Label");
    let ui_row = w.lookup("ui::Row");
    let ui_block = w.lookup("ui::Block");
    let block_turn = var_f32(w, "block_turn");

    let demo = w.prefab("ex::BlockDemo").is_a(ex_card);
    demo.child("label")
        .is_a(ui_label)
        .set(text("BLOCK, A STEP'S FACE IN PIXEL ART"));
    let row = demo
        .child("row")
        .is_a(ui_row)
        .set(Flex { axis: FlexAxis::Row, gap: 8.0, align: Align::Center, justify: Justify::Start, wrap: true })
        .set(size(grow(), fit()));
    for face in [
        "think", "exec", "read", "edit", "write", "delete", "search", "list", "build", "net", "sql", "spawn", "skill",
        "wait", "cell", "tool",
    ] {
        row.child(face)
            .is_a(ui_block)
            .set(PixelBlock { face: ScriptString::from(face), turn: block_turn });
    }
}

fn build_swiftui_gallery(w: WorldRef<'_>) {
    let ui_col = w.lookup("ui::Column");
    let ui_row = w.lookup("ui::Row");
    let ui_words = w.lookup("ui::Words");
    let ui_adaptive_grid = w.lookup("ui::AdaptiveGrid");
    let strong = w.lookup("Strong");
    let muted = w.lookup("Muted");

    let root = w
        .entity_named("swiftui_gallery")
        .add(flecs::OrderedChildren::ID)
        .is_a(ui_col)
        .add(Clip::id())
        .set(ScrollState { x: 0.0, y: 0.0 })
        .set(fill(w, "tone_card"))
        .set(size(grow(), grow()))
        .set(flex_col(12.0, Align::Stretch, Justify::Start))
        .set(SafeAreaInset { l: 0.0, r: 0.0, t: 0.0, b: 0.0 });

    let head = root
        .child("head")
        .is_a(ui_row)
        .set(SafeAreaPadding { l: false, r: false, t: true, b: false })
        .set(flex_row(10.0, Align::FirstBaseline, Justify::Start))
        .set(pad(20.0, 20.0, 8.0, 0.0));
    head.child("title")
        .is_a(ui_words)
        .is_a(strong)
        .set(text("Layout vocabulary"))
        .set(text_style(22.0, 28.0, 0, 1, 0));
    head.child("sub")
        .is_a(ui_words)
        .is_a(muted)
        .set(text("SwiftUI's, as flecs components and prims"));

    let cards = root
        .child("cards")
        .is_a(ui_adaptive_grid)
        .set(GridColumns { min: 290.0, max: 0.0 })
        .set(flex_col(12.0, Align::Stretch, Justify::Start))
        .set(pad(20.0, 20.0, 0.0, 20.0));

    for (child, prefab) in [
        ("grid", "ex::GridDemo"),
        ("adaptive", "ex::AdaptiveDemo"),
        ("lazy", "ex::LazyDemo"),
        ("scroller", "ex::ScrollerDemo"),
        ("table", "ex::TableDemo"),
        ("stack", "ex::StackDemo"),
        ("baseline", "ex::BaselineDemo"),
        ("alignself", "ex::AlignSelfDemo"),
        ("truncate", "ex::TruncateDemo"),
        ("bubble", "ex::BubbleDemo"),
        ("compose", "ex::ComposeDemo"),
        ("safearea", "ex::SafeAreaDemo"),
        ("fits", "ex::FitsDemo"),
        ("matched", "ex::MatchedDemo"),
        ("transition", "ex::TransitionDemo"),
        ("removal", "ex::RemovalDemo"),
        ("animate", "ex::AnimateDemo"),
        ("menu", "ex::MenuDemo"),
        ("search_menu", "ex::SearchMenuDemo"),
        ("level", "ex::LevelDemo"),
        ("browser", "ex::BrowserDemo"),
        ("art", "ex::ArtDemo"),
        ("sheen", "ex::SheenDemo"),
        ("block", "ex::BlockDemo"),
    ] {
        cards.child(child).is_a(w.lookup(prefab));
    }
}

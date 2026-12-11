//! The window's fixed frame prefabs (ported from `scene/widgets/frame.flecs`).

use crate::pane::{PaneNode, TermNode};
use harness_native_flecs::prelude::*;
use harness_native_ui_input_api::{Action, Cursor, Hoverable, Pointer, Pressable};
use harness_native_ui_layout_api::{
    Align, Background, Flex, FlexAxis, Justify, LaysAtRest, Opens, Overlay, Padding, SafeAreaPadding,
    ScrollFed, ScrollState, Side, Size, Sizing,
};
use harness_native_ui_look_api::{Edge, Fill, HoverLook, Shape, TextStyle};
use harness_native_ui_node_api::{Clip, ClipFade, Placed, Z};
use harness_native_ui_text_api::Kip;

fn bind_fill(w: WorldRef<'_>, path: &'static str, token: &'static str) {
    let f = w.var::<Fill>(token);
    if let Some(e) = w.try_lookup(path) {
        e.set(f);
    }
    w.on_var_changed(token, move |w| {
        if let Some(e) = w.try_lookup(path) {
            e.set(w.var::<Fill>(token));
        }
    });
}

pub fn build(w: WorldRef<'_>) {
    let work_bar_h = w.var::<f32>("work_bar_h");
    let icon_box = w.var::<f32>("icon_box");
    let side_inset = w.var::<f32>("side_inset");
    let tree_fade_len = w.var::<f32>("tree_fade_len");
    let tree_gap = w.var::<f32>("tree_gap");
    let chat_bar_gap = w.var::<f32>("chat_bar_gap");
    let size_caption = w.var::<f32>("size_caption");
    let size_body = w.var::<f32>("size_body");
    let row_pad = w.var::<f32>("row_pad");
    let pill_inset = w.var::<f32>("pill_inset");
    let radius_row = w.var::<f32>("radius_row");
    let kip_empty = w.var::<f32>("kip_empty");

    let tone_clear = w.var::<Fill>("tone_clear");
    let tone_hover = w.var::<Fill>("tone_hover");

    let ui_row = w.lookup("ui::Row");
    let ui_column = w.lookup("ui::Column");
    let ui_node = w.lookup("ui::Node");
    let ui_symbol = w.lookup("ui::Symbol");
    let ui_scroll = w.lookup("ui::Scroll");
    let ui_spacer = w.lookup("ui::Spacer");
    let ui_words = w.lookup("ui::Words");
    let ui_menu = w.lookup("ui::Menu");
    let ui_scroller = w.lookup("ui::Scroller");
    let ui_line = w.lookup("ui::Line");
    let ui_list = w.lookup("ui::List");
    let plate = w.lookup("Plate");
    let faint = w.lookup("Faint");

    // hn::Window
    w.prefab("hn::Window")
        .is_a(ui_row)
        .set(Size { w: Sizing::GROW, h: Sizing::GROW })
        .set(Flex { axis: FlexAxis::Row, gap: 0.0, align: Align::Stretch, justify: Justify::Start, wrap: false })
        .set(Padding { l: 0.0, r: 0.0, t: 0.0, b: 0.0 });

    // hn::WorkBar
    let work_bar = w
        .prefab("hn::WorkBar")
        .is_a(ui_column)
        .add(Overlay::id())
        .set(Flex { axis: FlexAxis::Column, gap: 0.0, align: Align::Stretch, justify: Justify::Start, wrap: false });
    let track = work_bar
        .child("track")
        .is_a(ui_row)
        .set(Flex { axis: FlexAxis::Row, gap: 0.0, align: Align::Stretch, justify: Justify::Start, wrap: false })
        .set(Size { w: Sizing::GROW, h: Sizing::fixed(work_bar_h) })
        .set(Padding { l: 0.0, r: 0.0, t: 0.0, b: 0.0 });
    track
        .child("band")
        .is_a(ui_node)
        .set(Size { w: Sizing::GROW, h: Sizing::GROW });
    bind_fill(w, "hn::WorkBar::track::band", "tone_ink_muted");

    // hn::TitleBar
    let title_bar = w
        .prefab("hn::TitleBar")
        .is_a(ui_row)
        .add(Clip::id())
        .set(Flex { axis: FlexAxis::Row, gap: 8.0, align: Align::Center, justify: Justify::Start, wrap: false })
        .set(Size { w: Sizing::GROW, h: Sizing::fixed(0.0) })
        .set(Padding { l: 0.0, r: 16.0, t: 0.0, b: 0.0 });
    title_bar
        .child("back")
        .is_a(ui_symbol)
        .add(Pressable::id())
        .set(Action { name: ScriptString::from("nav:back") })
        .set(Size { w: Sizing::fixed(0.0), h: Sizing::fixed(icon_box) });
    bind_fill(w, "hn::TitleBar::back", "tone_ink_muted");

    // hn::Seam
    w.prefab("hn::Seam")
        .is_a(ui_node)
        .set(Size { w: Sizing::fixed(1.0), h: Sizing::GROW });
    bind_fill(w, "hn::Seam", "tone_line");

    // hn::SideClip
    w.prefab("hn::SideClip")
        .is_a(ui_row)
        .add(Clip::id())
        .set(Size { w: Sizing::fixed(220.0), h: Sizing::GROW })
        .set(Flex { axis: FlexAxis::Row, gap: 0.0, align: Align::Stretch, justify: Justify::Start, wrap: false })
        .set(Padding { l: 0.0, r: 0.0, t: 0.0, b: 0.0 });
    bind_fill(w, "hn::SideClip", "tone_sidebar");

    // hn::Sidebar
    w.prefab("hn::Sidebar")
        .is_a(ui_column)
        .set(Size { w: Sizing::fixed(220.0), h: Sizing::GROW })
        .set(Flex { axis: FlexAxis::Column, gap: 2.0, align: Align::Stretch, justify: Justify::Start, wrap: false })
        .set(Padding { l: 0.0, r: side_inset, t: 4.0, b: 10.0 })
        .set(SafeAreaPadding { l: false, r: false, t: true, b: false });

    // hn::Tree
    w.prefab("hn::Tree")
        .is_a(ui_scroll)
        .set(ClipFade { len: tree_fade_len })
        .set(Size { w: Sizing::GROW, h: Sizing::GROW })
        .set(Flex { axis: FlexAxis::Column, gap: 0.0, align: Align::Stretch, justify: Justify::Start, wrap: false })
        .set(Padding { l: side_inset, r: 0.0, t: 0.0, b: 0.0 });

    // hn::SideFoot
    w.prefab("hn::SideFoot")
        .is_a(ui_column)
        .set(Size { w: Sizing::GROW, h: Sizing::FIT })
        .set(Flex { axis: FlexAxis::Column, gap: 0.0, align: Align::Stretch, justify: Justify::Start, wrap: false })
        .set(Padding { l: side_inset, r: 0.0, t: 0.0, b: 0.0 });

    // hn::SideStatus
    w.prefab("hn::SideStatus")
        .is_a(ui_row)
        .set(Flex { axis: FlexAxis::Row, gap: tree_gap, align: Align::Center, justify: Justify::Start, wrap: false })
        .set(Size { w: Sizing::GROW, h: Sizing::FIT });

    // hn::SideChat
    let side_chat = w
        .prefab("hn::SideChat")
        .is_a(ui_row)
        .set(Cursor { shape: Pointer::Arrow })
        .set(Flex { axis: FlexAxis::Row, gap: chat_bar_gap, align: Align::Center, justify: Justify::Start, wrap: false })
        .set(Size { w: Sizing::GROW, h: Sizing::FIT });
    side_chat.child("spacer").is_a(ui_spacer);
    side_chat.child("menu").is_a(ui_node).add(Overlay::id());

    // hn::SidePlan
    w.prefab("hn::SidePlan")
        .is_a(ui_row)
        .add(Clip::id())
        .set(Flex { axis: FlexAxis::Row, gap: 0.0, align: Align::Center, justify: Justify::End, wrap: false })
        .set(Size { w: Sizing::fixed(0.0), h: Sizing::fixed(0.0) });

    // hn::LinkNote
    w.prefab("hn::LinkNote")
        .is_a(ui_words)
        .set(TextStyle { size: size_caption, line: 15.0, role: 0, bold: 0, ..TextStyle::default() })
        .set(Size { w: Sizing::GROW, h: Sizing::fixed(0.0) })
        .set(Padding { l: row_pad, r: row_pad, t: 0.0, b: 8.0 });
    bind_fill(w, "hn::LinkNote", "tone_error");

    // hn::Selection
    let selection = w
        .prefab("hn::Selection")
        .is_a(ui_row)
        .add(Background::id())
        .set(Flex { axis: FlexAxis::Row, gap: 0.0, align: Align::Stretch, justify: Justify::Start, wrap: false })
        .set(Padding { l: pill_inset, r: pill_inset, t: pill_inset, b: pill_inset });
    selection
        .child("plate")
        .is_a(ui_node)
        .set(Shape { radius: radius_row, n: 4.0, border: 0.0, feather: 0.0 })
        .set(Size { w: Sizing::GROW, h: Sizing::GROW });
    bind_fill(w, "hn::Selection::plate", "tone_selection");

    // hn::RowMenuMark
    let row_menu_mark = w
        .prefab("hn::RowMenuMark")
        .is_a(ui_row)
        .add(Background::id())
        .set(Z { z: 1.0 })
        .set(Flex { axis: FlexAxis::Row, gap: 0.0, align: Align::Stretch, justify: Justify::Start, wrap: false })
        .set(Padding { l: pill_inset, r: pill_inset, t: pill_inset, b: pill_inset });
    row_menu_mark
        .child("plate")
        .is_a(ui_node)
        .set(tone_clear)
        .set(Edge { dark: tone_clear.dark, light: tone_clear.light })
        .set(Shape { radius: radius_row, n: 4.0, border: 1.0, feather: 0.0 })
        .set(Size { w: Sizing::GROW, h: Sizing::GROW });

    // hn::RowMenuAt
    w.prefab("hn::RowMenuAt")
        .is_a(ui_node)
        .add(Placed::id())
        .set(Size { w: Sizing::fixed(0.0), h: Sizing::fixed(0.0) });

    // hn::RowMenu
    w.prefab("hn::RowMenu")
        .is_a(ui_menu)
        .set(Side { edge: Opens::Bottom, dx: 0.0, dy: 0.0, align: Align::Start });

    // hn::Main
    w.prefab("hn::Main")
        .is_a(ui_row)
        .is_a(plate)
        .set(Edge { dark: tone_clear.dark, light: tone_clear.light })
        .set(Shape { radius: 0.0, n: 4.0, border: 0.0, feather: 0.0 })
        .set(Size { w: Sizing::GROW, h: Sizing::GROW })
        .set(Flex { axis: FlexAxis::Row, gap: 0.0, align: Align::Stretch, justify: Justify::Start, wrap: false });
    bind_fill(w, "hn::Main", "tone_ground");

    // hn::Pane
    let hn_pane = w
        .prefab("hn::Pane")
        .is_a(ui_column)
        .add(PaneNode::id())
        .set(Size { w: Sizing::GROW, h: Sizing::GROW })
        .set(Flex { axis: FlexAxis::Column, gap: 0.0, align: Align::Stretch, justify: Justify::Start, wrap: false });

    // hn::Terminal
    let hn_terminal = w
        .prefab("hn::Terminal")
        .is_a(ui_node)
        .is_a(ui_scroller)
        .add(TermNode::id())
        .add(ScrollFed::id())
        .set(ScrollState { x: 0.0, y: 0.0 })
        .set(tone_clear)
        .set(Size { w: Sizing::GROW, h: Sizing::GROW });

    // hn::TermPane
    let term_pane = w
        .prefab("hn::TermPane")
        .is_a(hn_pane)
        .add(LaysAtRest::id());
    bind_fill(w, "hn::TermPane", "tone_term_ground");
    term_pane.child("term").is_a(hn_terminal);

    // hn::EmptyPane & hn::KipEmpty
    let empty_pane = w
        .prefab("hn::EmptyPane")
        .is_a(hn_pane)
        .set(Flex { axis: FlexAxis::Column, gap: 10.0, align: Align::Center, justify: Justify::Center, wrap: false });
    empty_pane.child("kip").is_a(ui_node).add(Hoverable::id());
    empty_pane
        .child("note")
        .is_a(ui_line)
        .is_a(faint)
        .set(TextStyle { size: size_body, line: 16.0, role: 0, bold: 0, ..TextStyle::default() });
    w.prefab("hn::KipEmpty").set(Kip {
        mood: ScriptString::from("wave then idle"),
        size: kip_empty,
        centre: true,
        settle: false,
    });

    // hn::RunPane
    let run_pane = w
        .prefab("hn::RunPane")
        .is_a(hn_pane)
        .add(LaysAtRest::id());
    bind_fill(w, "hn::RunPane", "tone_term_ground");
    let info = run_pane
        .child("info")
        .is_a(ui_column)
        .set(Size { w: Sizing::GROW, h: Sizing::FIT })
        .set(Flex { axis: FlexAxis::Column, gap: 3.0, align: Align::Stretch, justify: Justify::Start, wrap: false })
        .set(Padding { l: 18.0, r: 18.0, t: 8.0, b: 0.0 });
    info.child("stages")
        .is_a(ui_list)
        .set(Size { w: Sizing::GROW, h: Sizing::FIT })
        .set(Flex { axis: FlexAxis::Column, gap: 0.0, align: Align::Stretch, justify: Justify::Start, wrap: false });
    run_pane.child("term").is_a(hn_terminal);

    // hn::TreeRowLook
    w.prefab("hn::TreeRowLook")
        .is_a(ui_row)
        .add(Pressable::id())
        .set(tone_clear)
        .set(Shape { radius: radius_row, n: 4.0, border: 0.0, feather: 0.0 })
        .set(HoverLook { dark: tone_hover.dark, light: tone_hover.light, pad: -pill_inset, radius: radius_row })
        .set(Flex { axis: FlexAxis::Row, gap: tree_gap, align: Align::Center, justify: Justify::Start, wrap: false });
}

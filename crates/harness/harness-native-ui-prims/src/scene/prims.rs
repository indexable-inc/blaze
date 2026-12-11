//! Core UI primitive prefabs (`ui::*` and `ui::spring::*`, ported from `scene/prims.flecs`).

use super::{
    action, drawing, edge, fill, fit, fit_bounds, fixed, flex_col, flex_row, flex_z, grow, grow_w, icon, mark, pad,
    pad_all, shape, size, text, text_style, var_f32, var_i32,
};
use harness_native_api::HoverSteered;
use harness_native_flecs::prelude::*;
use harness_native_ui_browser_api::BrowserView;
use harness_native_ui_input_api::{Cursor, Editable, Hoverable, Pointer, Pressable};
use harness_native_ui_layout_api::{
    Align, AlignSelf, Aspect, Background, FixedSize, Grid, GridColumn, GridColumns, GridRow, Intrinsic, Justify, Lazy,
    LazyStack, Opens, Overlay, ScrollAxis, ScrollState, Scroller, ScrollerPart, ShrinkFirst, Side, ViewThatFits,
};
use harness_native_ui_look_api::{
    CaretLook, CopyLook, Fill, HoverLook, Inks, Lift, MathLook, OnLook, PressGive, PressLook, Sheen, StrikeLook,
};
use harness_native_ui_motion_api::Motion;
use harness_native_ui_node_api::{Clip, Layer, Level, Node, Placed, Windowed, Z};
use harness_native_ui_state_api::Repeat;
use harness_native_ui_text_api::{
    Lantern, MarkdownText, OneLine, Picture, PixelBlock, Surface, TextEdit, Truncate, TruncateMode,
};

fn markdown_text(wash: Fill, accent: Fill) -> MarkdownText {
    MarkdownText {
        chip_dark: wash.dark,
        chip_light: wash.light,
        link_dark: accent.dark,
        link_light: accent.light,
        ..MarkdownText::default()
    }
}

pub(crate) fn build(w: WorldRef<'_>) {
    let plate = w.lookup("Plate");
    let ink = w.lookup("Ink");
    let strong = w.lookup("Strong");
    let muted = w.lookup("Muted");
    let wash = w.lookup("Wash");

    let tone_clear = fill(w, "tone_clear");
    let tone_ground = fill(w, "tone_ground");
    let tone_ink = fill(w, "tone_ink");
    let tone_ink_strong = fill(w, "tone_ink_strong");
    let tone_ink_muted = fill(w, "tone_ink_muted");
    let tone_ink_faint = fill(w, "tone_ink_faint");
    let tone_hover = fill(w, "tone_hover");
    let tone_press = fill(w, "tone_press");
    let tone_wash = fill(w, "tone_wash");
    let tone_accent = fill(w, "tone_accent");
    let tone_line = fill(w, "tone_line");
    let tone_line_strong = fill(w, "tone_line_strong");
    let tone_raised = fill(w, "tone_raised");
    let tone_selection_focus = fill(w, "tone_selection_focus");
    let tone_scroller_knob = fill(w, "tone_scroller_knob");
    let tone_scroller_track = fill(w, "tone_scroller_track");
    let tone_text_selection = fill(w, "tone_text_selection");
    let tone_copy_sheen = fill(w, "tone_copy_sheen");
    let tone_sheen = fill(w, "tone_sheen");

    let size_body = var_f32(w, "size_body");
    let size_caption = var_f32(w, "size_caption");
    let size_code = var_f32(w, "size_code");
    let size_table = var_f32(w, "size_table");
    let size_menu = var_f32(w, "size_menu");
    let size_menu_meta = var_f32(w, "size_menu_meta");
    let size_menu_head = var_f32(w, "size_menu_head");
    let line_menu = var_f32(w, "line_menu");
    let weight_label = var_i32(w, "weight_label");
    let weight_row = var_i32(w, "weight_row");
    let radius_control = var_f32(w, "radius_control");
    let radius_bubble = var_f32(w, "radius_bubble");
    let radius_gen_media = var_f32(w, "radius_gen_media");
    let button_h = var_f32(w, "button_h");
    let button_pad = var_f32(w, "button_pad");
    let scroller_wide = var_f32(w, "scroller_wide");
    let bubble_max_w = var_f32(w, "bubble_max_w");
    let textarea_max_h = var_f32(w, "textarea_max_h");
    let textarea_hint_inset = var_f32(w, "textarea_hint_inset");
    let table_row = var_f32(w, "table_row");
    let table_gap = var_f32(w, "table_gap");
    let table_pad = var_f32(w, "table_pad");
    let result_snippet_h = var_f32(w, "result_snippet_h");
    let menu_radius = var_f32(w, "menu_radius");
    let menu_pad = var_f32(w, "menu_pad");
    let menu_gap = var_f32(w, "menu_gap");
    let menu_min_w = var_f32(w, "menu_min_w");
    let menu_max_w = var_f32(w, "menu_max_w");
    let menu_item_h = var_f32(w, "menu_item_h");
    let menu_item_radius = var_f32(w, "menu_item_radius");
    let menu_item_pad_r = var_f32(w, "menu_item_pad_r");
    let menu_gutter_l = var_f32(w, "menu_gutter_l");
    let menu_check = var_f32(w, "menu_check");
    let menu_gutter_gap = var_f32(w, "menu_gutter_gap");
    let menu_label_x = var_f32(w, "menu_label_x");
    let menu_meta_gap = var_f32(w, "menu_meta_gap");
    let menu_trail_gap = var_f32(w, "menu_trail_gap");
    let menu_head_h = var_f32(w, "menu_head_h");
    let menu_sep_pad = var_f32(w, "menu_sep_pad");

    let ui_node = w.prefab("ui::Node").add(Node::id());

    let ui_row = w
        .prefab("ui::Row")
        .is_a(ui_node)
        .set(flex_row(0.0, Align::Start, Justify::Start));

    let ui_col = w
        .prefab("ui::Column")
        .is_a(ui_node)
        .set(flex_col(0.0, Align::Start, Justify::Start));

    let ui_zstack = w
        .prefab("ui::ZStack")
        .is_a(ui_node)
        .set(flex_z(Align::Start, Justify::Start));

    let ui_spacer = w.prefab("ui::Spacer").is_a(ui_node).set(size(grow(), grow()));

    let ui_box = w
        .prefab("ui::Box")
        .is_a(ui_col)
        .is_a(plate)
        .set(pad_all(12.0));

    let ui_words = w
        .prefab("ui::Words")
        .is_a(ui_node)
        .is_a(ink)
        .set(text(""))
        .set(Intrinsic::default())
        .set(text_style(size_body, 22.0, 0, 0, 0));

    let ui_line = w.prefab("ui::Line").is_a(ui_words).add(OneLine::id());

    let ui_lead = w.prefab("ui::Lead").is_a(ui_line).add(ShrinkFirst::id());

    let ui_symbol = w
        .prefab("ui::Symbol")
        .is_a(ui_node)
        .is_a(muted)
        .set(icon(""))
        .set(size(fixed(16.0), fixed(16.0)));

    let ui_check = w
        .prefab("ui::Check")
        .is_a(ui_symbol)
        .set(icon("\u{eab2}"));

    let ui_icon = w
        .prefab("ui::Icon")
        .is_a(ui_node)
        .is_a(ink)
        .set(mark(""))
        .set(size(fixed(16.0), fixed(16.0)));

    w.prefab("ui::Art")
        .is_a(ui_node)
        .set(drawing(""))
        .set(size(fixed(16.0), fixed(16.0)));

    w.prefab("ui::Image")
        .is_a(ui_node)
        .set(Picture { handle: ScriptString::from("") })
        .set(Aspect { ratio: 1.0 });

    let ui_button = w
        .prefab("ui::Button")
        .is_a(ui_row)
        .is_a(wash)
        .add(Pressable::id())
        .set(action(""))
        .set(Cursor { shape: Pointer::Arrow })
        .set(flex_row(8.0, Align::Center, Justify::Center))
        .set(pad(12.0, 12.0, 6.0, 6.0))
        .set(shape(radius_control, 4.0, 0.0, 0.0))
        .set(HoverLook { dark: tone_hover.dark, light: tone_hover.light, pad: 0.0, radius: -1.0 })
        .set(PressLook { dark: tone_press.dark, light: tone_press.light });

    let btn_primary = w
        .prefab("ui::ButtonPrimary")
        .is_a(ui_row)
        .add(Pressable::id())
        .set(action(""))
        .set(Cursor { shape: Pointer::Arrow })
        .set(tone_ink_strong)
        .set(PressLook { dark: tone_ink.dark, light: tone_ink.light })
        .set(shape(button_h / 2.0, 2.0, 0.0, 0.0))
        .set(flex_row(8.0, Align::Center, Justify::Center))
        .set(size(fit(), fixed(button_h)))
        .set(pad(button_pad, button_pad, 0.0, 0.0));
    btn_primary
        .child("label")
        .is_a(ui_line)
        .set(tone_ground)
        .set(FixedSize { h: true, v: false })
        .set(text_style(size_body, 16.0, 0, 1, weight_label));

    let btn_quiet = w
        .prefab("ui::ButtonQuiet")
        .is_a(ui_row)
        .add(Pressable::id())
        .set(action(""))
        .set(Cursor { shape: Pointer::Arrow })
        .set(tone_clear)
        .set(HoverLook { dark: tone_hover.dark, light: tone_hover.light, pad: 0.0, radius: -1.0 })
        .set(PressLook { dark: tone_press.dark, light: tone_press.light })
        .set(shape(button_h / 2.0, 2.0, 0.0, 0.0))
        .set(flex_row(8.0, Align::Center, Justify::Center))
        .set(size(fit(), fixed(button_h)))
        .set(pad(button_pad, button_pad, 0.0, 0.0));
    btn_quiet
        .child("label")
        .is_a(ui_line)
        .is_a(muted)
        .set(FixedSize { h: true, v: false })
        .set(text_style(size_body, 16.0, 0, 0, weight_row));

    w.prefab("ui::IconButton")
        .is_a(ui_row)
        .add(Pressable::id())
        .set(action(""))
        .set(Cursor { shape: Pointer::Arrow })
        .set(AlignSelf { align: Align::Start })
        .set(flex_row(0.0, Align::Center, Justify::Center))
        .set(size(fixed(28.0), fixed(28.0)))
        .set(pad_all(0.0))
        .set(tone_clear)
        .set(Inks { rest: tone_ink_muted, hover: tone_ink_strong })
        .set(PressGive {
            scale: var_f32(w, "icon_press_scale"),
            dim: var_f32(w, "icon_press_dim"),
            omega: var_f32(w, "spring_press_omega"),
            zeta: var_f32(w, "spring_press_zeta"),
        });

    w.prefab("ui::Toggle")
        .is_a(ui_button)
        .set(OnLook { dark: tone_accent.dark, light: tone_accent.light });

    w.prefab("ui::Field")
        .is_a(ui_box)
        .set(Editable { buffer: ScriptString::from(""), caret: 0 })
        .set(Cursor { shape: Pointer::Text })
        .set(flex_row(8.0, Align::Center, Justify::Start))
        .set(size(grow(), fixed(32.0)))
        .set(pad(10.0, 10.0, 0.0, 0.0))
        .set(OnLook { dark: tone_accent.dark, light: tone_accent.light });

    let scroll_knob = w
        .prefab("ui::ScrollKnob")
        .is_a(ui_node)
        .set(ScrollerPart { axis: ScrollAxis::Y, track: false })
        .set(tone_scroller_knob)
        .set(shape(scroller_wide, 2.0, 0.0, 0.0))
        .set(Cursor { shape: Pointer::Arrow })
        .set(Z { z: 2.0 });

    let scroll_track = w
        .prefab("ui::ScrollTrack")
        .is_a(ui_node)
        .set(ScrollerPart { axis: ScrollAxis::Y, track: true })
        .set(tone_scroller_track)
        .set(Cursor { shape: Pointer::Arrow })
        .set(Z { z: 1.0 });

    let ui_scroller = w.prefab("ui::Scroller").set(Scroller {
        thin: var_f32(w, "scroller_thin"),
        wide: scroller_wide,
        inset: var_f32(w, "scroller_inset"),
        min: var_f32(w, "scroller_min"),
        grab: var_f32(w, "scroller_grab"),
        hold: var_f32(w, "scroller_hold"),
        keep: var_f32(w, "scroller_keep"),
    });
    ui_scroller.child("track_y").is_a(scroll_track);
    ui_scroller.child("knob_y").is_a(scroll_knob);
    ui_scroller
        .child("track_x")
        .is_a(scroll_track)
        .set(ScrollerPart { axis: ScrollAxis::X, track: true });
    ui_scroller
        .child("knob_x")
        .is_a(scroll_knob)
        .set(ScrollerPart { axis: ScrollAxis::X, track: false });

    let ui_scroll = w
        .prefab("ui::Scroll")
        .is_a(ui_col)
        .is_a(ui_scroller)
        .add(Clip::id())
        .set(ScrollState { x: 0.0, y: 0.0 })
        .set(size(grow(), grow()));

    w.prefab("ui::List")
        .is_a(ui_col)
        .set(Repeat { source: ScriptString::from(""), key: ScriptString::from("") });

    w.prefab("ui::Overlay")
        .is_a(ui_col)
        .is_a(plate)
        .add(Windowed::id())
        .set(Layer { level: Level::Overlay })
        .set(Side { edge: Opens::Bottom, dx: 0.0, dy: 4.0, align: Align::Start })
        .set(pad_all(8.0));

    let ui_divider = w
        .prefab("ui::Divider")
        .is_a(ui_node)
        .set(tone_line)
        .set(size(grow(), fixed(1.0)));

    w.prefab("ui::Bubble")
        .is_a(ui_box)
        .set(tone_wash)
        .set(edge(tone_clear))
        .set(shape(radius_bubble, 4.0, 0.0, 0.0))
        .set(flex_col(0.0, Align::Start, Justify::Start))
        .set(size(fit_bounds(0.0, bubble_max_w), fit()))
        .set(pad(14.0, 14.0, 8.0, 8.0));

    w.prefab("ui::Label")
        .is_a(ui_words)
        .is_a(muted)
        .set(text_style(size_caption, 16.0, 0, 1, 0));

    let browser = w
        .prefab("ui::Browser")
        .is_a(ui_zstack)
        .set(BrowserView { view: 0, src: ScriptString::from("") })
        .set(tone_wash)
        .set(shape(radius_gen_media, 4.0, 0.0, 0.0))
        .set(flex_z(Align::Center, Justify::Center))
        .set(size(grow(), grow()));
    browser
        .child("pic")
        .is_a(ui_node)
        .add(Hoverable::id())
        .set(Cursor { shape: Pointer::Arrow })
        .set(Surface { key: 0, cover: 0 })
        .set(shape(radius_gen_media, 4.0, 0.0, 0.0))
        .set(size(grow(), grow()));
    let browser_plate = browser
        .child("plate")
        .is_a(ui_col)
        .add(Overlay::id())
        .set(flex_col(0.0, Align::Center, Justify::Center))
        .set(pad_all(12.0));
    browser_plate
        .child("text")
        .is_a(ui_words)
        .set(tone_ink_muted)
        .set(text("Not connected to the harness browser"))
        .set(text_style(size_caption, 16.0, 0, 0, 0));

    w.prefab("ui::Grid")
        .is_a(ui_node)
        .set(Grid { hgap: 12.0, vgap: 6.0, align: Align::Start, valign: Align::Center });

    w.prefab("ui::GridRow").is_a(ui_node).add(GridRow::id());

    w.prefab("ui::GridColumn")
        .set(GridColumn { align: Align::Start, w: fit() });

    w.prefab("ui::AdaptiveGrid")
        .is_a(ui_col)
        .set(GridColumns { min: 120.0, max: 0.0 })
        .set(flex_col(8.0, Align::Stretch, Justify::Start))
        .set(size(grow(), fit()));

    let ui_lazy_col = w
        .prefab("ui::LazyColumn")
        .is_a(ui_col)
        .set(Lazy { count: 0, row: 24.0, overscan: 4 })
        .set(flex_col(0.0, Align::Stretch, Justify::Start))
        .set(size(grow(), fit()));

    w.prefab("ui::LazyGrid")
        .is_a(ui_lazy_col)
        .set(GridColumns { min: 120.0, max: 0.0 })
        .set(flex_col(8.0, Align::Stretch, Justify::Start));

    w.prefab("ui::ViewThatFits")
        .is_a(ui_node)
        .add(ViewThatFits::id())
        .set(flex_z(Align::Start, Justify::Start));

    w.prefab("ui::LazyList")
        .is_a(ui_col)
        .set(LazyStack { estimate: 40.0, overscan: 400.0 })
        .set(flex_col(0.0, Align::Stretch, Justify::Start))
        .set(size(grow(), fit()));

    let text_area = w
        .prefab("ui::TextArea")
        .is_a(ui_scroll)
        .set(Cursor { shape: Pointer::Text })
        .set(flex_col(0.0, Align::Stretch, Justify::Start))
        .set(size(grow(), fit_bounds(0.0, textarea_max_h)));
    let hint_at = text_area
        .child("hint_at")
        .is_a(ui_row)
        .add(Background::id())
        .set(flex_row(0.0, Align::Start, Justify::Start))
        .set(pad(textarea_hint_inset, 0.0, 0.0, 0.0));
    hint_at
        .child("hint")
        .is_a(ui_words)
        .set(tone_ink_faint)
        .set(text_style(size_body, 20.0, 0, 0, 0));
    text_area
        .child("text")
        .is_a(ui_words)
        .is_a(strong)
        .set(Cursor { shape: Pointer::Text })
        .set(text_style(size_body, 20.0, 0, 0, 0))
        .set(TextEdit {
            caret: 0,
            anchor: 0,
            mark_lo: 0,
            mark_hi: 0,
            focused: false,
            blink: false,
            since: 0.0,
            caret_dark: tone_ink_strong.dark,
            caret_light: tone_ink_strong.light,
        });

    let table_head_row = w
        .prefab("ui::TableHeadRow")
        .is_a(ui_row)
        .set(flex_row(table_gap, Align::Center, Justify::Start))
        .set(size(grow(), fixed(table_row)))
        .set(pad(table_pad, table_pad, 0.0, 0.0));

    w.prefab("ui::TableRow")
        .is_a(table_head_row)
        .add(Pressable::id())
        .set(action(""))
        .set(tone_clear)
        .set(shape(radius_control, 4.0, 0.0, 0.0))
        .set(HoverLook { dark: tone_hover.dark, light: tone_hover.light, pad: 0.0, radius: -1.0 });

    let table_cell = w
        .prefab("ui::TableCell")
        .is_a(ui_row)
        .set(flex_row(0.0, Align::Center, Justify::Start));
    table_cell
        .child("text")
        .is_a(ui_line)
        .set(text_style(size_table, 16.0, 0, 0, 0));

    let table_cell_md = w.prefab("ui::TableCellMd").is_a(table_cell);
    table_cell_md
        .child("text")
        .set(markdown_text(tone_wash, tone_accent));

    let table_cell_code = w.prefab("ui::TableCellCode").is_a(table_cell);
    table_cell_code
        .child("text")
        .set(text_style(size_code, 16.0, 9, 0, 0));

    let table_cell_num = w.prefab("ui::TableCellNum").is_a(table_cell);
    table_cell_num
        .child("text")
        .set(text_style(size_table, 16.0, 10, 0, 0));

    let table_cell_dim = w.prefab("ui::TableCellDim").is_a(table_cell);
    table_cell_dim
        .child("text")
        .set(tone_ink_muted)
        .set(text_style(size_table, 16.0, 10, 0, 0));

    let table_cell_link = w
        .prefab("ui::TableCellLink")
        .is_a(table_cell)
        .add(Pressable::id())
        .set(action(""))
        .set(Cursor { shape: Pointer::Hand });
    table_cell_link.child("text").set(tone_accent);

    let table_cell_mark = w.prefab("ui::TableCellMark").is_a(table_cell);
    table_cell_mark.child("text").set(tone_ink_muted);

    let table_head = w.prefab("ui::TableHead").is_a(table_cell);
    table_head
        .child("text")
        .set(tone_ink_muted)
        .set(text_style(size_table, 16.0, 0, 0, 500));

    let table_record = w
        .prefab("ui::TableRecord")
        .is_a(ui_col)
        .set(tone_wash)
        .set(shape(radius_control, 4.0, 0.0, 0.0))
        .set(flex_col(4.0, Align::Stretch, Justify::Start))
        .set(size(grow(), fit()))
        .set(pad(table_pad, table_pad, 6.0, 8.0));

    let table_field = w
        .prefab("ui::TableField")
        .is_a(ui_row)
        .set(flex_row(table_gap, Align::Start, Justify::Start))
        .set(size(grow(), fit()));
    table_field
        .child("key")
        .is_a(ui_line)
        .set(tone_ink_muted)
        .set(text_style(size_table, 18.0, 0, 0, 500));
    table_field
        .child("value")
        .is_a(ui_words)
        .set(Cursor { shape: Pointer::Text })
        .set(size(grow(), fit()))
        .set(text_style(size_table, 18.0, 0, 0, 0));

    let table_field_md = w.prefab("ui::TableFieldMd").is_a(table_field);
    table_field_md
        .child("value")
        .set(markdown_text(tone_wash, tone_accent));

    let table_stack_row = w
        .prefab("ui::TableStackRow")
        .is_a(ui_col)
        .add(Pressable::id())
        .set(action(""))
        .set(flex_col(3.0, Align::Stretch, Justify::Start))
        .set(size(grow(), fit()))
        .set(pad(table_pad, table_pad, 9.0, 9.0));
    table_stack_row
        .child("title")
        .is_a(ui_words)
        .is_a(strong)
        .set(Cursor { shape: Pointer::Text })
        .set(size(grow(), fit()))
        .set(text_style(size_body, 20.0, 0, 1, 0));
    table_stack_row
        .child("fields")
        .is_a(ui_col)
        .set(flex_col(3.0, Align::Stretch, Justify::Start))
        .set(size(grow(), fit()));

    let table_stack_row_md = w.prefab("ui::TableStackRowMd").is_a(table_stack_row);
    table_stack_row_md
        .child("title")
        .set(markdown_text(tone_wash, tone_accent));

    w.prefab("ui::TableStackRule").is_a(ui_divider);

    let table = w
        .prefab("ui::Table")
        .is_a(ui_col)
        .set(flex_col(0.0, Align::Stretch, Justify::Start))
        .set(size(grow(), fit()));
    let table_scroll = table
        .child("scroll")
        .is_a(ui_row)
        .add(Clip::id())
        .set(ScrollState { x: 0.0, y: 0.0 })
        .set(flex_row(0.0, Align::Start, Justify::Start))
        .set(size(grow(), fit()));
    let table_inner = table_scroll
        .child("inner")
        .is_a(ui_col)
        .set(flex_col(0.0, Align::Stretch, Justify::Start))
        .set(size(grow(), fit()));
    table_inner.child("head").is_a(table_head_row);
    table_inner.child("rule").is_a(ui_divider);
    table_inner
        .child("body")
        .is_a(ui_lazy_col)
        .set(Lazy { count: 0, row: table_row, overscan: 8 });
    table_inner.child("open").is_a(table_record);
    table_inner
        .child("rest")
        .is_a(ui_lazy_col)
        .set(Lazy { count: 0, row: table_row, overscan: 8 });
    table
        .child("stack")
        .is_a(ui_col)
        .set(flex_col(0.0, Align::Stretch, Justify::Start))
        .set(size(grow(), fit()));

    w.prefab("ui::ResultList")
        .is_a(ui_col)
        .set(flex_col(10.0, Align::Stretch, Justify::Start))
        .set(size(grow(), fit()));

    let result = w
        .prefab("ui::Result")
        .is_a(ui_col)
        .set(flex_col(1.0, Align::Start, Justify::Start))
        .set(size(grow(), fit()));
    result
        .child("title")
        .is_a(ui_line)
        .add(Pressable::id())
        .set(action(""))
        .set(Cursor { shape: Pointer::Hand })
        .set(tone_accent)
        .set(text_style(size_body, 18.0, 0, 0, 500));
    result
        .child("host")
        .is_a(ui_line)
        .set(tone_ink_muted)
        .set(text_style(size_caption, 15.0, 0, 0, 0));
    result
        .child("snippet")
        .is_a(ui_words)
        .add(Clip::id())
        .set(Cursor { shape: Pointer::Text })
        .set(tone_ink)
        .set(size(grow(), fit_bounds(0.0, result_snippet_h)))
        .set(text_style(size_table, 18.0, 0, 0, 0));

    w.prefab("ui::LineMiddle")
        .is_a(ui_line)
        .set(Truncate { mode: TruncateMode::Middle });

    w.prefab("ui::LineHead")
        .is_a(ui_line)
        .set(Truncate { mode: TruncateMode::Head });

    let menu_plate = w
        .prefab("ui::MenuPlate")
        .is_a(ui_col)
        .add(Hoverable::id())
        .set(tone_raised)
        .set(edge(tone_line_strong))
        .set(shape(menu_radius, 4.0, 1.0, 0.0))
        .set(Lift {
            blur: var_f32(w, "menu_lift_blur"),
            alpha: var_f32(w, "menu_lift_alpha"),
            dy: var_f32(w, "menu_lift_dy"),
        })
        .set(flex_col(0.0, Align::Stretch, Justify::Start))
        .set(size(fit_bounds(menu_min_w, menu_max_w), fit()))
        .set(pad_all(menu_pad));

    w.prefab("ui::Menu")
        .is_a(menu_plate)
        .add(Placed::id())
        .add(Windowed::id())
        .set(Layer { level: Level::Overlay })
        .set(Side { edge: Opens::Top, dx: 0.0, dy: menu_gap, align: Align::Start });

    let menu_item = w
        .prefab("ui::MenuItem")
        .is_a(ui_row)
        .add(Pressable::id())
        .add(HoverSteered::id())
        .set(action(""))
        .set(Cursor { shape: Pointer::Arrow })
        .set(tone_clear)
        .set(shape(menu_item_radius, 4.0, 0.0, 0.0))
        .set(HoverLook {
            dark: tone_selection_focus.dark,
            light: tone_selection_focus.light,
            pad: 0.0,
            radius: -1.0,
        })
        .set(PressLook { dark: tone_press.dark, light: tone_press.light })
        .set(flex_row(0.0, Align::Center, Justify::Start))
        .set(size(grow(), fixed(menu_item_h)))
        .set(pad(menu_gutter_l, menu_item_pad_r, 0.0, 0.0));
    menu_item
        .child("mark")
        .is_a(ui_check)
        .set(tone_clear)
        .set(size(fixed(menu_check), fixed(menu_check)))
        .set(pad_all(0.0));
    menu_item
        .child("gutter")
        .is_a(ui_node)
        .set(size(fixed(menu_gutter_gap), fixed(1.0)));
    menu_item
        .child("lead")
        .is_a(ui_row)
        .set(flex_row(menu_gutter_gap, Align::Center, Justify::Start))
        .set(size(fit(), fit()));
    menu_item
        .child("label")
        .is_a(ui_line)
        .is_a(strong)
        .set(FixedSize { h: true, v: false })
        .set(text_style(size_menu, line_menu, 0, 0, 0));
    menu_item
        .child("metagap")
        .is_a(ui_node)
        .set(size(fixed(menu_meta_gap), fixed(1.0)));
    menu_item
        .child("meta")
        .is_a(ui_line)
        .set(tone_ink_muted)
        .set(FixedSize { h: true, v: false })
        .set(text_style(size_menu_meta, line_menu, 0, 0, 0));
    menu_item
        .child("gap")
        .is_a(ui_spacer)
        .set(size(grow_w(1.0, menu_trail_gap, 0.0), fixed(1.0)));
    menu_item
        .child("about")
        .is_a(ui_lead)
        .is_a(muted)
        .set(text_style(size_menu, line_menu, 0, 0, 0));
    menu_item
        .child("keys")
        .is_a(ui_line)
        .is_a(muted)
        .set(FixedSize { h: true, v: false })
        .set(text_style(size_menu, line_menu, 0, 0, 0));

    let menu_item_on = w.prefab("ui::MenuItemOn").is_a(menu_item);
    menu_item_on.child("mark").set(tone_ink_strong);

    let menu_item_quiet = w.prefab("ui::MenuItemQuiet").is_a(menu_item);
    menu_item_quiet
        .child("label")
        .set(tone_ink_muted)
        .set(text_style(size_menu_meta, line_menu, 0, 0, 0));

    let menu_head = w
        .prefab("ui::MenuHead")
        .is_a(ui_row)
        .set(flex_row(0.0, Align::Center, Justify::Start))
        .set(size(grow(), fixed(menu_head_h)))
        .set(pad(menu_label_x, menu_item_pad_r, 0.0, 0.0));
    menu_head
        .child("label")
        .is_a(ui_line)
        .is_a(muted)
        .set(text_style(size_menu_head, line_menu, 0, 1, 0));

    let menu_head_marked = w
        .prefab("ui::MenuHeadMarked")
        .is_a(ui_row)
        .set(flex_row(menu_gutter_gap, Align::Center, Justify::Start))
        .set(size(grow(), fixed(menu_head_h)))
        .set(pad(menu_gutter_l, menu_item_pad_r, 0.0, 0.0));
    menu_head_marked
        .child("icon")
        .is_a(ui_icon)
        .set(size(fixed(menu_check), fixed(menu_check)));
    menu_head_marked
        .child("label")
        .is_a(ui_line)
        .is_a(muted)
        .set(text_style(size_menu_head, line_menu, 0, 1, 0));

    let menu_sep = w
        .prefab("ui::MenuSep")
        .is_a(ui_col)
        .set(flex_col(0.0, Align::Stretch, Justify::Start))
        .set(size(grow(), fit()))
        .set(pad(menu_gutter_l, menu_gutter_l, menu_sep_pad, menu_sep_pad));
    menu_sep
        .child("line")
        .is_a(ui_node)
        .set(tone_line)
        .set(size(grow(), fixed(1.0)));

    let menu_note = w
        .prefab("ui::MenuNote")
        .is_a(ui_row)
        .set(flex_row(0.0, Align::Center, Justify::Start))
        .set(size(grow(), fixed(menu_item_h)))
        .set(pad(menu_label_x, menu_item_pad_r, 0.0, 0.0));
    menu_note
        .child("label")
        .is_a(ui_line)
        .is_a(muted)
        .set(text_style(size_menu, line_menu, 0, 0, 0));

    w.prefab("ui::selection")
        .set(tone_text_selection)
        .set(shape(
            var_f32(w, "plate_selection_radius"),
            var_f32(w, "plate_selection_n"),
            0.0,
            0.0,
        ))
        .set(CopyLook {
            secs: var_f32(w, "copy_secs"),
            rise: var_f32(w, "copy_rise"),
            grow: var_f32(w, "copy_grow"),
            sweep: var_f32(w, "copy_sweep"),
            band: var_f32(w, "copy_band"),
            tilt: var_f32(w, "copy_tilt"),
            ink: var_f32(w, "copy_ink"),
            dark: tone_copy_sheen.dark,
            light: tone_copy_sheen.light,
            add_dark: var_f32(w, "copy_add_dark"),
            add_light: var_f32(w, "copy_add_light"),
        });
    w.on_var_changed("tone_text_selection", |w| {
        if let Some(e) = w.try_lookup("ui::selection") {
            e.set(w.var::<Fill>("tone_text_selection"));
        }
    });

    w.prefab("ui::caret").set(CaretLook {
        w: var_f32(w, "caret_w"),
        h: var_f32(w, "caret_h"),
        radius: var_f32(w, "caret_radius"),
        glide: var_f32(w, "caret_glide"),
        hold: var_f32(w, "caret_hold"),
        blink: var_f32(w, "caret_blink"),
        fade: var_f32(w, "caret_fade"),
    });

    w.prefab("ui::Lamp")
        .is_a(ui_node)
        .add(Background::id())
        .set(Lantern { on: false, lit: 0.0 });

    let block_size = var_f32(w, "block_size");
    w.prefab("ui::Block")
        .is_a(ui_node)
        .set(PixelBlock { face: ScriptString::from("cell"), turn: var_f32(w, "block_turn") })
        .set(size(fixed(block_size), fixed(block_size)));

    w.prefab("ui::Shimmer").is_a(ui_line).set(Sheen {
        period: var_f32(w, "sheen_think_period"),
        rest: var_f32(w, "sheen_think_rest"),
        band: var_f32(w, "sheen_think_band"),
        strength: var_f32(w, "sheen_think_strength"),
        still: var_f32(w, "sheen_still"),
        ease: var_f32(w, "sheen_think_ease"),
        bands: 1,
        phase: 0.0,
        scatter: true,
        dark: tone_sheen.dark,
        light: tone_sheen.light,
    });

    w.prefab("ui::strike").set(StrikeLook {
        w: var_f32(w, "strike_w"),
        rise: var_f32(w, "strike_rise_em"),
        alpha: var_f32(w, "strike_alpha"),
    });

    w.prefab("ui::formula").set(MathLook {
        inline_scale: var_f32(w, "math_inline_scale"),
        display_scale: var_f32(w, "math_display_scale"),
        inline_pad: var_f32(w, "math_inline_pad"),
        display_pad: var_f32(w, "math_display_pad"),
        stroke: var_f32(w, "math_stroke_em"),
    });

    for (name, omega, zeta) in [
        ("ui::spring::transition", "spring_transition_omega", "spring_transition_zeta"),
        ("ui::spring::matched", "spring_matched_omega", "spring_matched_zeta"),
        ("ui::spring::layout", "spring_layout_omega", "spring_layout_zeta"),
        ("ui::spring::pose", "spring_pose_omega", "spring_pose_zeta"),
        ("ui::spring::scroller_show", "scroller_show_omega", "scroller_show_zeta"),
        ("ui::spring::scroller_hide", "scroller_hide_omega", "scroller_hide_zeta"),
        ("ui::spring::scroller_wide", "scroller_wide_omega", "scroller_wide_zeta"),
        ("ui::spring::scroller_page", "scroller_page_omega", "scroller_page_zeta"),
    ] {
        w.prefab(name)
            .set(Motion { omega: var_f32(w, omega), zeta: var_f32(w, zeta) });
    }
}

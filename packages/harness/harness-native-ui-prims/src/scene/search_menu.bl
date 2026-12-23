//! Searchable menu prefabs (`ui::MenuFilter`, `ui::SearchMenu`, `ui::MenuItemMarked`, `ui::MenuItemMarkedOn`; ported from `scene/search_menu.flecs`).

use super::{fill, fit, fixed, flex_col, flex_row, grow, icon, pad, size, text_style, var_f32};
use harness_native_flecs::prelude::*;
use harness_native_ui_layout_api::{Align, FixedSize, Justify};

pub(crate) fn build(w: WorldRef<'_>) {
    let ui_node = w.lookup("ui::Node");
    let ui_row = w.lookup("ui::Row");
    let ui_col = w.lookup("ui::Column");
    let ui_line = w.lookup("ui::Line");
    let ui_lead = w.lookup("ui::Lead");
    let ui_symbol = w.lookup("ui::Symbol");
    let ui_icon = w.lookup("ui::Icon");
    let ui_menu = w.lookup("ui::Menu");
    let ui_menu_sep = w.lookup("ui::MenuSep");
    let ui_menu_item = w.lookup("ui::MenuItem");
    let muted = w.lookup("Muted");
    let strong = w.lookup("Strong");

    let menu_item_h = var_f32(w, "menu_item_h");
    let menu_gutter_l = var_f32(w, "menu_gutter_l");
    let menu_item_pad_r = var_f32(w, "menu_item_pad_r");
    let menu_check = var_f32(w, "menu_check");
    let menu_gutter_gap = var_f32(w, "menu_gutter_gap");
    let size_menu = var_f32(w, "size_menu");
    let line_menu = var_f32(w, "line_menu");
    let menu_caret_w = var_f32(w, "menu_caret_w");
    let textarea_hint_inset = var_f32(w, "textarea_hint_inset");
    let menu_mark = var_f32(w, "menu_mark");
    let tone_ink_strong = fill(w, "tone_ink_strong");
    let tone_ink_faint = fill(w, "tone_ink_faint");

    let filter = w
        .prefab("ui::MenuFilter")
        .is_a(ui_row)
        .set(flex_row(0.0, Align::Center, Justify::Start))
        .set(size(grow(), fixed(menu_item_h)))
        .set(pad(menu_gutter_l, menu_item_pad_r, 0.0, 0.0));

    filter
        .child("glyph")
        .is_a(ui_symbol)
        .is_a(muted)
        .set(icon("\u{ea6d}"))
        .set(size(fixed(menu_check), fixed(menu_check)));
    filter
        .child("gutter")
        .is_a(ui_node)
        .set(size(fixed(menu_gutter_gap), fixed(1.0)));
    filter
        .child("text")
        .is_a(ui_line)
        .is_a(strong)
        .set(FixedSize { h: true, v: false })
        .set(text_style(size_menu, line_menu, 0, 0, 0));
    filter
        .child("caret")
        .is_a(ui_node)
        .set(tone_ink_strong)
        .set(size(fixed(menu_caret_w), fixed(line_menu)));
    filter
        .child("hint")
        .is_a(ui_lead)
        .set(tone_ink_faint)
        .set(pad(textarea_hint_inset, 0.0, 0.0, 0.0))
        .set(text_style(size_menu, line_menu, 0, 0, 0));

    let search_menu = w.prefab("ui::SearchMenu").is_a(ui_menu);
    search_menu.child("filter").is_a(filter);
    search_menu.child("rule").is_a(ui_menu_sep);
    search_menu
        .child("items")
        .is_a(ui_col)
        .set(flex_col(0.0, Align::Stretch, Justify::Start))
        .set(size(grow(), fit()));

    let marked = w.prefab("ui::MenuItemMarked").is_a(ui_menu_item);
    let lead = marked.child("lead");
    lead.child("icon")
        .is_a(ui_icon)
        .set(size(fixed(menu_mark), fixed(menu_mark)));
    lead.child("after")
        .is_a(ui_node)
        .set(size(fixed(0.0), fixed(1.0)));

    let marked_on = w.prefab("ui::MenuItemMarkedOn").is_a(marked);
    marked_on.child("mark").set(tone_ink_strong);
}

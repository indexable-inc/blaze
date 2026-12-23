//! Primitives gallery scene (`gallery` + `gallery_tip`, ported from `scene/gallery.flecs`).

use super::{action, fixed, flex_col, flex_row, flex_z, grow, icon, pad_all, size, text, text_style, var_f32};
use harness_native_flecs::prelude::*;
use harness_native_ui_layout_api::{Align, AnchoredTo, Justify, Opens, Side};
use harness_native_ui_state_api::{On, Set};
use harness_native_ui_text_api::Picture;

pub(crate) fn build(w: WorldRef<'_>) {
    let ui_col = w.lookup("ui::Column");
    let ui_row = w.lookup("ui::Row");
    let ui_zstack = w.lookup("ui::ZStack");
    let ui_spacer = w.lookup("ui::Spacer");
    let ui_box = w.lookup("ui::Box");
    let ui_words = w.lookup("ui::Words");
    let ui_symbol = w.lookup("ui::Symbol");
    let ui_image = w.lookup("ui::Image");
    let ui_button = w.lookup("ui::Button");
    let ui_toggle = w.lookup("ui::Toggle");
    let ui_field = w.lookup("ui::Field");
    let ui_scroll = w.lookup("ui::Scroll");
    let ui_list = w.lookup("ui::List");
    let ui_overlay = w.lookup("ui::Overlay");
    let ui_divider = w.lookup("ui::Divider");
    let ui_label = w.lookup("ui::Label");
    let plate = w.lookup("Plate");
    let strong = w.lookup("Strong");
    let muted = w.lookup("Muted");
    let faint = w.lookup("Faint");
    let accent = w.lookup("Accent");

    let gallery = w
        .entity_named("gallery")
        .add(flecs::OrderedChildren::ID)
        .is_a(ui_col)
        .is_a(plate)
        .set(size(grow(), grow()))
        .set(flex_col(12.0, Align::Stretch, Justify::Start))
        .set(pad_all(24.0));

    gallery
        .child("title")
        .is_a(ui_words)
        .is_a(strong)
        .set(text("Primitives"))
        .set(text_style(var_f32(w, "size_chat_h1"), 28.0, 0, 1, 0));
    gallery.child("rule").is_a(ui_divider);

    gallery
        .child("rows_label")
        .is_a(ui_label)
        .set(text("ROW, SPACER, ICON, TEXT"));
    let rows = gallery
        .child("rows")
        .is_a(ui_row)
        .set(flex_row(8.0, Align::Center, Justify::Start));
    rows.child("orb").is_a(ui_symbol).set(icon("orb"));
    rows.child("name")
        .is_a(ui_words)
        .set(text("A row: icon, words, then a spacer"));
    rows.child("pad").is_a(ui_spacer);
    rows.child("close").is_a(ui_symbol).set(icon("close"));

    gallery
        .child("column_label")
        .is_a(ui_label)
        .set(text("COLUMN, BOX"));
    let bx = gallery
        .child("box")
        .is_a(ui_box)
        .set(flex_col(4.0, Align::Start, Justify::Start));
    bx.child("one")
        .is_a(ui_words)
        .set(text("A box is a column on a plate."));
    bx.child("two")
        .is_a(ui_words)
        .is_a(muted)
        .set(text("Its children keep the order they are declared in."));

    gallery
        .child("stack_label")
        .is_a(ui_label)
        .set(text("ZSTACK, IMAGE"));
    let stack = gallery
        .child("stack")
        .is_a(ui_zstack)
        .set(size(fixed(96.0), fixed(96.0)))
        .set(flex_z(Align::Center, Justify::Center));
    stack
        .child("picture")
        .is_a(ui_image)
        .set(Picture { handle: ScriptString::from("gallery") })
        .set(size(fixed(96.0), fixed(96.0)));
    stack
        .child("badge")
        .is_a(ui_symbol)
        .is_a(accent)
        .set(icon("check"));

    gallery
        .child("controls_label")
        .is_a(ui_label)
        .set(text("BUTTON, TOGGLE, FIELD"));
    let controls = gallery
        .child("controls")
        .is_a(ui_row)
        .set(flex_row(12.0, Align::Center, Justify::Start));
    let ok = controls
        .child("ok")
        .is_a(ui_button)
        .set(action("gallery.ok"));
    ok.child("go").is_a(ui_words).set(text("Continue"));

    let sw = controls
        .child("sw")
        .is_a(ui_toggle)
        .add((On::id(), Set::id()))
        .set(action("gallery.toggle"));
    sw.child("knob").is_a(ui_words).set(text("On"));

    let field = controls.child("field").is_a(ui_field);
    field
        .child("hint")
        .is_a(ui_words)
        .is_a(faint)
        .set(text("Ask anything"));

    gallery
        .child("list_label")
        .is_a(ui_label)
        .set(text("SCROLL, LIST"));
    let scroll = gallery
        .child("scroll")
        .is_a(ui_scroll)
        .set(size(grow(), fixed(96.0)));
    let items = scroll
        .child("items")
        .is_a(ui_list)
        .set(flex_col(4.0, Align::Stretch, Justify::Start));
    items.child("a").is_a(ui_words).set(text("First row"));
    items.child("b").is_a(ui_words).set(text("Second row"));
    items.child("c").is_a(ui_words).set(text("Third row"));
    items
        .child("d")
        .is_a(ui_words)
        .set(text("Fourth row, past the clip"));
    items
        .child("e")
        .is_a(ui_words)
        .set(text("Fifth row, past the clip"));

    let tip = w
        .entity_named("gallery_tip")
        .add(flecs::OrderedChildren::ID)
        .is_a(ui_overlay)
        .add((AnchoredTo::id(), sw))
        .set(Side { edge: Opens::Bottom, dx: 0.0, dy: 6.0, align: Align::Start });
    tip.child("words")
        .is_a(ui_words)
        .set(text("Overlay, anchored to the toggle"));
}

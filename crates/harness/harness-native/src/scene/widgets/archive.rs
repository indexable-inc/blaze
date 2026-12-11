//! Archive pane and row prefabs (ported from `scene/widgets/archive.flecs`).

use harness_native_flecs::prelude::*;
use harness_native_ui_input_api::{Action, Hoverable, Pressable};
use harness_native_ui_layout_api::{Align, Flex, FlexAxis, Justify, LayoutPriority, Lazy, Padding, Size, Sizing};
use harness_native_ui_look_api::{Fill, HoverLook, PressLook, Shape, TextStyle};
use harness_native_ui_text_api::Kip;

pub fn build(w: WorldRef<'_>) {
    let radius_control = w.var::<f32>("radius_control");
    let field_h = w.var::<f32>("field_h");
    let icon_box = w.var::<f32>("icon_box");
    let size_body = w.var::<f32>("size_body");
    let row_h = w.var::<f32>("row_h");
    let kip_archive = w.var::<f32>("kip_archive");
    let chip_radius = w.var::<f32>("chip_radius");
    let chip_h = w.var::<f32>("chip_h");
    let size_run = w.var::<f32>("size_run");
    let weight_row = w.var::<i32>("weight_row");
    let row_pad = w.var::<f32>("row_pad");
    let size_label = w.var::<f32>("size_label");
    let weight_label = w.var::<i32>("weight_label");
    let row_gap = w.var::<f32>("row_gap");
    let size_row = w.var::<f32>("size_row");
    let size_caption = w.var::<f32>("size_caption");
    let arch_took_w = w.var::<f32>("arch_took_w");
    let arch_time_w = w.var::<f32>("arch_time_w");

    let tone_clear = w.var::<Fill>("tone_clear");
    let tone_hover = w.var::<Fill>("tone_hover");
    let tone_press = w.var::<Fill>("tone_press");

    let hn_pane = w.lookup("hn::Pane");
    let hn_disclosure = w.lookup("hn::Disclosure");
    let hn_badge = w.lookup("hn::Badge");
    let ui_column = w.lookup("ui::Column");
    let ui_row = w.lookup("ui::Row");
    let ui_symbol = w.lookup("ui::Symbol");
    let ui_lead = w.lookup("ui::Lead");
    let ui_line = w.lookup("ui::Line");
    let ui_list = w.lookup("ui::List");
    let ui_scroll = w.lookup("ui::Scroll");
    let ui_lazy_column = w.lookup("ui::LazyColumn");
    let ui_node = w.lookup("ui::Node");
    let ui_spacer = w.lookup("ui::Spacer");
    let wash = w.lookup("Wash");
    let faint = w.lookup("Faint");
    let muted = w.lookup("Muted");
    let ink = w.lookup("Ink");

    // hn::ArchivePane
    let pane = w.prefab("hn::ArchivePane").is_a(hn_pane);
    let head = pane
        .child("head")
        .is_a(ui_column)
        .set(Size { w: Sizing::GROW, h: Sizing::FIT })
        .set(Flex { axis: FlexAxis::Column, gap: 10.0, align: Align::Stretch, justify: Justify::Start, wrap: false })
        .set(Padding { l: 18.0, r: 18.0, t: 14.0, b: 6.0 });
    let search = head
        .child("search")
        .is_a(ui_row)
        .is_a(wash)
        .set(Shape { radius: radius_control, n: 4.0, border: 0.0, feather: 0.0 })
        .set(Flex { axis: FlexAxis::Row, gap: 8.0, align: Align::Center, justify: Justify::Start, wrap: false })
        .set(Size { w: Sizing::GROW, h: Sizing::fixed(field_h) })
        .set(Padding { l: 10.0, r: 10.0, t: 0.0, b: 0.0 });
    search
        .child("icon")
        .is_a(ui_symbol)
        .is_a(faint)
        .set(Size { w: Sizing::fixed(icon_box), h: Sizing::fixed(icon_box) });
    search
        .child("text")
        .is_a(ui_lead)
        .is_a(muted)
        .set(TextStyle { size: size_body, line: 16.0, role: 0, bold: 0, ..TextStyle::default() });
    head.child("chips")
        .is_a(ui_list)
        .set(Size { w: Sizing::GROW, h: Sizing::FIT })
        .set(Flex { axis: FlexAxis::Row, gap: 6.0, align: Align::Center, justify: Justify::Start, wrap: false });

    let list = pane
        .child("list")
        .is_a(ui_scroll)
        .set(Flex { axis: FlexAxis::Column, gap: 0.0, align: Align::Stretch, justify: Justify::Start, wrap: false })
        .set(Padding { l: 10.0, r: 10.0, t: 0.0, b: 12.0 });
    list.child("rows")
        .is_a(ui_lazy_column)
        .set(Lazy { count: 0, row: row_h, overscan: 6 })
        .set(Flex { axis: FlexAxis::Column, gap: 1.0, align: Align::Stretch, justify: Justify::Start, wrap: false });
    list.child("empty")
        .is_a(ui_list)
        .set(Size { w: Sizing::GROW, h: Sizing::GROW })
        .set(Flex { axis: FlexAxis::Column, gap: 0.0, align: Align::Center, justify: Justify::Center, wrap: false });

    // hn::KipArchive
    w.prefab("hn::KipArchive").set(Kip {
        mood: ScriptString::from("sleepy"),
        size: kip_archive,
        centre: true,
        settle: false,
    });

    // hn::Chip
    let chip = w
        .prefab("hn::Chip")
        .is_a(ui_row)
        .add(Pressable::id())
        .set(Action { name: ScriptString::from("") })
        .set(tone_clear)
        .set(Shape { radius: chip_radius, n: 4.0, border: 0.0, feather: 0.0 })
        .set(HoverLook { dark: tone_hover.dark, light: tone_hover.light, pad: 0.0, radius: -1.0 })
        .set(PressLook { dark: tone_press.dark, light: tone_press.light })
        .set(Flex { axis: FlexAxis::Row, gap: 0.0, align: Align::Center, justify: Justify::Center, wrap: false })
        .set(Size { w: Sizing::FIT, h: Sizing::fixed(chip_h) })
        .set(Padding { l: 10.0, r: 10.0, t: 0.0, b: 0.0 });
    chip.child("label")
        .is_a(ui_line)
        .is_a(muted)
        .set(TextStyle { size: size_run, line: 15.0, role: 0, bold: 0, weight: weight_row, ..TextStyle::default() });

    // hn::ArchSection
    let section = w
        .prefab("hn::ArchSection")
        .is_a(ui_row)
        .set(Flex { axis: FlexAxis::Row, gap: 0.0, align: Align::End, justify: Justify::Start, wrap: false })
        .set(Size { w: Sizing::GROW, h: Sizing::fixed(row_h) })
        .set(Padding { l: row_pad, r: row_pad, t: 0.0, b: 5.0 });
    section
        .child("label")
        .is_a(ui_line)
        .is_a(faint)
        .set(TextStyle { size: size_label, line: 14.0, role: 0, bold: 1, weight: weight_label, ..TextStyle::default() });

    // hn::ArchRow
    let row = w
        .prefab("hn::ArchRow")
        .is_a(ui_row)
        .add(Pressable::id())
        .set(Action { name: ScriptString::from("") })
        .set(tone_clear)
        .set(Shape { radius: radius_control, n: 4.0, border: 0.0, feather: 0.0 })
        .set(HoverLook { dark: tone_hover.dark, light: tone_hover.light, pad: 0.0, radius: -1.0 })
        .set(PressLook { dark: tone_press.dark, light: tone_press.light })
        .set(Flex { axis: FlexAxis::Row, gap: row_gap, align: Align::Center, justify: Justify::Start, wrap: false })
        .set(Size { w: Sizing::GROW, h: Sizing::fixed(row_h) })
        .set(Padding { l: 2.0, r: row_pad, t: 0.0, b: 0.0 });
    row.child("indent")
        .is_a(ui_node)
        .set(Size { w: Sizing::fixed(0.0), h: Sizing::fixed(1.0) });
    row.child("disclose").is_a(hn_disclosure);
    row.child("glyph")
        .is_a(ui_symbol)
        .set(Size { w: Sizing::fixed(icon_box), h: Sizing::fixed(icon_box) });
    row.child("name")
        .is_a(ui_lead)
        .is_a(ink)
        .set(TextStyle { size: size_row, line: 16.0, role: 0, bold: 0, weight: weight_row, ..TextStyle::default() });
    row.child("under")
        .is_a(ui_lead)
        .is_a(faint)
        .set(LayoutPriority { value: -2.0 })
        .set(TextStyle { size: size_caption, line: 14.0, role: 0, bold: 0, ..TextStyle::default() });
    row.child("spacer").is_a(ui_spacer);
    row.child("status").is_a(hn_badge).set(LayoutPriority { value: 1.0 });
    let took = row
        .child("took")
        .is_a(ui_row)
        .set(Flex { axis: FlexAxis::Row, gap: 0.0, align: Align::Center, justify: Justify::End, wrap: false })
        .set(Size { w: Sizing::fixed(arch_took_w), h: Sizing::fixed(16.0) });
    took.child("text")
        .is_a(ui_line)
        .is_a(faint)
        .set(TextStyle { size: size_caption, line: 14.0, role: 0, bold: 0, ..TextStyle::default() });
    let time = row
        .child("time")
        .is_a(ui_row)
        .set(Flex { axis: FlexAxis::Row, gap: 0.0, align: Align::Center, justify: Justify::End, wrap: false })
        .set(Size { w: Sizing::fixed(arch_time_w), h: Sizing::fixed(16.0) });
    time.child("text")
        .is_a(ui_line)
        .is_a(faint)
        .set(TextStyle { size: size_caption, line: 14.0, role: 0, bold: 0, ..TextStyle::default() });

    // hn::ArchMore
    let more = w
        .prefab("hn::ArchMore")
        .is_a(ui_row)
        .add(Pressable::id())
        .set(Action { name: ScriptString::from("arch:more") })
        .set(tone_clear)
        .set(Shape { radius: radius_control, n: 4.0, border: 0.0, feather: 0.0 })
        .set(HoverLook { dark: tone_hover.dark, light: tone_hover.light, pad: 0.0, radius: -1.0 })
        .set(Flex { axis: FlexAxis::Row, gap: 0.0, align: Align::Center, justify: Justify::Center, wrap: false })
        .set(Size { w: Sizing::GROW, h: Sizing::fixed(row_h) });
    more.child("label")
        .is_a(ui_line)
        .is_a(muted)
        .set(TextStyle { size: size_run, line: 15.0, role: 0, bold: 0, ..TextStyle::default() });

    // hn::ArchNote
    let note = w
        .prefab("hn::ArchNote")
        .is_a(ui_column)
        .set(Flex { axis: FlexAxis::Column, gap: 6.0, align: Align::Center, justify: Justify::Center, wrap: false })
        .set(Size { w: Sizing::FIT, h: Sizing::FIT });
    note.child("kip").is_a(ui_node).add(Hoverable::id());
    note.child("label")
        .is_a(ui_line)
        .is_a(faint)
        .set(TextStyle { size: size_body, line: 16.0, role: 0, bold: 0, ..TextStyle::default() });
}

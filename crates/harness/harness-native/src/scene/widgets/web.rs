//! Embedded browser pane prefabs (`hn::Web*` and `hn::web`, ported from `scene/widgets/web.flecs`).

use crate::app::browser::WebState;
use harness_native_flecs::prelude::*;
use harness_native_ui_input_api::{Action, Cursor, Pointer, Pressable, Tooltip};
use harness_native_ui_layout_api::{Align, AlignSelf, Flex, FlexAxis, Justify, Opens, Padding, Side, Size, Sizing};
use harness_native_ui_look_api::{Fill, Lift, Shape, TextStyle};
use harness_native_ui_node_api::Clip;

fn tok(w: WorldRef<'_>, name: &str) -> f32 {
    w.try_var::<f32>(name)
        .or_else(|| w.try_var::<f64>(name).map(|v| v as f32))
        .or_else(|| w.try_var::<i32>(name).map(|v| v as f32))
        .unwrap_or_else(|| panic!("missing numeric token {name}"))
}

pub fn build(w: WorldRef<'_>) {
    let tone_ground = w.var::<Fill>("tone_ground");
    let tone_wash = w.var::<Fill>("tone_wash");
    let tone_ink = w.var::<Fill>("tone_ink");
    let tone_accent = w.var::<Fill>("tone_accent");

    let radius_control = tok(w, "radius_control");
    let web_url_h = tok(w, "web_url_h");
    let size_caption = tok(w, "size_caption");
    let web_pane_w = tok(w, "web_pane_w");
    let web_toolbar_h = tok(w, "web_toolbar_h");
    let gen_browser_load = tok(w, "gen_browser_load");
    let menu_gap = tok(w, "menu_gap");
    let web_menu_w = tok(w, "web_menu_w");
    let menu_radius = tok(w, "menu_radius");
    let menu_lift_blur = tok(w, "menu_lift_blur");
    let menu_lift_alpha = tok(w, "menu_lift_alpha");
    let menu_lift_dy = tok(w, "menu_lift_dy");
    let web_popup_w = tok(w, "web_popup_w");
    let web_popup_h = tok(w, "web_popup_h");

    w.entity_named("hn::web").set(WebState { view: 0, open: false, width: 0.0 });

    let clip = w
        .prefab("hn::WebClip")
        .is_a(w.lookup("ui::Row"))
        .add(Clip::id())
        .set(tone_ground)
        .set(Size { w: Sizing::fixed(0.0), h: Sizing::GROW })
        .set(Flex { axis: FlexAxis::Row, gap: 0.0, align: Align::Stretch, justify: Justify::Start, wrap: false });
    clip.child("seam").is_a(w.lookup("hn::Seam"));

    let url = w
        .prefab("hn::WebUrl")
        .is_a(w.lookup("ui::Row"))
        .add(Pressable::id())
        .set(Action { name: ScriptString::from("web:url") })
        .set(Cursor { shape: Pointer::Text })
        .set(tone_wash)
        .set(Shape { radius: radius_control, n: 4.0, border: 0.0, feather: 0.0 })
        .set(AlignSelf { align: Align::Center })
        .set(Flex { axis: FlexAxis::Row, gap: 0.0, align: Align::Center, justify: Justify::Start, wrap: false })
        .set(Size { w: Sizing::GROW, h: Sizing::fixed(web_url_h) })
        .set(Padding { l: 10.0, r: 10.0, t: 0.0, b: 0.0 });
    url.child("text")
        .is_a(w.lookup("ui::LineMiddle"))
        .set(tone_ink)
        .set(TextStyle { size: size_caption, line: 16.0, role: 0, bold: 0, ..TextStyle::default() });

    let button = w
        .prefab("hn::WebButton")
        .is_a(w.lookup("ui::IconButton"))
        .set(AlignSelf { align: Align::Center });
    button.child("icon").is_a(w.lookup("ui::Symbol"));

    let pane = w
        .prefab("hn::WebPane")
        .is_a(w.lookup("ui::Column"))
        .set(Size { w: Sizing::fixed(web_pane_w), h: Sizing::GROW })
        .set(Flex { axis: FlexAxis::Column, gap: 0.0, align: Align::Stretch, justify: Justify::Start, wrap: false });

    let bar = pane
        .child("bar")
        .is_a(w.lookup("ui::Row"))
        .add(Clip::id())
        .set(Flex { axis: FlexAxis::Row, gap: 2.0, align: Align::Center, justify: Justify::Start, wrap: false })
        .set(Size { w: Sizing::GROW, h: Sizing::fixed(web_toolbar_h) })
        .set(Padding { l: 8.0, r: 8.0, t: 0.0, b: 0.0 });

    bar.child("back")
        .is_a(w.lookup("hn::WebButton"))
        .set(Action { name: ScriptString::from("web:back") })
        .set(Tooltip { text: ScriptString::from("Back") });
    bar.child("forward")
        .is_a(w.lookup("hn::WebButton"))
        .set(Action { name: ScriptString::from("web:forward") })
        .set(Tooltip { text: ScriptString::from("Forward") });
    bar.child("reload")
        .is_a(w.lookup("hn::WebButton"))
        .set(Action { name: ScriptString::from("web:reload") })
        .set(Tooltip { text: ScriptString::from("Reload") });
    bar.child("url").is_a(w.lookup("hn::WebUrl"));
    bar.child("ext")
        .is_a(w.lookup("hn::WebButton"))
        .set(Action { name: ScriptString::from("web:extensions") })
        .set(Tooltip { text: ScriptString::from("Extensions") });
    bar.child("close")
        .is_a(w.lookup("hn::WebButton"))
        .set(Action { name: ScriptString::from("web:close") })
        .set(Tooltip { text: ScriptString::from("Close") });

    let page = pane
        .child("page")
        .is_a(w.lookup("ui::Browser"))
        .set(Shape { radius: 0.0, n: 4.0, border: 0.0, feather: 0.0 });
    page.child("pic").set(Shape { radius: 0.0, n: 4.0, border: 0.0, feather: 0.0 });
    page.child("load")
        .is_a(w.lookup("ui::Node"))
        .set(AlignSelf { align: Align::Start })
        .set(tone_accent)
        .set(Size { w: Sizing::fixed(0.0), h: Sizing::fixed(gen_browser_load) });

    pane.child("menu").is_a(w.lookup("ui::Node"));

    w.prefab("hn::WebMenu")
        .is_a(w.lookup("ui::Menu"))
        .set(Side { edge: Opens::Bottom, dx: 0.0, dy: menu_gap, align: Align::Start })
        .set(Size { w: Sizing::fixed(web_menu_w), h: Sizing::FIT });

    let popup = w
        .prefab("hn::WebPopup")
        .is_a(w.lookup("ui::Overlay"))
        .set(Padding { l: 0.0, r: 0.0, t: 0.0, b: 0.0 })
        .set(Shape { radius: menu_radius, n: 4.0, border: 1.0, feather: 0.0 })
        .set(Lift { blur: menu_lift_blur, alpha: menu_lift_alpha, dy: menu_lift_dy });
    popup
        .child("page")
        .is_a(w.lookup("ui::Browser"))
        .set(Size { w: Sizing::fixed(web_popup_w), h: Sizing::fixed(web_popup_h) });
}

//! Chat pane, composer, transcript, mentions, activity, and table prefabs (ported from `scene/widgets/chat.flecs`).

use crate::look::{Breath, HoverGroup, HoverShow};
use harness_native_flecs::prelude::*;
use harness_native_ui_input_api::{Action, Cursor, Hoverable, Pointer, Pressable, Tooltip};
use harness_native_ui_layout_api::{
    Align, AlignSelf, Background, FixedSize, Flex, FlexAxis, GrowLimit, Justify, LayoutPriority, LazyStack, Opens, Overlay,
    Padding, Side, Size, SizeKind, Sizing,
};
use harness_native_ui_look_api::{Edge, Fill, HoverLook, PressLook, Shape, Stroke, TextStyle};
use harness_native_ui_motion_api::Pose;
use harness_native_ui_node_api::{Clip, ClipFade, Layer, Level, Placed, Windowed};
use harness_native_ui_spring_api::Spring;
use harness_native_ui_text_api::{Icon, MarkdownText, Picture, Text, Vector};

fn tok(w: WorldRef<'_>, name: &str) -> f32 {
    w.try_var::<f32>(name)
        .or_else(|| w.try_var::<f64>(name).map(|v| v as f32))
        .or_else(|| w.try_var::<i32>(name).map(|v| v as f32))
        .unwrap_or_else(|| panic!("missing numeric token {name}"))
}

fn edge_of(f: Fill) -> Edge {
    Edge { dark: f.dark, light: f.light }
}

fn stroke_of(f: Fill) -> Stroke {
    Stroke { dark: f.dark, light: f.light }
}

fn hover_of(f: Fill, pad: f32, radius: f32) -> HoverLook {
    HoverLook { dark: f.dark, light: f.light, pad, radius }
}

fn press_of(f: Fill) -> PressLook {
    PressLook { dark: f.dark, light: f.light }
}

pub fn build(w: WorldRef<'_>) {
    let tone_ground = w.var::<Fill>("tone_ground");
    let tone_card = w.var::<Fill>("tone_card");
    let tone_raised = w.var::<Fill>("tone_raised");
    let tone_well = w.var::<Fill>("tone_well");
    let tone_aside = w.var::<Fill>("tone_aside");
    let tone_aside_line = w.var::<Fill>("tone_aside_line");
    let tone_line = w.var::<Fill>("tone_line");
    let tone_line_strong = w.var::<Fill>("tone_line_strong");
    let tone_ink = w.var::<Fill>("tone_ink");
    let tone_ink_strong = w.var::<Fill>("tone_ink_strong");
    let tone_ink_muted = w.var::<Fill>("tone_ink_muted");
    let tone_ink_faint = w.var::<Fill>("tone_ink_faint");
    let tone_clear = w.var::<Fill>("tone_clear");
    let tone_hover = w.var::<Fill>("tone_hover");
    let tone_press = w.var::<Fill>("tone_press");
    let tone_wash = w.var::<Fill>("tone_wash");
    let tone_link = w.var::<Fill>("tone_link");
    let tone_code_ink = w.var::<Fill>("tone_code_ink");
    let tone_error = w.var::<Fill>("tone_error");

    let chat_fade_len = tok(w, "chat_fade_len");
    let chat_row_estimate = tok(w, "chat_row_estimate");
    let chat_w = tok(w, "chat_w");
    let chat_pad = tok(w, "chat_pad");
    let chat_foot_pad_t = tok(w, "chat_foot_pad_t");
    let chat_foot_pad_b = tok(w, "chat_foot_pad_b");
    let chat_activity_gap = tok(w, "chat_activity_gap");
    let chat_queued_gap = tok(w, "chat_queued_gap");
    let chat_composer_radius = tok(w, "chat_composer_radius");
    let chat_composer_gap = tok(w, "chat_composer_gap");
    let chat_composer_pad = tok(w, "chat_composer_pad");
    let chat_composer_pad_t = tok(w, "chat_composer_pad_t");
    let chat_composer_pad_b = tok(w, "chat_composer_pad_b");
    let chat_composer_text_inset = tok(w, "chat_composer_text_inset");
    let chat_attach_gap = tok(w, "chat_attach_gap");
    let textarea_grow_share = tok(w, "textarea_grow_share");
    let chat_input_keep = tok(w, "chat_input_keep");
    let chat_bar_gap = tok(w, "chat_bar_gap");
    let chat_send = tok(w, "chat_send");
    let tree_effort_w = tok(w, "tree_effort_w");
    let chat_pick_h = tok(w, "chat_pick_h");
    let chat_bar_trail = tok(w, "chat_bar_trail");

    let size_caption = tok(w, "size_caption");
    let size_chrome = tok(w, "size_chrome");
    let line_chrome = tok(w, "line_chrome");
    let size_body = tok(w, "size_body");
    let size_code = tok(w, "size_code");
    let size_chat = tok(w, "size_chat");
    let line_chat = tok(w, "line_chat");
    let line_chat_code = tok(w, "line_chat_code");
    let line_chat_bubble = tok(w, "line_chat_bubble");
    let size_chat_h1 = tok(w, "size_chat_h1");
    let line_chat_h1 = tok(w, "line_chat_h1");
    let chat_h1_above = tok(w, "chat_h1_above");
    let chat_h1_below = tok(w, "chat_h1_below");
    let size_chat_h2 = tok(w, "size_chat_h2");
    let line_chat_h2 = tok(w, "line_chat_h2");
    let chat_h2_above = tok(w, "chat_h2_above");
    let chat_h2_below = tok(w, "chat_h2_below");
    let size_chat_h3 = tok(w, "size_chat_h3");
    let line_chat_h3 = tok(w, "line_chat_h3");
    let chat_h3_above = tok(w, "chat_h3_above");
    let chat_h3_below = tok(w, "chat_h3_below");
    let size_chat_bullet = tok(w, "size_chat_bullet");

    let chat_effort_gap = tok(w, "chat_effort_gap");
    let chat_effort_h = tok(w, "chat_effort_h");
    let chat_effort_lead = tok(w, "chat_effort_lead");
    let chat_pick_gap = tok(w, "chat_pick_gap");
    let chat_effort_bar_radius = tok(w, "chat_effort_bar_radius");
    let chat_effort_bar_w = tok(w, "chat_effort_bar_w");
    let chat_effort_floor = tok(w, "chat_effort_floor");

    let menu_gap = tok(w, "menu_gap");
    let menu_pad = tok(w, "menu_pad");
    let menu_label_x = tok(w, "menu_label_x");
    let menu_item_pad_r = tok(w, "menu_item_pad_r");
    let menu_gutter_l = tok(w, "menu_gutter_l");
    let chat_pick_menu_w = tok(w, "chat_pick_menu_w");
    let chat_pick_detail_h = tok(w, "chat_pick_detail_h");
    let chat_pick_detail_t = tok(w, "chat_pick_detail_t");
    let chat_pick_detail_b = tok(w, "chat_pick_detail_b");
    let size_chat_pick_detail = tok(w, "size_chat_pick_detail");
    let line_chat_pick_detail = tok(w, "line_chat_pick_detail");
    let chat_pick_level_t = tok(w, "chat_pick_level_t");
    let chat_pick_level_b = tok(w, "chat_pick_level_b");

    let chat_mention_w = tok(w, "chat_mention_w");
    let chat_mention_preview_w = tok(w, "chat_mention_preview_w");
    let chat_mention_preview_h = tok(w, "chat_mention_preview_h");
    let chat_mention_preview_pad = tok(w, "chat_mention_preview_pad");
    let chat_mention_icon = tok(w, "chat_mention_icon");
    let inline_peek_gap = tok(w, "inline_peek_gap");
    let inline_peek_radius = tok(w, "inline_peek_radius");
    let inline_peek_pad = tok(w, "inline_peek_pad");
    let size_peek_meta = tok(w, "size_peek_meta");
    let line_peek_meta = tok(w, "line_peek_meta");
    let size_peek_body = tok(w, "size_peek_body");
    let line_peek_title = tok(w, "line_peek_title");

    let chat_bar_h = tok(w, "chat_bar_h");
    let chat_ring = tok(w, "chat_ring");
    let chat_ring_stroke = tok(w, "chat_ring_stroke");
    let chat_plan_gap = tok(w, "chat_plan_gap");
    let chat_plan_lead = tok(w, "chat_plan_lead");
    let chat_plan_trail = tok(w, "chat_plan_trail");
    let chat_plan_meter_radius = tok(w, "chat_plan_meter_radius");
    let chat_plan_meter_w = tok(w, "chat_plan_meter_w");
    let chat_plan_meter_h = tok(w, "chat_plan_meter_h");
    let chat_working = tok(w, "chat_working");
    let chat_working_stroke = tok(w, "chat_working_stroke");
    let chat_working_breath = tok(w, "chat_working_breath");

    let chat_bubble_lead = tok(w, "chat_bubble_lead");
    let chat_gap_turn = tok(w, "chat_gap_turn");
    let chat_gap_reply = tok(w, "chat_gap_reply");
    let chat_block_half = tok(w, "chat_block_half");
    let chat_turn_steps = tok(w, "chat_turn_steps");
    let chat_turn_steps_icon = tok(w, "chat_turn_steps_icon");
    let chat_turn_steps_gap = tok(w, "chat_turn_steps_gap");
    let chat_bubble_pad_x = tok(w, "chat_bubble_pad_x");
    let chat_bubble_pad_y = tok(w, "chat_bubble_pad_y");
    let chat_bubble_radius = tok(w, "chat_bubble_radius");
    let chat_bubble_max_w = tok(w, "chat_bubble_max_w");

    let chat_aside_gap = tok(w, "chat_aside_gap");
    let chat_aside_radius = tok(w, "chat_aside_radius");
    let chat_aside_head_gap = tok(w, "chat_aside_head_gap");
    let chat_aside_pad_x = tok(w, "chat_aside_pad_x");
    let chat_aside_pad_t = tok(w, "chat_aside_pad_t");
    let chat_aside_pad_b = tok(w, "chat_aside_pad_b");
    let chat_aside_close = tok(w, "chat_aside_close");
    let chat_aside_icon = tok(w, "chat_aside_icon");

    let chat_attach_below = tok(w, "chat_attach_below");
    let chat_attach_radius = tok(w, "chat_attach_radius");
    let chat_attach_inset = tok(w, "chat_attach_inset");
    let chat_attach_remove = tok(w, "chat_attach_remove");
    let chat_attach_icon = tok(w, "chat_attach_icon");
    let chat_ref_w = tok(w, "chat_ref_w");

    let chat_activity_radius = tok(w, "chat_activity_radius");
    let chat_activity_icon_gap = tok(w, "chat_activity_icon_gap");
    let chat_activity_max_w = tok(w, "chat_activity_max_w");
    let chat_activity_h = tok(w, "chat_activity_h");
    let chat_activity_pad = tok(w, "chat_activity_pad");
    let chat_activity_icon = tok(w, "chat_activity_icon");
    let chat_activity_pop_gap = tok(w, "chat_activity_pop_gap");
    let chat_activity_pop_w = tok(w, "chat_activity_pop_w");
    let chat_activity_pop_pad = tok(w, "chat_activity_pop_pad");
    let chat_activity_pop_item = tok(w, "chat_activity_pop_item");
    let chat_queued_fade = tok(w, "chat_queued_fade");
    let chat_code_radius = tok(w, "chat_code_radius");

    let chat_list_inset = tok(w, "chat_list_inset");
    let chat_item_half = tok(w, "chat_item_half");
    let chat_list_mark_w = tok(w, "chat_list_mark_w");
    let radius_control = tok(w, "radius_control");
    let chat_tool_h = tok(w, "chat_tool_h");
    let chat_line_pad = tok(w, "chat_line_pad");
    let chat_line_status = tok(w, "chat_line_status");
    let chat_line_word_gap = tok(w, "chat_line_word_gap");
    let chat_line_chevron = tok(w, "chat_line_chevron");
    let chat_guide_x = tok(w, "chat_guide_x");
    let chat_guide_w = tok(w, "chat_guide_w");
    let chat_line_inset = tok(w, "chat_line_inset");
    let chat_nest = tok(w, "chat_nest");

    let md_full = MarkdownText {
        chip_dark: tone_wash.dark,
        chip_light: tone_wash.light,
        link_dark: tone_link.dark,
        link_light: tone_link.light,
        code_dark: tone_code_ink.dark,
        code_light: tone_code_ink.light,
        strong_dark: tone_ink_strong.dark,
        strong_light: tone_ink_strong.light,
        chip_radius: chat_code_radius,
    };

    let chat_pane = w
        .prefab("hn::ChatPane")
        .is_a(w.lookup("hn::Pane"))
        .set(tone_ground);
    chat_pane.child("lantern").is_a(w.lookup("ui::Lamp"));

    let list = chat_pane
        .child("list")
        .is_a(w.lookup("ui::Scroll"))
        .set(Cursor { shape: Pointer::Text })
        .set(ClipFade { len: chat_fade_len })
        .set(Flex { axis: FlexAxis::Column, gap: 0.0, align: Align::Center, justify: Justify::End, wrap: false });
    list.child("rows")
        .is_a(w.lookup("ui::LazyList"))
        .set(LazyStack { estimate: chat_row_estimate, overscan: 600.0 })
        .set(Size {
            w: Sizing { kind: SizeKind::Grow, value: 1.0, min: 0.0, max: chat_w + 2.0 * chat_pad },
            h: Sizing::FIT,
        })
        .set(Padding { l: chat_pad, r: chat_pad, t: 12.0, b: 20.0 });

    chat_pane.child("peek").is_a(w.lookup("ui::Node")).add(Overlay::id());

    let foot = chat_pane
        .child("foot")
        .is_a(w.lookup("ui::Column"))
        .set(tone_ground)
        .set(Flex { axis: FlexAxis::Column, gap: 0.0, align: Align::Center, justify: Justify::Start, wrap: false })
        .set(Size { w: Sizing::GROW, h: Sizing::FIT })
        .set(Padding { l: chat_pad, r: chat_pad, t: chat_foot_pad_t, b: chat_foot_pad_b });
    foot.child("activity")
        .is_a(w.lookup("ui::Row"))
        .set(Flex { axis: FlexAxis::Row, gap: chat_activity_gap, align: Align::Center, justify: Justify::Start, wrap: true })
        .set(Size {
            w: Sizing { kind: SizeKind::Grow, value: 1.0, min: 0.0, max: chat_w },
            h: Sizing::FIT,
        });
    foot.child("activity_pop").is_a(w.lookup("ui::Node")).add(Overlay::id());
    foot.child("aside")
        .is_a(w.lookup("ui::Column"))
        .set(Flex { axis: FlexAxis::Column, gap: 0.0, align: Align::Stretch, justify: Justify::Start, wrap: false })
        .set(Size {
            w: Sizing { kind: SizeKind::Grow, value: 1.0, min: 0.0, max: chat_w },
            h: Sizing::FIT,
        });
    foot.child("queued")
        .is_a(w.lookup("ui::Column"))
        .set(Flex { axis: FlexAxis::Column, gap: chat_queued_gap, align: Align::Stretch, justify: Justify::Start, wrap: false })
        .set(Size {
            w: Sizing { kind: SizeKind::Grow, value: 1.0, min: 0.0, max: chat_w },
            h: Sizing::FIT,
        });
    foot.child("external")
        .is_a(w.lookup("ui::Column"))
        .set(Flex { axis: FlexAxis::Column, gap: 0.0, align: Align::Center, justify: Justify::Start, wrap: false })
        .set(Size {
            w: Sizing { kind: SizeKind::Grow, value: 1.0, min: 0.0, max: chat_w },
            h: Sizing::FIT,
        });

    let card = foot
        .child("card")
        .is_a(w.lookup("ui::Column"))
        .set(tone_card)
        .set(edge_of(tone_line_strong))
        .set(Shape { radius: chat_composer_radius, n: 4.0, border: 1.0, feather: 0.0 })
        .set(Cursor { shape: Pointer::Text })
        .add(Pressable::id())
        .set(Action { name: ScriptString::from("chat:focus") })
        .set(Flex { axis: FlexAxis::Column, gap: chat_composer_gap, align: Align::Stretch, justify: Justify::Start, wrap: false })
        .set(Size {
            w: Sizing { kind: SizeKind::Grow, value: 1.0, min: 0.0, max: chat_w },
            h: Sizing::FIT,
        })
        .set(Padding { l: chat_composer_pad, r: chat_composer_pad, t: chat_composer_pad_t, b: chat_composer_pad_b });
    card.child("mention").is_a(w.lookup("ui::Node")).add(Overlay::id());

    let entry = card
        .child("entry")
        .is_a(w.lookup("ui::Column"))
        .set(Flex { axis: FlexAxis::Column, gap: 0.0, align: Align::Stretch, justify: Justify::Start, wrap: false })
        .set(Size { w: Sizing::GROW, h: Sizing::FIT })
        .set(Padding { l: chat_composer_text_inset, r: chat_composer_text_inset, t: 0.0, b: 0.0 });
    entry
        .child("attach")
        .is_a(w.lookup("ui::Row"))
        .set(Flex { axis: FlexAxis::Row, gap: chat_attach_gap, align: Align::Start, justify: Justify::Start, wrap: true })
        .set(Size { w: Sizing::GROW, h: Sizing::FIT });
    entry
        .child("area")
        .is_a(w.lookup("ui::field::GrowingTextArea"))
        .set(GrowLimit { share: textarea_grow_share, keep: chat_input_keep });

    let bar = card
        .child("bar")
        .is_a(w.lookup("ui::Row"))
        .set(Cursor { shape: Pointer::Arrow })
        .set(Flex { axis: FlexAxis::Row, gap: chat_bar_gap, align: Align::Center, justify: Justify::Start, wrap: false })
        .set(Size { w: Sizing::GROW, h: Sizing::fixed(chat_send) });
    let bar_label = bar.child("label").is_a(w.lookup("hn::ChatBarControl"));
    bar_label.child("text").is_a(w.lookup("hn::ChatBarWord"));
    bar.child("effort")
        .is_a(w.lookup("hn::ChatBarControl"))
        .set(Size { w: Sizing::fixed(tree_effort_w), h: Sizing::fixed(chat_pick_h) })
        .set(Padding { l: 0.0, r: 0.0, t: 0.0, b: 0.0 });
    bar.child("spacer").is_a(w.lookup("ui::Spacer"));
    bar.child("understand")
        .is_a(w.lookup("ui::Row"))
        .set(Padding { l: 0.0, r: chat_bar_trail, t: 0.0, b: 0.0 });
    bar.child("context")
        .is_a(w.lookup("ui::Row"))
        .set(Padding { l: 0.0, r: chat_bar_trail, t: 0.0, b: 0.0 });
    bar.child("context_pop").is_a(w.lookup("ui::Node")).add(Overlay::id());
    bar.child("send").is_a(w.lookup("ui::Row"));

    let external_note = w
        .prefab("hn::ExternalChatNote")
        .is_a(w.lookup("ui::Row"))
        .set(Flex { axis: FlexAxis::Row, gap: 0.0, align: Align::Center, justify: Justify::Center, wrap: false })
        .set(Size {
            w: Sizing { kind: SizeKind::Grow, value: 1.0, min: 0.0, max: chat_w },
            h: Sizing::FIT,
        })
        .set(Padding { l: 0.0, r: 0.0, t: chat_foot_pad_t, b: chat_foot_pad_b });
    external_note
        .child("words")
        .is_a(w.lookup("ui::Line"))
        .is_a(w.lookup("Faint"))
        .set(TextStyle { size: size_caption, line: line_chrome, role: 0, bold: 0, ..TextStyle::default() });

    w.prefab("hn::ChatEffort")
        .is_a(w.lookup("ui::Row"))
        .set(Flex { axis: FlexAxis::Row, gap: chat_effort_gap, align: Align::End, justify: Justify::Start, wrap: false })
        .set(Size { w: Sizing::FIT, h: Sizing::fixed(chat_effort_h) })
        .set(Padding { l: chat_effort_lead - chat_pick_gap, r: chat_pick_gap, t: 0.0, b: 0.0 });

    w.prefab("hn::ChatEffortBar")
        .is_a(w.lookup("ui::Node"))
        .set(tone_ink_faint)
        .set(Shape { radius: chat_effort_bar_radius, n: 4.0, border: 0.0, feather: 0.0 })
        .set(Size {
            w: Sizing::fixed(chat_effort_bar_w),
            h: Sizing { kind: SizeKind::Fixed, value: chat_effort_h, min: chat_effort_h * chat_effort_floor, max: 0.0 },
        });

    let pick_menu = w
        .prefab("hn::ChatPickMenu")
        .is_a(w.lookup("ui::Menu"))
        .set(Side { edge: Opens::Right, dx: menu_gap, dy: 0.0, align: Align::Start })
        .set(Size { w: Sizing::fixed(chat_pick_menu_w), h: Sizing::FIT });
    pick_menu
        .child("models")
        .is_a(w.lookup("ui::Column"))
        .set(Flex { axis: FlexAxis::Column, gap: 0.0, align: Align::Stretch, justify: Justify::Start, wrap: false })
        .set(Size { w: Sizing::GROW, h: Sizing::FIT });
    pick_menu
        .child("effort")
        .is_a(w.lookup("ui::Column"))
        .set(Flex { axis: FlexAxis::Column, gap: 0.0, align: Align::Stretch, justify: Justify::Start, wrap: false })
        .set(Size { w: Sizing::GROW, h: Sizing::FIT });

    let mention = w
        .prefab("hn::ChatMention")
        .is_a(w.lookup("ui::MenuPlate"))
        .add(Placed::id())
        .add(Windowed::id())
        .set(Layer { level: Level::Overlay })
        .set(Side { edge: Opens::Top, dx: 0.0, dy: menu_gap, align: Align::Start })
        .set(Flex { axis: FlexAxis::Row, gap: menu_pad, align: Align::Stretch, justify: Justify::Start, wrap: false })
        .set(Size { w: Sizing::FIT, h: Sizing::FIT });
    let mention_list = mention
        .child("list")
        .is_a(w.lookup("ui::Column"))
        .set(Flex { axis: FlexAxis::Column, gap: 0.0, align: Align::Stretch, justify: Justify::Start, wrap: false })
        .set(Size { w: Sizing::fixed(chat_mention_w), h: Sizing::FIT });
    mention_list
        .child("items")
        .is_a(w.lookup("ui::Column"))
        .set(Flex { axis: FlexAxis::Column, gap: 0.0, align: Align::Stretch, justify: Justify::Start, wrap: false })
        .set(Size { w: Sizing::GROW, h: Sizing::FIT });
    mention.child("seam").is_a(w.lookup("hn::Seam"));
    mention
        .child("preview")
        .is_a(w.lookup("ui::Column"))
        .add(Clip::id())
        .set(Flex { axis: FlexAxis::Column, gap: inline_peek_gap, align: Align::Stretch, justify: Justify::Start, wrap: false })
        .set(Size { w: Sizing::fixed(chat_mention_preview_w), h: Sizing::fixed(chat_mention_preview_h) })
        .set(Padding {
            l: chat_mention_preview_pad,
            r: chat_mention_preview_pad,
            t: chat_mention_preview_pad,
            b: chat_mention_preview_pad,
        });

    w.prefab("hn::ChatMentionHead")
        .is_a(w.lookup("ui::LineMiddle"))
        .is_a(w.lookup("Muted"))
        .set(Size { w: Sizing::GROW, h: Sizing::FIT })
        .set(TextStyle { size: size_peek_meta, line: line_peek_meta, role: 0, bold: 0, ..TextStyle::default() });

    w.prefab("hn::ChatMentionCode")
        .is_a(w.lookup("ui::Words"))
        .set(tone_ink)
        .set(FixedSize { h: true, v: false })
        .set(Size { w: Sizing::FIT, h: Sizing::FIT })
        .set(TextStyle { size: size_code, line: line_chat_code, role: 9, bold: 0, ..TextStyle::default() });

    w.prefab("hn::ChatMentionImage")
        .is_a(w.lookup("ui::Node"))
        .set(Picture { handle: ScriptString::default() })
        .add(Clip::id())
        .set(Shape { radius: inline_peek_radius, n: 4.0, border: 0.0, feather: 0.0 });

    let mention_item = w.prefab("hn::ChatMentionItem").is_a(w.lookup("ui::MenuItem"));
    let mi_lead = mention_item.child("lead");
    mi_lead
        .child("icon")
        .is_a(w.lookup("ui::Art"))
        .set(Size { w: Sizing::fixed(chat_mention_icon), h: Sizing::fixed(chat_mention_icon) });
    mi_lead
        .child("after")
        .is_a(w.lookup("ui::Node"))
        .set(Size { w: Sizing::fixed(0.0), h: Sizing::fixed(1.0) });

    let pick_models = w
        .prefab("hn::ChatPickModels")
        .is_a(w.lookup("ui::Column"))
        .set(Flex { axis: FlexAxis::Column, gap: 0.0, align: Align::Stretch, justify: Justify::Start, wrap: false })
        .set(Size { w: Sizing::GROW, h: Sizing::FIT });
    pick_models.child("filter").is_a(w.lookup("ui::MenuFilter"));
    pick_models.child("rule").is_a(w.lookup("ui::MenuSep"));
    pick_models
        .child("items")
        .is_a(w.lookup("ui::Column"))
        .set(Flex { axis: FlexAxis::Column, gap: 0.0, align: Align::Stretch, justify: Justify::Start, wrap: false })
        .set(Size { w: Sizing::GROW, h: Sizing::FIT });
    pick_models
        .child("detail")
        .is_a(w.lookup("ui::Column"))
        .add(Clip::id())
        .set(Flex { axis: FlexAxis::Column, gap: 0.0, align: Align::Stretch, justify: Justify::Start, wrap: false })
        .set(Size { w: Sizing::GROW, h: Sizing::fixed(chat_pick_detail_h) });

    let pick_detail = w
        .prefab("hn::ChatPickDetail")
        .is_a(w.lookup("ui::Row"))
        .set(Flex { axis: FlexAxis::Row, gap: 0.0, align: Align::Start, justify: Justify::Start, wrap: false })
        .set(Size { w: Sizing::GROW, h: Sizing::FIT })
        .set(Padding { l: menu_label_x, r: menu_item_pad_r, t: chat_pick_detail_t, b: chat_pick_detail_b });
    pick_detail
        .child("words")
        .is_a(w.lookup("ui::Words"))
        .set(tone_ink_muted)
        .set(Size { w: Sizing::GROW, h: Sizing::FIT })
        .set(TextStyle {
            size: size_chat_pick_detail,
            line: line_chat_pick_detail,
            role: 0,
            bold: 0,
            ..TextStyle::default()
        });

    let pick_effort = w
        .prefab("hn::ChatPickEffort")
        .is_a(w.lookup("ui::Column"))
        .set(Flex { axis: FlexAxis::Column, gap: 0.0, align: Align::Stretch, justify: Justify::Start, wrap: false })
        .set(Size { w: Sizing::GROW, h: Sizing::FIT })
        .set(Padding { l: menu_gutter_l, r: menu_gutter_l, t: chat_pick_level_t, b: chat_pick_level_b });
    pick_effort.child("slider").is_a(w.lookup("ui::LevelSlider"));

    let chat_context = w
        .prefab("hn::ChatContext")
        .is_a(w.lookup("ui::Row"))
        .add(Hoverable::id())
        .add(Pressable::id())
        .set(Cursor { shape: Pointer::Arrow })
        .set(Flex { axis: FlexAxis::Row, gap: 0.0, align: Align::Center, justify: Justify::Center, wrap: false })
        .set(Size { w: Sizing::fixed(chat_bar_h), h: Sizing::fixed(chat_bar_h) });
    let ctx_ring = chat_context
        .child("ring")
        .is_a(w.lookup("ui::ZStack"))
        .set(Size { w: Sizing::fixed(chat_ring), h: Sizing::fixed(chat_ring) });
    ctx_ring
        .child("track")
        .is_a(w.lookup("ui::Node"))
        .add(Overlay::id())
        .set(tone_clear)
        .set(stroke_of(tone_ink_faint))
        .set(Vector {
            d: ScriptString::from("M6 1 A5 5 0 1 1 6 11 A5 5 0 1 1 6 1"),
            view_x: 0.0,
            view_y: 0.0,
            view_w: 12.0,
            view_h: 12.0,
            stroke_w: chat_ring_stroke,
            ..Vector::default()
        });
    ctx_ring
        .child("arc")
        .is_a(w.lookup("ui::Node"))
        .add(Overlay::id())
        .set(tone_clear)
        .set(stroke_of(tone_ink_muted))
        .set(Vector {
            d: ScriptString::default(),
            view_x: 0.0,
            view_y: 0.0,
            view_w: 12.0,
            view_h: 12.0,
            stroke_w: chat_ring_stroke,
            ..Vector::default()
        });

    let ctx_tone = w.prefab("hn::ChatContextTone");
    ctx_tone.child("ok").set(tone_ink_muted);
    ctx_tone.child("warn").set(tone_ink_strong);
    ctx_tone.child("full").set(tone_error);

    w.prefab("hn::SidebarContext")
        .is_a(chat_context)
        .set(Size { w: Sizing::fixed(chat_ring + 4.0), h: Sizing::fixed(chat_pick_h) });

    let chat_plan = w
        .prefab("hn::ChatPlan")
        .is_a(w.lookup("ui::Row"))
        .add(Hoverable::id())
        .set(Cursor { shape: Pointer::Arrow })
        .set(Tooltip { text: ScriptString::default() })
        .set(Flex { axis: FlexAxis::Row, gap: chat_plan_gap, align: Align::Center, justify: Justify::Start, wrap: false })
        .set(Size { w: Sizing::FIT, h: Sizing::fixed(chat_bar_h) })
        .set(Padding { l: chat_plan_lead, r: chat_plan_trail, t: 0.0, b: 0.0 });
    let plan_track = chat_plan
        .child("track")
        .is_a(w.lookup("ui::Row"))
        .set(tone_ink_faint)
        .set(Shape { radius: chat_plan_meter_radius, n: 4.0, border: 0.0, feather: 0.0 })
        .set(Flex { axis: FlexAxis::Row, gap: 0.0, align: Align::Center, justify: Justify::Start, wrap: false })
        .set(Size { w: Sizing::fixed(chat_plan_meter_w), h: Sizing::fixed(chat_plan_meter_h) });
    plan_track
        .child("fill")
        .is_a(w.lookup("ui::Node"))
        .set(tone_ink_muted)
        .set(Shape { radius: chat_plan_meter_radius, n: 4.0, border: 0.0, feather: 0.0 })
        .set(Size { w: Sizing::fixed(0.0), h: Sizing::fixed(chat_plan_meter_h) });
    chat_plan
        .child("words")
        .is_a(w.lookup("ui::Line"))
        .set(tone_ink_muted)
        .set(TextStyle { size: size_chrome, line: line_chrome, role: 0, bold: 0, ..TextStyle::default() });

    let chat_working = w
        .prefab("hn::ChatWorking")
        .is_a(w.lookup("ui::Row"))
        .set(Tooltip { text: ScriptString::from("Working  esc to stop") })
        .set(Flex { axis: FlexAxis::Row, gap: 0.0, align: Align::Center, justify: Justify::Center, wrap: false })
        .set(Size { w: Sizing::fixed(chat_working), h: Sizing::fixed(chat_working) });
    chat_working
        .child("ring")
        .is_a(w.lookup("ui::Node"))
        .add(Overlay::id())
        .set(tone_clear)
        .set(stroke_of(tone_ink_muted))
        .set(Vector {
            d: ScriptString::from("M10 1 A9 9 0 1 1 10 19 A9 9 0 1 1 10 1"),
            view_x: 0.0,
            view_y: 0.0,
            view_w: 20.0,
            view_h: 20.0,
            inset_l: 0.0,
            inset_t: 0.0,
            inset_r: 0.0,
            inset_b: 0.0,
            stroke_w: chat_working_stroke * 20.0 / chat_working,
            ..Vector::default()
        })
        .set(Breath { spring: Spring { x: 1.0, v: 0.0 }, up: false, low: chat_working_breath });

    let chat_user = w
        .prefab("hn::ChatUser")
        .is_a(w.lookup("ui::Row"))
        .add(HoverGroup::id())
        .set(Flex { axis: FlexAxis::Row, gap: 0.0, align: Align::Start, justify: Justify::End, wrap: false })
        .set(Size { w: Sizing::GROW, h: Sizing::FIT })
        .set(Padding { l: chat_bubble_lead, r: 0.0, t: chat_gap_turn - chat_block_half, b: chat_gap_reply - chat_block_half });
    chat_user
        .child("steps")
        .is_a(w.lookup("ui::Row"))
        .set(Flex { axis: FlexAxis::Row, gap: 0.0, align: Align::Center, justify: Justify::End, wrap: false })
        .set(Size { w: Sizing::FIT, h: Sizing::FIT })
        .set(Padding {
            l: 0.0,
            r: chat_turn_steps_gap,
            t: chat_bubble_pad_y + line_chat_bubble / 2.0 - chat_turn_steps / 2.0,
            b: 0.0,
        });
    let user_bubble = chat_user
        .child("bubble")
        .is_a(w.lookup("ui::Bubble"))
        .set(tone_raised)
        .set(Padding { l: chat_bubble_pad_x, r: chat_bubble_pad_x, t: chat_bubble_pad_y, b: chat_bubble_pad_y })
        .set(Shape { radius: chat_bubble_radius, n: 4.0, border: 0.0, feather: 0.0 })
        .set(Size {
            w: Sizing { kind: SizeKind::Fit, value: 0.0, min: 0.0, max: chat_bubble_max_w },
            h: Sizing::FIT,
        });
    user_bubble
        .child("text")
        .is_a(w.lookup("ui::Words"))
        .set(Cursor { shape: Pointer::Text })
        .set(tone_ink_strong)
        .set(TextStyle { size: size_chat, line: line_chat_bubble, role: 0, bold: 0, ..TextStyle::default() });

    let chat_aside = w
        .prefab("hn::ChatAside")
        .is_a(w.lookup("ui::Column"))
        .set(Flex { axis: FlexAxis::Column, gap: 0.0, align: Align::Stretch, justify: Justify::Start, wrap: false })
        .set(Size { w: Sizing::GROW, h: Sizing::FIT })
        .set(Padding { l: 0.0, r: 0.0, t: 0.0, b: chat_aside_gap });
    let aside_plate = chat_aside
        .child("plate")
        .is_a(w.lookup("ui::Column"))
        .set(tone_aside)
        .set(edge_of(tone_aside_line))
        .set(Shape { radius: chat_aside_radius, n: 4.0, border: 1.0, feather: 0.0 })
        .set(Cursor { shape: Pointer::Arrow })
        .set(Flex { axis: FlexAxis::Column, gap: chat_aside_head_gap, align: Align::Stretch, justify: Justify::Start, wrap: false })
        .set(Size { w: Sizing::GROW, h: Sizing::FIT })
        .set(Padding { l: chat_aside_pad_x, r: chat_aside_pad_x, t: chat_aside_pad_t, b: chat_aside_pad_b });
    let aside_head = aside_plate
        .child("head")
        .is_a(w.lookup("ui::Row"))
        .set(Flex { axis: FlexAxis::Row, gap: chat_bar_gap, align: Align::Center, justify: Justify::Start, wrap: false })
        .set(Size { w: Sizing::GROW, h: Sizing::fixed(chat_bar_h) });
    aside_head
        .child("label")
        .is_a(w.lookup("ui::Line"))
        .set(Text { s: ScriptString::from("Aside") })
        .set(tone_ink_muted)
        .set(TextStyle { size: size_chrome, line: line_chrome, role: 0, bold: 0, ..TextStyle::default() });
    aside_head
        .child("act")
        .is_a(w.lookup("ui::Row"))
        .set(Flex { axis: FlexAxis::Row, gap: 0.0, align: Align::Center, justify: Justify::Start, wrap: false })
        .set(Size { w: Sizing::FIT, h: Sizing::FIT });
    aside_head.child("spacer").is_a(w.lookup("ui::Spacer"));
    let aside_close = aside_head
        .child("close")
        .is_a(w.lookup("ui::IconButton"))
        .set(Action { name: ScriptString::default() })
        .set(Tooltip { text: ScriptString::from("Close  esc") })
        .set(AlignSelf { align: Align::Center })
        .set(Size { w: Sizing::fixed(chat_aside_close), h: Sizing::fixed(chat_aside_close) });
    aside_close
        .child("icon")
        .is_a(w.lookup("ui::Symbol"))
        .set(Size { w: Sizing::fixed(chat_aside_icon), h: Sizing::fixed(chat_aside_icon) });
    aside_plate
        .child("body")
        .is_a(w.lookup("ui::Column"))
        .set(Cursor { shape: Pointer::Text })
        .set(Flex { axis: FlexAxis::Column, gap: 0.0, align: Align::Stretch, justify: Justify::Start, wrap: false })
        .set(Size { w: Sizing::GROW, h: Sizing::FIT });

    w.prefab("hn::ChatAsideWorking")
        .is_a(chat_working)
        .set(Tooltip { text: ScriptString::from("Asking aside  esc to close") });

    w.prefab("hn::ChatUserUnder")
        .is_a(chat_user)
        .set(Padding { l: chat_bubble_lead, r: 0.0, t: 0.0, b: chat_gap_reply - chat_block_half });

    let chat_attach = w
        .prefab("hn::ChatAttach")
        .is_a(w.lookup("ui::ZStack"))
        .add(HoverGroup::id())
        .set(Cursor { shape: Pointer::Arrow })
        .set(Flex { axis: FlexAxis::Z, gap: 0.0, align: Align::Start, justify: Justify::Start, wrap: false })
        .set(Size { w: Sizing::FIT, h: Sizing::FIT })
        .set(Padding { l: 0.0, r: 0.0, t: 0.0, b: chat_attach_below });
    chat_attach
        .child("pic")
        .is_a(w.lookup("ui::Node"))
        .set(Picture { handle: ScriptString::default() })
        .add(Clip::id())
        .set(Shape { radius: chat_attach_radius, n: 4.0, border: 0.0, feather: 0.0 });
    let attach_corner = chat_attach
        .child("corner")
        .is_a(w.lookup("ui::Row"))
        .set(Flex { axis: FlexAxis::Row, gap: 0.0, align: Align::Start, justify: Justify::End, wrap: false })
        .set(Size { w: Sizing::GROW, h: Sizing::GROW })
        .set(Padding { l: 0.0, r: chat_attach_inset, t: chat_attach_inset, b: 0.0 });
    let attach_remove = attach_corner
        .child("remove")
        .is_a(w.lookup("ui::IconButton"))
        .set(HoverShow { row: 0, keep: false, away: false })
        .set(tone_raised)
        .set(Shape { radius: chat_attach_remove / 2.0, n: 2.0, border: 0.0, feather: 0.0 })
        .set(Size { w: Sizing::fixed(chat_attach_remove), h: Sizing::fixed(chat_attach_remove) })
        .set(Tooltip { text: ScriptString::from("Remove picture") });
    attach_remove
        .child("icon")
        .is_a(w.lookup("ui::Symbol"))
        .set(HoverShow { row: 0, keep: false, away: false })
        .set(Size { w: Sizing::fixed(chat_attach_icon), h: Sizing::fixed(chat_attach_icon) });

    let sent_pics = w
        .prefab("hn::ChatSentPictures")
        .is_a(w.lookup("ui::Row"))
        .set(Flex { axis: FlexAxis::Row, gap: chat_attach_gap, align: Align::Start, justify: Justify::End, wrap: true })
        .set(Size { w: Sizing::GROW, h: Sizing::FIT })
        .set(Padding { l: chat_bubble_lead, r: 0.0, t: chat_gap_turn - chat_block_half, b: chat_attach_gap });

    w.prefab("hn::ChatSentPicturesLast")
        .is_a(sent_pics)
        .set(Padding { l: chat_bubble_lead, r: 0.0, t: chat_gap_turn - chat_block_half, b: chat_gap_reply - chat_block_half });

    w.prefab("hn::ChatSentPicture")
        .is_a(w.lookup("ui::Node"))
        .set(Picture { handle: ScriptString::default() })
        .add(Clip::id())
        .set(Shape { radius: chat_attach_radius, n: 4.0, border: 0.0, feather: 0.0 });

    let ref_card = w
        .prefab("hn::ChatRefCard")
        .is_a(w.lookup("ui::Row"))
        .set(Flex { axis: FlexAxis::Row, gap: 0.0, align: Align::Start, justify: Justify::Start, wrap: false })
        .set(Size { w: Sizing::GROW, h: Sizing::FIT })
        .set(Padding { l: 0.0, r: 0.0, t: chat_block_half, b: chat_block_half });
    ref_card
        .child("card")
        .is_a(w.lookup("ui::Column"))
        .set(tone_card)
        .set(edge_of(tone_line))
        .set(Shape { radius: inline_peek_radius, n: 4.0, border: 1.0, feather: 0.0 })
        .set(Flex { axis: FlexAxis::Column, gap: inline_peek_gap, align: Align::Stretch, justify: Justify::Start, wrap: false })
        .set(Size {
            w: Sizing { kind: SizeKind::Grow, value: 1.0, min: 0.0, max: chat_ref_w },
            h: Sizing::FIT,
        })
        .set(Padding { l: inline_peek_pad, r: inline_peek_pad, t: inline_peek_pad, b: inline_peek_pad });

    let activity_item = w
        .prefab("hn::ChatActivityItem")
        .is_a(w.lookup("ui::Row"))
        .add(Hoverable::id())
        .add(Pressable::id())
        .set(Cursor { shape: Pointer::Arrow })
        .set(tone_clear)
        .set(hover_of(tone_hover, 0.0, -1.0))
        .set(Shape { radius: chat_activity_radius, n: 4.0, border: 0.0, feather: 0.0 })
        .set(Flex { axis: FlexAxis::Row, gap: chat_activity_icon_gap, align: Align::Center, justify: Justify::Start, wrap: false })
        .set(Size {
            w: Sizing { kind: SizeKind::Fit, value: 0.0, min: 0.0, max: chat_activity_max_w },
            h: Sizing::fixed(chat_activity_h),
        })
        .set(Padding { l: chat_activity_pad, r: chat_activity_pad, t: 0.0, b: 0.0 });
    activity_item
        .child("icon")
        .is_a(w.lookup("ui::Symbol"))
        .set(tone_ink_muted)
        .set(Size { w: Sizing::fixed(chat_activity_icon), h: Sizing::fixed(chat_activity_icon) });
    activity_item
        .child("words")
        .is_a(w.lookup("ui::Lead"))
        .set(tone_ink_muted)
        .set(TextStyle { size: size_chrome, line: line_chrome, role: 0, bold: 0, ..TextStyle::default() });
    activity_item
        .child("took")
        .is_a(w.lookup("ui::Line"))
        .set(tone_ink_faint)
        .set(FixedSize { h: true, v: false })
        .set(TextStyle { size: size_chrome, line: line_chrome, role: 0, bold: 0, ..TextStyle::default() });

    w.prefab("hn::ChatActivityPop")
        .is_a(w.lookup("ui::Menu"))
        .set(Side { edge: Opens::Top, dx: 0.0, dy: menu_gap, align: Align::Start })
        .set(Flex { axis: FlexAxis::Column, gap: chat_activity_pop_gap, align: Align::Stretch, justify: Justify::Start, wrap: false })
        .set(Size { w: Sizing::fixed(chat_activity_pop_w), h: Sizing::FIT })
        .set(Padding { l: chat_activity_pop_pad, r: chat_activity_pop_pad, t: chat_activity_pop_pad, b: chat_activity_pop_pad });

    let pop_item = w
        .prefab("hn::ChatActivityPopItem")
        .is_a(w.lookup("ui::Row"))
        .set(Flex { axis: FlexAxis::Row, gap: 0.0, align: Align::Center, justify: Justify::Start, wrap: false })
        .set(Size { w: Sizing::GROW, h: Sizing::FIT })
        .set(Padding { l: 0.0, r: 0.0, t: 0.0, b: 4.0 });
    pop_item
        .child("block")
        .is_a(w.lookup("ui::Block"))
        .set(Size { w: Sizing::fixed(chat_activity_pop_item), h: Sizing::fixed(chat_activity_pop_item) });

    w.prefab("hn::ChatActivityPopHead")
        .is_a(w.lookup("ui::Lead"))
        .is_a(w.lookup("Strong"))
        .set(TextStyle { size: size_peek_body, line: line_peek_title, role: 0, bold: 1, ..TextStyle::default() });

    w.prefab("hn::ChatActivityPopMeta")
        .is_a(w.lookup("ui::Words"))
        .is_a(w.lookup("Muted"))
        .set(Size { w: Sizing::GROW, h: Sizing::FIT })
        .set(TextStyle { size: size_peek_meta, line: line_peek_meta, role: 0, bold: 0, ..TextStyle::default() });

    w.prefab("hn::ChatActivityPopText")
        .is_a(w.lookup("ui::Words"))
        .is_a(w.lookup("Ink"))
        .set(Size { w: Sizing::GROW, h: Sizing::FIT })
        .set(TextStyle { size: size_peek_body, line: line_peek_meta, role: 0, bold: 0, ..TextStyle::default() });

    w.prefab("hn::ChatActivityPopSaid")
        .is_a(w.lookup("ui::Words"))
        .is_a(w.lookup("Ink"))
        .set(Size { w: Sizing::GROW, h: Sizing::FIT })
        .set(md_full)
        .set(TextStyle { size: size_peek_body, line: line_peek_meta, role: 0, bold: 0, ..TextStyle::default() });

    let pop_step = w
        .prefab("hn::ChatActivityPopStep")
        .is_a(w.lookup("ui::Row"))
        .set(Flex { axis: FlexAxis::Row, gap: chat_activity_icon_gap, align: Align::Center, justify: Justify::Start, wrap: false })
        .set(Size { w: Sizing::GROW, h: Sizing::FIT });
    pop_step
        .child("icon")
        .is_a(w.lookup("ui::Symbol"))
        .set(tone_ink_muted)
        .set(Size { w: Sizing::fixed(chat_activity_icon), h: Sizing::fixed(chat_activity_icon) });
    pop_step
        .child("words")
        .is_a(w.lookup("ui::Line"))
        .is_a(w.lookup("Ink"))
        .set(LayoutPriority { value: 1.0 })
        .set(TextStyle { size: size_peek_body, line: line_peek_meta, role: 0, bold: 0, ..TextStyle::default() });
    pop_step
        .child("what")
        .is_a(w.lookup("ui::Lead"))
        .is_a(w.lookup("Muted"))
        .set(TextStyle { size: size_code, line: line_peek_meta, role: 9, bold: 0, ..TextStyle::default() });

    let queued = w
        .prefab("hn::ChatQueued")
        .is_a(w.lookup("ui::Row"))
        .set(Flex { axis: FlexAxis::Row, gap: chat_activity_icon_gap, align: Align::Center, justify: Justify::End, wrap: false })
        .set(Size { w: Sizing::GROW, h: Sizing::FIT })
        .set(Padding { l: chat_bubble_lead, r: 0.0, t: 0.0, b: 0.0 })
        .set(Cursor { shape: Pointer::Arrow })
        .set(Tooltip { text: ScriptString::from("Queued: the agent takes it at its next step") });
    queued
        .child("icon")
        .is_a(w.lookup("ui::Symbol"))
        .set(Icon { glyph: ScriptString::from("\u{EA82}") })
        .set(tone_ink_faint)
        .set(Size { w: Sizing::fixed(chat_activity_icon), h: Sizing::fixed(chat_activity_icon) });
    queued
        .child("label")
        .is_a(w.lookup("ui::Line"))
        .set(Text { s: ScriptString::from("Queued") })
        .set(tone_ink_faint)
        .set(FixedSize { h: true, v: false })
        .set(TextStyle { size: size_chrome, line: line_chrome, role: 0, bold: 0, ..TextStyle::default() });
    let q_bubble = queued
        .child("bubble")
        .is_a(w.lookup("ui::Bubble"))
        .set(tone_raised)
        .set(Pose { dx: 0.0, dy: 0.0, shrink: 0.0, fade: chat_queued_fade, cut: 0.0 })
        .set(Padding { l: chat_bubble_pad_x, r: chat_bubble_pad_x, t: chat_bubble_pad_y, b: chat_bubble_pad_y })
        .set(Shape { radius: chat_bubble_radius, n: 4.0, border: 0.0, feather: 0.0 })
        .set(Size {
            w: Sizing { kind: SizeKind::Fit, value: 0.0, min: 0.0, max: chat_bubble_max_w },
            h: Sizing::FIT,
        });
    q_bubble
        .child("text")
        .is_a(w.lookup("ui::Words"))
        .set(tone_ink)
        .set(TextStyle { size: size_chat, line: line_chat_bubble, role: 0, bold: 0, ..TextStyle::default() });

    let turn_steps = w
        .prefab("hn::ChatTurnSteps")
        .is_a(w.lookup("ui::IconButton"))
        .set(HoverShow { row: 0, keep: false, away: false })
        .set(AlignSelf { align: Align::Center })
        .set(Size { w: Sizing::fixed(chat_turn_steps), h: Sizing::fixed(chat_turn_steps) })
        .set(Padding { l: 0.0, r: 0.0, t: 0.0, b: 0.0 });
    turn_steps
        .child("icon")
        .is_a(w.lookup("ui::Symbol"))
        .set(HoverShow { row: 0, keep: false, away: false })
        .set(Icon { glyph: ScriptString::from("\u{EB17}") })
        .set(Size { w: Sizing::fixed(chat_turn_steps_icon), h: Sizing::fixed(chat_turn_steps_icon) });

    let prose = w
        .prefab("hn::ChatProse")
        .is_a(w.lookup("ui::Column"))
        .set(Flex { axis: FlexAxis::Column, gap: 0.0, align: Align::Stretch, justify: Justify::Start, wrap: false })
        .set(Size { w: Sizing::GROW, h: Sizing::FIT })
        .set(Padding { l: 0.0, r: 0.0, t: chat_block_half, b: chat_block_half });
    prose
        .child("text")
        .is_a(w.lookup("ui::Words"))
        .set(tone_ink)
        .set(md_full)
        .set(TextStyle { size: size_chat, line: line_chat, role: 0, bold: 0, ..TextStyle::default() });

    let h1 = w
        .prefab("hn::ChatH1")
        .is_a(prose)
        .set(Padding { l: 0.0, r: 0.0, t: chat_h1_above, b: chat_h1_below });
    h1.child("text")
        .is_a(w.lookup("ui::Words"))
        .set(tone_ink_strong)
        .set(TextStyle { size: size_chat_h1, line: line_chat_h1, role: 0, bold: 1, ..TextStyle::default() });

    let h2 = w
        .prefab("hn::ChatH2")
        .is_a(prose)
        .set(Padding { l: 0.0, r: 0.0, t: chat_h2_above, b: chat_h2_below });
    h2.child("text")
        .is_a(w.lookup("ui::Words"))
        .set(tone_ink_strong)
        .set(TextStyle { size: size_chat_h2, line: line_chat_h2, role: 0, bold: 1, ..TextStyle::default() });

    let h3 = w
        .prefab("hn::ChatH3")
        .is_a(prose)
        .set(Padding { l: 0.0, r: 0.0, t: chat_h3_above, b: chat_h3_below });
    h3.child("text")
        .is_a(w.lookup("ui::Words"))
        .set(tone_ink_strong)
        .set(TextStyle { size: size_chat_h3, line: line_chat_h3, role: 0, bold: 1, ..TextStyle::default() });

    let item = w
        .prefab("hn::ChatItem")
        .is_a(w.lookup("ui::Row"))
        .set(Flex { axis: FlexAxis::Row, gap: 0.0, align: Align::FirstBaseline, justify: Justify::Start, wrap: false })
        .set(Size { w: Sizing::GROW, h: Sizing::FIT })
        .set(Padding { l: chat_list_inset, r: 0.0, t: chat_item_half, b: chat_item_half });
    item.child("indent")
        .is_a(w.lookup("ui::Node"))
        .set(AlignSelf { align: Align::Start })
        .set(Size { w: Sizing::fixed(0.0), h: Sizing::fixed(1.0) });
    item.child("mark")
        .is_a(w.lookup("ui::Words"))
        .set(tone_ink_faint)
        .set(Size { w: Sizing::fixed(chat_list_mark_w), h: Sizing::FIT })
        .set(TextStyle { size: size_chat_bullet, line: line_chat, role: 0, bold: 0, ..TextStyle::default() });
    item.child("text")
        .is_a(w.lookup("ui::Words"))
        .set(tone_ink)
        .set(Size { w: Sizing::GROW, h: Sizing::FIT })
        .set(md_full)
        .set(TextStyle { size: size_chat, line: line_chat, role: 0, bold: 0, ..TextStyle::default() });

    let item_number = w.prefab("hn::ChatItemNumber").is_a(item);
    item_number
        .child("mark")
        .is_a(w.lookup("ui::Words"))
        .set(tone_ink_muted)
        .set(TextStyle { size: size_chat, line: line_chat, role: 10, bold: 0, ..TextStyle::default() });

    let item_task = w.prefab("hn::ChatItemTask").is_a(item);
    item_task
        .child("mark")
        .is_a(w.lookup("ui::Words"))
        .set(tone_ink_muted)
        .set(TextStyle { size: size_chat, line: line_chat, role: 0, bold: 0, ..TextStyle::default() });

    let quote = w
        .prefab("hn::ChatQuote")
        .is_a(w.lookup("ui::Row"))
        .set(Flex { axis: FlexAxis::Row, gap: 12.0, align: Align::Stretch, justify: Justify::Start, wrap: false })
        .set(Size { w: Sizing::GROW, h: Sizing::FIT })
        .set(Padding { l: 2.0, r: 0.0, t: chat_block_half, b: chat_block_half });
    quote.child("bar").is_a(w.lookup("hn::Seam"));
    quote
        .child("text")
        .is_a(w.lookup("ui::Words"))
        .set(tone_ink_muted)
        .set(Size { w: Sizing::GROW, h: Sizing::FIT })
        .set(MarkdownText {
            chip_dark: tone_wash.dark,
            chip_light: tone_wash.light,
            link_dark: tone_link.dark,
            link_light: tone_link.light,
            code_dark: tone_code_ink.dark,
            code_light: tone_code_ink.light,
            chip_radius: chat_code_radius,
            ..MarkdownText::default()
        })
        .set(TextStyle { size: size_chat, line: line_chat, role: 0, bold: 0, ..TextStyle::default() });

    let math = w
        .prefab("hn::ChatMath")
        .is_a(w.lookup("ui::Row"))
        .set(Flex { axis: FlexAxis::Row, gap: 0.0, align: Align::Center, justify: Justify::Center, wrap: false })
        .set(Size { w: Sizing::GROW, h: Sizing::FIT })
        .set(Padding { l: 0.0, r: 0.0, t: chat_block_half, b: chat_block_half });
    math.child("text")
        .is_a(w.lookup("ui::Words"))
        .set(tone_ink)
        .set(Size { w: Sizing::FIT, h: Sizing::FIT })
        .set(md_full)
        .set(TextStyle { size: size_chat, line: line_chat, role: 0, bold: 0, ..TextStyle::default() });

    let code = w
        .prefab("hn::ChatCode")
        .is_a(w.lookup("ui::Column"))
        .set(Flex { axis: FlexAxis::Column, gap: 0.0, align: Align::Stretch, justify: Justify::Start, wrap: false })
        .set(Size { w: Sizing::GROW, h: Sizing::FIT })
        .set(Padding { l: 0.0, r: 0.0, t: 4.0, b: 8.0 });
    let code_card = code
        .child("card")
        .is_a(w.lookup("ui::Column"))
        .set(tone_well)
        .set(edge_of(tone_line))
        .set(Shape { radius: radius_control, n: 4.0, border: 1.0, feather: 0.0 })
        .set(Flex { axis: FlexAxis::Column, gap: 4.0, align: Align::Stretch, justify: Justify::Start, wrap: false })
        .set(Size { w: Sizing::GROW, h: Sizing::FIT })
        .set(Padding { l: 12.0, r: 12.0, t: 9.0, b: 10.0 });
    code_card
        .child("text")
        .is_a(w.lookup("ui::Words"))
        .set(tone_ink)
        .set(TextStyle { size: size_code, line: line_chat_code, role: 9, bold: 0, ..TextStyle::default() });

    let line_look = w
        .prefab("hn::ChatLineLook")
        .is_a(w.lookup("ui::Row"))
        .set(Flex { axis: FlexAxis::Row, gap: 0.0, align: Align::Center, justify: Justify::Start, wrap: false })
        .set(Size { w: Sizing::GROW, h: Sizing::fixed(chat_tool_h) })
        .set(Padding { l: chat_line_pad, r: 8.0, t: 0.0, b: 0.0 });
    line_look
        .child("glyph")
        .is_a(w.lookup("ui::Symbol"))
        .set(Icon { glyph: ScriptString::default() })
        .set(tone_ink_muted)
        .set(Size { w: Sizing::fixed(chat_line_status), h: Sizing::fixed(chat_line_status) });
    line_look
        .child("words")
        .is_a(w.lookup("ui::Line"))
        .set(tone_ink_muted)
        .set(LayoutPriority { value: 1.0 })
        .set(Padding { l: 0.0, r: chat_line_word_gap, t: 0.0, b: 0.0 })
        .set(TextStyle { size: size_body, line: 16.0, role: 0, bold: 0, ..TextStyle::default() });
    line_look
        .child("arg")
        .is_a(w.lookup("ui::Lead"))
        .set(tone_ink_muted)
        .set(Padding { l: 0.0, r: chat_line_word_gap, t: 0.0, b: 0.0 })
        .set(TextStyle { size: size_code, line: 16.0, role: 9, bold: 0, ..TextStyle::default() });
    line_look
        .child("detail")
        .is_a(w.lookup("ui::Line"))
        .set(tone_ink_muted)
        .set(LayoutPriority { value: 2.0 })
        .set(Padding { l: 0.0, r: chat_line_word_gap, t: 0.0, b: 0.0 })
        .set(TextStyle { size: size_body, line: 16.0, role: 0, bold: 0, ..TextStyle::default() });
    line_look
        .child("state")
        .is_a(w.lookup("ui::Symbol"))
        .set(Icon { glyph: ScriptString::default() })
        .set(tone_ink_muted)
        .set(Size { w: Sizing::fixed(chat_line_status), h: Sizing::fixed(chat_line_status) });
    line_look
        .child("chevron")
        .is_a(w.lookup("ui::Symbol"))
        .set(tone_ink_muted)
        .set(HoverShow { row: 0, keep: false, away: false })
        .set(Size { w: Sizing::fixed(chat_line_chevron), h: Sizing::fixed(chat_line_chevron) });
    line_look.child("spacer").is_a(w.lookup("ui::Spacer"));

    let guide = w
        .prefab("hn::ChatGuide")
        .is_a(w.lookup("ui::Row"))
        .add(Background::id())
        .set(Flex { axis: FlexAxis::Row, gap: 0.0, align: Align::Stretch, justify: Justify::Start, wrap: false })
        .set(Padding { l: chat_guide_x, r: 0.0, t: 0.0, b: 0.0 });
    guide
        .child("line")
        .is_a(w.lookup("ui::Node"))
        .set(tone_clear)
        .set(Size { w: Sizing::fixed(chat_guide_w), h: Sizing::GROW });

    let guide_off = w.prefab("hn::ChatGuideOff").is_a(guide);
    guide_off.child("line").is_a(w.lookup("ui::Node")).set(tone_clear);

    let chat_line = w
        .prefab("hn::ChatLine")
        .is_a(line_look)
        .set(Size { w: Sizing::FIT, h: Sizing::fixed(chat_tool_h) })
        .set(AlignSelf { align: Align::Start })
        .set(Padding { l: chat_line_pad, r: chat_line_pad, t: 0.0, b: 0.0 })
        .add(Pressable::id())
        .set(Action { name: ScriptString::default() })
        .set(Cursor { shape: Pointer::Arrow })
        .set(tone_clear)
        .set(Shape { radius: radius_control, n: 4.0, border: 0.0, feather: 0.0 })
        .set(hover_of(tone_hover, 0.0, -1.0))
        .set(press_of(tone_press));

    let chat_tool = w
        .prefab("hn::ChatTool")
        .is_a(w.lookup("ui::Column"))
        .set(Flex { axis: FlexAxis::Column, gap: 0.0, align: Align::Stretch, justify: Justify::Start, wrap: false })
        .set(Size { w: Sizing::GROW, h: Sizing::FIT })
        .set(Padding { l: 0.0, r: 0.0, t: 1.0, b: 1.0 });
    chat_tool.child("guide").is_a(guide_off);
    chat_tool.child("head").is_a(chat_line);

    let chat_tool_failed = w.prefab("hn::ChatToolFailed").is_a(chat_tool);
    chat_tool_failed
        .child("head")
        .is_a(chat_line)
        .child("detail")
        .is_a(w.lookup("ui::Line"))
        .set(tone_error);

    let chat_tool_open = w
        .prefab("hn::ChatToolOpen")
        .is_a(chat_tool)
        .set(Padding { l: 0.0, r: 0.0, t: 1.0, b: 8.0 });
    let cto_body = chat_tool_open
        .child("body")
        .is_a(w.lookup("ui::Column"))
        .set(Flex { axis: FlexAxis::Column, gap: 0.0, align: Align::Stretch, justify: Justify::Start, wrap: false })
        .set(Size { w: Sizing::GROW, h: Sizing::FIT })
        .set(Padding { l: chat_line_inset, r: 0.0, t: 2.0, b: 0.0 });
    cto_body.child("guide").is_a(guide);
    let cto_card = cto_body
        .child("card")
        .is_a(w.lookup("ui::Column"))
        .set(tone_well)
        .set(edge_of(tone_line))
        .set(Shape { radius: radius_control, n: 4.0, border: 1.0, feather: 0.0 })
        .set(Flex { axis: FlexAxis::Column, gap: 8.0, align: Align::Stretch, justify: Justify::Start, wrap: false })
        .set(Size { w: Sizing::GROW, h: Sizing::FIT })
        .set(Padding { l: 12.0, r: 12.0, t: 9.0, b: 10.0 });
    cto_card
        .child("input")
        .is_a(w.lookup("ui::Words"))
        .set(tone_ink_muted)
        .set(TextStyle { size: size_code, line: line_chat_code, role: 9, bold: 0, ..TextStyle::default() });
    cto_card
        .child("result")
        .is_a(w.lookup("ui::Words"))
        .set(tone_ink)
        .set(TextStyle { size: size_code, line: line_chat_code, role: 9, bold: 0, ..TextStyle::default() });

    let chat_tool_open_failed = w.prefab("hn::ChatToolOpenFailed").is_a(chat_tool_open);
    chat_tool_open_failed
        .child("head")
        .is_a(chat_line)
        .child("detail")
        .is_a(w.lookup("ui::Line"))
        .set(tone_error);

    w.prefab("hn::ChatNest")
        .is_a(w.lookup("ui::Node"))
        .set(Padding { l: chat_nest, r: 0.0, t: 0.0, b: 0.0 });

    for (name, base, fill) in [
        ("hn::ChatTableCell", "ui::TableCell", tone_ink),
        ("hn::ChatTableCellMd", "ui::TableCellMd", tone_ink),
        ("hn::ChatTableCellCode", "ui::TableCellCode", tone_ink),
        ("hn::ChatTableCellNum", "ui::TableCellNum", tone_ink),
        ("hn::ChatTableCellDim", "ui::TableCellDim", tone_ink_muted),
        ("hn::ChatTableCellMark", "ui::TableCellMark", tone_ink_muted),
        ("hn::ChatTableHead", "ui::TableHead", tone_ink_muted),
    ] {
        let p = w.prefab(name).is_a(w.lookup(base));
        p.child("text").is_a(w.lookup("ui::Line")).set(fill);
    }

    w.prefab("hn::ChatTableCellLink").is_a(w.lookup("ui::TableCellLink"));

    for (name, base) in [
        ("hn::ChatTableField", "ui::TableField"),
        ("hn::ChatTableFieldMd", "ui::TableFieldMd"),
    ] {
        let p = w.prefab(name).is_a(w.lookup(base));
        p.child("key").is_a(w.lookup("ui::Line")).set(tone_ink_muted);
        p.child("value").is_a(w.lookup("ui::Words")).set(tone_ink);
    }

    let chat_table = w
        .prefab("hn::ChatTable")
        .is_a(w.lookup("ui::Column"))
        .set(Flex { axis: FlexAxis::Column, gap: 0.0, align: Align::Stretch, justify: Justify::Start, wrap: false })
        .set(Size { w: Sizing::GROW, h: Sizing::FIT })
        .set(Padding { l: 0.0, r: 0.0, t: 4.0, b: 8.0 });
    let ct_card = chat_table
        .child("card")
        .is_a(w.lookup("ui::Column"))
        .add(Clip::id())
        .set(tone_well)
        .set(edge_of(tone_line))
        .set(Shape { radius: radius_control, n: 4.0, border: 1.0, feather: 0.0 })
        .set(Flex { axis: FlexAxis::Column, gap: 0.0, align: Align::Stretch, justify: Justify::Start, wrap: false })
        .set(Size { w: Sizing::GROW, h: Sizing::FIT })
        .set(Padding { l: 4.0, r: 4.0, t: 2.0, b: 4.0 });
    ct_card.child("grid").is_a(w.lookup("ui::Table"));

    let chat_grid = w
        .prefab("hn::ChatGrid")
        .is_a(w.lookup("ui::Column"))
        .set(Flex { axis: FlexAxis::Column, gap: 3.0, align: Align::Stretch, justify: Justify::Start, wrap: false })
        .set(Size { w: Sizing::GROW, h: Sizing::FIT })
        .set(Padding { l: chat_line_inset, r: 0.0, t: 2.0, b: 6.0 });
    chat_grid.child("guide").is_a(guide);
    let cg_card = chat_grid
        .child("card")
        .is_a(w.lookup("ui::Column"))
        .add(Clip::id())
        .set(tone_well)
        .set(edge_of(tone_line))
        .set(Shape { radius: radius_control, n: 4.0, border: 1.0, feather: 0.0 })
        .set(Flex { axis: FlexAxis::Column, gap: 0.0, align: Align::Stretch, justify: Justify::Start, wrap: false })
        .set(Size { w: Sizing::GROW, h: Sizing::FIT })
        .set(Padding { l: 4.0, r: 4.0, t: 2.0, b: 4.0 });
    cg_card.child("grid").is_a(w.lookup("ui::Table"));
    chat_grid
        .child("foot")
        .is_a(w.lookup("ui::Line"))
        .is_a(w.lookup("Faint"))
        .set(Padding { l: 4.0, r: 0.0, t: 0.0, b: 0.0 })
        .set(TextStyle { size: size_caption, line: 14.0, role: 0, bold: 0, ..TextStyle::default() });

    let chat_output = w
        .prefab("hn::ChatOutput")
        .is_a(w.lookup("ui::Column"))
        .set(Flex { axis: FlexAxis::Column, gap: 0.0, align: Align::Stretch, justify: Justify::Start, wrap: false })
        .set(Size { w: Sizing::GROW, h: Sizing::FIT })
        .set(Padding { l: chat_line_inset, r: 0.0, t: 2.0, b: 6.0 });
    chat_output.child("guide").is_a(guide);
    let co_card = chat_output
        .child("card")
        .is_a(w.lookup("ui::Column"))
        .set(tone_well)
        .set(edge_of(tone_line))
        .set(Shape { radius: radius_control, n: 4.0, border: 1.0, feather: 0.0 })
        .set(Flex { axis: FlexAxis::Column, gap: 0.0, align: Align::Stretch, justify: Justify::Start, wrap: false })
        .set(Size { w: Sizing::GROW, h: Sizing::FIT })
        .set(Padding { l: 10.0, r: 10.0, t: 7.0, b: 8.0 });
    co_card
        .child("text")
        .is_a(w.lookup("ui::Words"))
        .set(tone_ink)
        .set(TextStyle { size: size_code, line: line_chat_code, role: 9, bold: 0, ..TextStyle::default() });

    let chat_thinking = w
        .prefab("hn::ChatThinking")
        .is_a(w.lookup("ui::Column"))
        .set(Flex { axis: FlexAxis::Column, gap: 2.0, align: Align::Stretch, justify: Justify::Start, wrap: false })
        .set(Size { w: Sizing::GROW, h: Sizing::FIT })
        .set(Padding { l: 0.0, r: 0.0, t: 1.0, b: 1.0 });
    chat_thinking.child("guide").is_a(guide_off);
    chat_thinking.child("head").is_a(chat_line);

    let chat_thinking_open = w
        .prefab("hn::ChatThinkingOpen")
        .is_a(chat_thinking)
        .set(Padding { l: 0.0, r: 0.0, t: 1.0, b: 8.0 });
    let ctho_body = chat_thinking_open
        .child("body")
        .is_a(w.lookup("ui::Column"))
        .set(Flex { axis: FlexAxis::Column, gap: 0.0, align: Align::Stretch, justify: Justify::Start, wrap: false })
        .set(Size { w: Sizing::GROW, h: Sizing::FIT })
        .set(Padding { l: chat_line_inset, r: 0.0, t: 0.0, b: 0.0 });
    ctho_body.child("guide").is_a(guide);
    ctho_body
        .child("text")
        .is_a(w.lookup("ui::Words"))
        .set(tone_ink_muted)
        .set(TextStyle { size: size_body, line: 19.0, role: 0, bold: 0, ..TextStyle::default() });

    let chat_note = w
        .prefab("hn::ChatNote")
        .is_a(w.lookup("ui::Row"))
        .set(Flex { axis: FlexAxis::Row, gap: 0.0, align: Align::Center, justify: Justify::Center, wrap: false })
        .set(Size { w: Sizing::GROW, h: Sizing::FIT })
        .set(Padding { l: 0.0, r: 0.0, t: 6.0, b: 6.0 });
    chat_note
        .child("text")
        .is_a(w.lookup("ui::Words"))
        .is_a(w.lookup("Faint"))
        .set(TextStyle { size: size_caption, line: 15.0, role: 0, bold: 0, ..TextStyle::default() });

    let chat_error = w
        .prefab("hn::ChatError")
        .is_a(w.lookup("ui::Row"))
        .set(Flex { axis: FlexAxis::Row, gap: 0.0, align: Align::Start, justify: Justify::Start, wrap: false })
        .set(Size { w: Sizing::GROW, h: Sizing::FIT })
        .set(Padding { l: 0.0, r: 0.0, t: chat_block_half, b: chat_block_half });
    chat_error
        .child("text")
        .is_a(w.lookup("ui::Words"))
        .set(tone_error)
        .set(TextStyle { size: size_body, line: 19.0, role: 0, bold: 0, ..TextStyle::default() });
}

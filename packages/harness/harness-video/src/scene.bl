//! Native Blaze ECS video scenes (replaces `scene/tokens.flecs` and `scene/launch.flecs`).
use harness_native_flecs::prelude::*;
use harness_native_ui_layout_api::{Align, Flex, FlexAxis, Justify, Size, SizeKind, Sizing};
use harness_native_ui_look_api::{Fill, Rgba, TextStyle};
use harness_native_ui_text_api::{BlazeMark, Text};
use harness_native_ui_timeline_api::{Ease, GlyphsIn};

use crate::Video;

/// Build a named built-in video scene into `world`.
///
/// Accepts `"launch"` (or legacy path ending with `"launch.flecs"` / `"launch"`).
pub fn build(world: &World, scene: &str) -> Result<(), std::string::String> {
    let key = scene
        .rsplit('/')
        .next()
        .unwrap_or(scene)
        .strip_suffix(".flecs")
        .unwrap_or_else(|| scene.rsplit('/').next().unwrap_or(scene));
    match key {
        "launch" => {
            build_launch(world.world_ref());
            Ok(())
        }
        other => Err(format!(
            "unknown video scene `{other}` (available native blaze-ecs video scenes: launch)"
        )),
    }
}

/// Register the launch video's own tokens (formerly `scene/tokens.flecs`).
pub fn build_tokens(w: WorldRef<'_>) {
    let ground = Rgba { r: 0.051, g: 0.067, b: 0.09, a: 1.0 };
    let ink = Rgba { r: 0.941, g: 0.965, b: 0.988, a: 0.86 };
    let ink_muted = Rgba { r: 0.941, g: 0.965, b: 0.988, a: 0.52 };
    w.define_const("tone_launch_ground", Fill { dark: ground, light: ground });
    w.define_const("tone_launch_ink", Fill { dark: ink, light: ink });
    w.define_const("tone_launch_ink_muted", Fill { dark: ink_muted, light: ink_muted });
    w.define_const("size_lead", 22.0f32);
    w.define_const("line_lead", 30.0f32);
    w.define_const("mark_cell", 12.0f32);
    w.define_const("fire_3", Rgba { r: 1.0, g: 0.831, b: 0.231, a: 1.0 });
}

/// Build Blaze's 10-second 1920x1080@60 HDR10 launch video scene (formerly `scene/launch.flecs`).
pub fn build_launch(w: WorldRef<'_>) {
    build_tokens(w);

    let tone_ground: Fill = w.var("tone_launch_ground");
    let tone_ink: Fill = w.var("tone_launch_ink");
    let tone_ink_muted: Fill = w.var("tone_launch_ink_muted");
    let size_lead: f32 = w.var("size_lead");
    let line_lead: f32 = w.var("line_lead");
    let mark_cell: f32 = w.var("mark_cell");
    let fire_3: Rgba = w.var("fire_3");

    let ui_col = w.lookup("ui::Column");
    let ui_words = w.lookup("ui::Words");
    let ui_zstack = w.lookup("ui::ZStack");
    let ui_node = w.lookup("ui::Node");
    let ui_row = w.lookup("ui::Row");

    let layer_pf = w
        .prefab("launch_part::Layer")
        .is_a(ui_col)
        .set(Flex {
            axis: FlexAxis::Column,
            gap: 0.0,
            align: Align::Center,
            justify: Justify::Center,
            wrap: false,
        })
        .set(Size {
            w: Sizing { kind: SizeKind::Percent, value: 1.0, min: 0.0, max: 0.0 },
            h: Sizing { kind: SizeKind::Percent, value: 1.0, min: 0.0, max: 0.0 },
        });

    let lead_pf = w
        .prefab("launch_part::Lead")
        .is_a(ui_words)
        .set(tone_ink)
        .set(TextStyle {
            size: size_lead,
            line: line_lead,
            code_line: 0.0,
            role: 9,
            bold: 0,
            weight: 0,
        });

    let drop_at: f32 = 0.35;
    let burn_at: f32 = 3.8;
    let glow = crate::hdr::HEADROOM;
    let home: f32 = burn_at + 1.8;

    let launch = w
        .entity_named("launch")
        .add(flecs::OrderedChildren::ID)
        .is_a(ui_zstack)
        .set(Video { width: 960.0, height: 540.0, fps: 60.0, seconds: 10.0, scale: 8.0 })
        .set(tone_ground)
        .set(Flex {
            axis: FlexAxis::Z,
            gap: 0.0,
            align: Align::Center,
            justify: Justify::Center,
            wrap: false,
        })
        .set(Size {
            w: Sizing { kind: SizeKind::Fixed, value: 960.0, min: 0.0, max: 0.0 },
            h: Sizing { kind: SizeKind::Fixed, value: 540.0, min: 0.0, max: 0.0 },
        });

    let stage = launch.child("stage").is_a(layer_pf);
    let mark = stage
        .child("mark")
        .is_a(ui_node)
        .set(BlazeMark { start: drop_at, exit: burn_at, glow })
        .set(Size {
            w: Sizing { kind: SizeKind::Fixed, value: 43.0 * mark_cell, min: 0.0, max: 0.0 },
            h: Sizing { kind: SizeKind::Fixed, value: 23.0 * mark_cell, min: 0.0, max: 0.0 },
        });
    harness_native_ui_prims::scene::cue::push_in(mark, "push", 1.6, 3.6, 0.05);

    let outro = launch.child("outro").is_a(layer_pf);
    let url = outro
        .child("url")
        .is_a(ui_row)
        .set(Flex {
            axis: FlexAxis::Row,
            gap: 0.0,
            align: Align::Center,
            justify: Justify::Center,
            wrap: false,
        });

    let scheme = url
        .child("scheme")
        .is_a(lead_pf)
        .set(Text { s: ScriptString::from("https://") })
        .set(tone_ink_muted);
    harness_native_ui_prims::scene::cue::fade_in(scheme, "arrive", home - 0.3, 0.6);

    let _name = url
        .child("name")
        .is_a(lead_pf)
        .set(Text { s: ScriptString::from("ix.dev/blaze") })
        .set(GlyphsIn {
            at: home,
            per: 0.045,
            dur: 0.5,
            by: 0.0,
            ease: Ease::Out,
            cool: 1.1,
            hot: fire_3,
        });

    harness_native_ui_prims::scene::cue::fade_out(url, "leave", 8.5, 1.4);
}

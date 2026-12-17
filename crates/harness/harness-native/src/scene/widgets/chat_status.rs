//! Chat status vocabulary (`hn::chat_status`, ported from `scene/widgets/chat_status.flecs`).

use crate::look::Breath;
use harness_native_flecs::prelude::*;
use harness_native_ui_input_api::Tooltip;
use harness_native_ui_look_api::{Fill, Stroke};
use harness_native_ui_spring_api::Spring;
use harness_native_ui_text_api::{Icon, Vector};

fn tok(w: WorldRef<'_>, name: &str) -> f32 {
    w.try_var::<f32>(name)
        .or_else(|| w.try_var::<f64>(name).map(|v| v as f32))
        .or_else(|| w.try_var::<i32>(name).map(|v| v as f32))
        .unwrap_or_else(|| panic!("missing numeric token {name}"))
}

fn stroke_of(f: Fill) -> Stroke {
    Stroke { dark: f.dark, light: f.light }
}

pub fn build(w: WorldRef<'_>) {
    let _ = w.module("hn::chat_status");

    let tone_clear = w.var::<Fill>("tone_clear");
    let tone_ink_muted = w.var::<Fill>("tone_ink_muted");
    let tone_ink_faint = w.var::<Fill>("tone_ink_faint");
    let tone_success = w.var::<Fill>("tone_success");
    let tone_error = w.var::<Fill>("tone_error");

    let chat_think_stroke = tok(w, "chat_think_stroke");
    let breath_floor = tok(w, "breath_floor");

    let ring_vec = || Vector {
        d: ScriptString::from("M6 2 A4 4 0 1 1 6 10 A4 4 0 1 1 6 2"),
        view_x: 0.0,
        view_y: 0.0,
        view_w: 12.0,
        view_h: 12.0,
        stroke_w: chat_think_stroke,
        ..Vector::default()
    };

    w.prefab("hn::chat_status::thinking")
        .set(tone_clear)
        .set(stroke_of(tone_ink_muted))
        .set(ring_vec())
        .set(Tooltip { text: ScriptString::from("Thinking\u{2026}") })
        .set(Breath { spring: Spring { x: 1.0, v: 0.0 }, up: false, low: breath_floor });

    w.prefab("hn::chat_status::thought")
        .set(tone_clear)
        .set(stroke_of(tone_ink_muted))
        .set(ring_vec())
        .set(Tooltip { text: ScriptString::from("Thought") });

    w.prefab("hn::chat_status::running")
        .set(Icon { glyph: ScriptString::from("\u{EB8A}") })
        .set(tone_ink_muted)
        .set(Tooltip { text: ScriptString::from("Running\u{2026}") })
        .set(Breath { spring: Spring { x: 1.0, v: 0.0 }, up: false, low: breath_floor });

    w.prefab("hn::chat_status::no_result")
        .set(Icon { glyph: ScriptString::from("\u{EABD}") })
        .set(tone_ink_faint)
        .set(Tooltip { text: ScriptString::from("No result") });

    w.prefab("hn::chat_status::waiting")
        .set(Icon { glyph: ScriptString::from("\u{EC07}") })
        .set(tone_ink_muted)
        .set(Tooltip { text: ScriptString::from("Waiting for input") });

    w.prefab("hn::chat_status::done")
        .set(Icon { glyph: ScriptString::from("\u{EAB2}") })
        .set(tone_success)
        .set(Tooltip { text: ScriptString::from("Done") });

    w.prefab("hn::chat_status::failed")
        .set(Icon { glyph: ScriptString::from("\u{EA76}") })
        .set(tone_error)
        .set(Tooltip { text: ScriptString::from("Failed") });
}

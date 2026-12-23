//! Timeline cue templates (`cue::FadeIn`, `cue::FadeOut`, `cue::PushIn`) and direct Rust helpers.

use harness_native_flecs::prelude::*;
use harness_native_ui_timeline_api::{Cue, Ease};

const FADE_IN_PROPS: [PropDef; 2] = [
    PropDef { name: "at", kind: PropKind::Float, default: Prop::Float(0.0) },
    PropDef { name: "dur", kind: PropKind::Float, default: Prop::Float(1.0) },
];

const FADE_OUT_PROPS: [PropDef; 2] = [
    PropDef { name: "at", kind: PropKind::Float, default: Prop::Float(0.0) },
    PropDef { name: "dur", kind: PropKind::Float, default: Prop::Float(1.0) },
];

const PUSH_IN_PROPS: [PropDef; 3] = [
    PropDef { name: "at", kind: PropKind::Float, default: Prop::Float(0.0) },
    PropDef { name: "dur", kind: PropKind::Float, default: Prop::Float(4.0) },
    PropDef { name: "by", kind: PropKind::Float, default: Prop::Float(0.05) },
];

fn apply_fade_in(e: EntityView<'_>, p: &PropValues) {
    e.set(Cue {
        member: ScriptString::from("Pose.fade"),
        from: 1.0,
        to: 0.0,
        at: p.f32("at"),
        dur: p.f32("dur"),
        ease: Ease::InOut,
    });
}

fn apply_fade_out(e: EntityView<'_>, p: &PropValues) {
    e.set(Cue {
        member: ScriptString::from("Pose.fade"),
        from: 0.0,
        to: 1.0,
        at: p.f32("at"),
        dur: p.f32("dur"),
        ease: Ease::InOut,
    });
}

fn apply_push_in(e: EntityView<'_>, p: &PropValues) {
    e.set(Cue {
        member: ScriptString::from("Pose.shrink"),
        from: 0.0,
        to: -p.f32("by"),
        at: p.f32("at"),
        dur: p.f32("dur"),
        ease: Ease::InOut,
    });
}

pub(crate) fn build(w: WorldRef<'_>) {
    w.define_template("cue::FadeIn", &FADE_IN_PROPS, apply_fade_in);
    w.define_template("cue::FadeOut", &FADE_OUT_PROPS, apply_fade_out);
    w.define_template("cue::PushIn", &PUSH_IN_PROPS, apply_push_in);
}

/// Fade in over `dur` seconds from `at`, slowly at both ends.
pub fn fade_in<'a>(parent: EntityView<'a>, name: &str, at: f32, dur: f32) -> EntityView<'a> {
    parent.child(name).set(Cue {
        member: ScriptString::from("Pose.fade"),
        from: 1.0,
        to: 0.0,
        at,
        dur,
        ease: Ease::InOut,
    })
}

/// Fade out over `dur` seconds from `at`, slowly at both ends.
pub fn fade_out<'a>(parent: EntityView<'a>, name: &str, at: f32, dur: f32) -> EntityView<'a> {
    parent.child(name).set(Cue {
        member: ScriptString::from("Pose.fade"),
        from: 0.0,
        to: 1.0,
        at,
        dur,
        ease: Ease::InOut,
    })
}

/// Grow by `by` of its size over `dur` seconds from `at`, slowly at both ends (a camera pushing in).
pub fn push_in<'a>(parent: EntityView<'a>, name: &str, at: f32, dur: f32, by: f32) -> EntityView<'a> {
    parent.child(name).set(Cue {
        member: ScriptString::from("Pose.shrink"),
        from: 0.0,
        to: -by,
        at,
        dur,
        ease: Ease::InOut,
    })
}

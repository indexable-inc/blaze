//! Kip, den's mascot (`ui::Mascot` and `ui::kip`, ported from `scene/kip.flecs`).
//!
//! Character artwork colours live here (the only file in `harness-native-ui-prims` with `Rgba` literals).

use harness_native_flecs::prelude::*;
use harness_native_ui_input_api::Hoverable;
use harness_native_ui_look_api::{Fill, MascotClip, MascotInk, MascotLook, MascotMotion, Rgba};
use harness_native_ui_text_api::Kip;

const fn rgba(r: f32, g: f32, b: f32, a: f32) -> Rgba {
    Rgba { r, g, b, a }
}

const fn dual(dark: Rgba, light: Rgba) -> Fill {
    Fill { dark, light }
}

pub(crate) fn build(w: WorldRef<'_>) {
    let kip_size: f32 = 64.0;
    let kip_ao: f32 = 0.45;
    let kip_seams: f32 = 0.1;
    let kip_fade: f32 = 0.35;
    let kip_breath_hz: f32 = 0.32;
    let kip_breath: f32 = 0.025;
    let kip_blink_min: f32 = 2.4;
    let kip_blink_max: f32 = 5.5;
    let kip_blink_len: f32 = 0.16;
    let kip_look_omega: f32 = 9.0;
    let kip_look_yaw: f32 = 32.0;
    let kip_look_pitch: f32 = 14.0;
    let kip_turn_omega: f32 = 10.0;
    let kip_antenna_hz: f32 = 3.2;
    let kip_antenna_damping: f32 = 0.18;
    let kip_antenna_gain: f32 = 0.5;
    let kip_arm_hz: f32 = 2.6;
    let kip_arm_damping: f32 = 0.3;
    let kip_arm_gain: f32 = 0.25;
    let kip_stride: f32 = 1.2;
    let kip_cadence: f32 = 1.8;
    let kip_accel: f32 = 30.0;
    let kip_hop_height: f32 = 0.45;
    let kip_hop_time: f32 = 0.42;
    let kip_anticipation: f32 = 0.12;
    let kip_sleep_after: f32 = 90.0;
    let kip_awake: f32 = 1.6;
    let kip_fidget_every: f32 = 6.0;
    let kip_idle_blend: f32 = 0.35;
    let kip_idle_len: f32 = 0.0;
    let kip_thinking_blend: f32 = 0.4;
    let kip_thinking_len: f32 = 0.0;
    let kip_working_blend: f32 = 0.3;
    let kip_working_len: f32 = 0.0;
    let kip_happy_blend: f32 = 0.15;
    let kip_happy_len: f32 = 1.1;
    let kip_confused_blend: f32 = 0.25;
    let kip_confused_len: f32 = 2.5;
    let kip_sleeping_blend: f32 = 1.2;
    let kip_sleeping_len: f32 = 0.0;
    let kip_wave_blend: f32 = 0.25;
    let kip_wave_len: f32 = 1.4;

    for (name, val) in [
        ("kip_size", kip_size),
        ("kip_ao", kip_ao),
        ("kip_seams", kip_seams),
        ("kip_fade", kip_fade),
        ("kip_breath_hz", kip_breath_hz),
        ("kip_breath", kip_breath),
        ("kip_blink_min", kip_blink_min),
        ("kip_blink_max", kip_blink_max),
        ("kip_blink_len", kip_blink_len),
        ("kip_look_omega", kip_look_omega),
        ("kip_look_yaw", kip_look_yaw),
        ("kip_look_pitch", kip_look_pitch),
        ("kip_turn_omega", kip_turn_omega),
        ("kip_antenna_hz", kip_antenna_hz),
        ("kip_antenna_damping", kip_antenna_damping),
        ("kip_antenna_gain", kip_antenna_gain),
        ("kip_arm_hz", kip_arm_hz),
        ("kip_arm_damping", kip_arm_damping),
        ("kip_arm_gain", kip_arm_gain),
        ("kip_stride", kip_stride),
        ("kip_cadence", kip_cadence),
        ("kip_accel", kip_accel),
        ("kip_hop_height", kip_hop_height),
        ("kip_hop_time", kip_hop_time),
        ("kip_anticipation", kip_anticipation),
        ("kip_sleep_after", kip_sleep_after),
        ("kip_awake", kip_awake),
        ("kip_fidget_every", kip_fidget_every),
        ("kip_idle_blend", kip_idle_blend),
        ("kip_idle_len", kip_idle_len),
        ("kip_thinking_blend", kip_thinking_blend),
        ("kip_thinking_len", kip_thinking_len),
        ("kip_working_blend", kip_working_blend),
        ("kip_working_len", kip_working_len),
        ("kip_happy_blend", kip_happy_blend),
        ("kip_happy_len", kip_happy_len),
        ("kip_confused_blend", kip_confused_blend),
        ("kip_confused_len", kip_confused_len),
        ("kip_sleeping_blend", kip_sleeping_blend),
        ("kip_sleeping_len", kip_sleeping_len),
        ("kip_wave_blend", kip_wave_blend),
        ("kip_wave_len", kip_wave_len),
    ] {
        w.define_const::<f32>(name, val);
    }

    let ui_node = w.lookup("ui::Node");
    w.prefab("ui::Mascot")
        .is_a(ui_node)
        .set(Kip {
            mood: ScriptString::from(""),
            size: kip_size,
            centre: false,
            settle: false,
        })
        .add(Hoverable::id());

    let kip = w
        .prefab("ui::kip")
        .set(MascotLook {
            pitch: 16.0,
            yaw: -22.0,
            key_x: -0.45,
            key_y: 0.8,
            key_z: 0.6,
            key: 0.95,
            fill: 0.7,
            rim_x: 0.75,
            rim_y: 0.35,
            rim_z: -0.5,
            rim: 0.55,
            rim_power: 2.0,
            ao: kip_ao,
            seams: kip_seams,
            fade: kip_fade,
        })
        .set(MascotMotion {
            breath_hz: kip_breath_hz,
            breath: kip_breath,
            blink_min: kip_blink_min,
            blink_max: kip_blink_max,
            blink_len: kip_blink_len,
            look_omega: kip_look_omega,
            look_yaw: kip_look_yaw,
            look_pitch: kip_look_pitch,
            turn_omega: kip_turn_omega,
            antenna_hz: kip_antenna_hz,
            antenna_damping: kip_antenna_damping,
            antenna_gain: kip_antenna_gain,
            arm_hz: kip_arm_hz,
            arm_damping: kip_arm_damping,
            arm_gain: kip_arm_gain,
            stride: kip_stride,
            cadence: kip_cadence,
            accel: kip_accel,
            hop_height: kip_hop_height,
            hop_time: kip_hop_time,
            anticipation: kip_anticipation,
            sleep_after: kip_sleep_after,
            awake: kip_awake,
            fidget_every: kip_fidget_every,
        });

    kip.child("mascot_key_light")
        .set(dual(rgba(1.0, 1.0, 1.0, 1.0), rgba(1.0, 1.0, 1.0, 1.0)));
    kip.child("mascot_sky")
        .set(dual(rgba(0.62, 0.68, 0.95, 1.0), rgba(0.8, 0.84, 1.0, 1.0)));
    kip.child("mascot_ground")
        .set(dual(rgba(0.24, 0.22, 0.32, 1.0), rgba(0.55, 0.53, 0.64, 1.0)));
    kip.child("mascot_rim")
        .set(dual(rgba(0.66, 0.8, 1.0, 1.0), rgba(1.0, 1.0, 1.0, 1.0)));
    kip.child("mascot_shadow")
        .set(dual(rgba(0.0, 0.0, 0.0, 0.45), rgba(0.12, 0.14, 0.3, 0.2)));

    let inks = kip.child("inks");
    inks.child("mascot_ink_body")
        .set(dual(rgba(0.498, 0.584, 0.961, 1.0), rgba(0.42, 0.51, 0.93, 1.0)))
        .set(MascotInk { glow: 0.0 });
    inks.child("mascot_ink_belly")
        .set(dual(rgba(0.639, 0.702, 1.0, 1.0), rgba(0.58, 0.65, 0.98, 1.0)))
        .set(MascotInk { glow: 0.0 });
    inks.child("mascot_ink_stalk")
        .set(dual(rgba(0.384, 0.463, 0.863, 1.0), rgba(0.33, 0.41, 0.82, 1.0)))
        .set(MascotInk { glow: 0.0 });
    inks.child("mascot_ink_foot")
        .set(dual(rgba(0.298, 0.361, 0.737, 1.0), rgba(0.26, 0.32, 0.69, 1.0)))
        .set(MascotInk { glow: 0.0 });
    inks.child("mascot_ink_eye")
        .set(dual(rgba(0.11, 0.129, 0.251, 1.0), rgba(0.11, 0.129, 0.251, 1.0)))
        .set(MascotInk { glow: 0.0 });
    inks.child("mascot_ink_glint")
        .set(dual(rgba(0.957, 0.965, 1.0, 1.0), rgba(0.957, 0.965, 1.0, 1.0)))
        .set(MascotInk { glow: 0.0 });
    inks.child("mascot_ink_cheek")
        .set(dual(rgba(0.933, 0.651, 0.824, 1.0), rgba(0.93, 0.6, 0.8, 1.0)))
        .set(MascotInk { glow: 0.0 });
    inks.child("mascot_ink_tip")
        .set(dual(rgba(0.71, 0.925, 1.0, 1.0), rgba(0.55, 0.85, 0.98, 1.0)))
        .set(MascotInk { glow: 1.0 });

    for (name, blend, length) in [
        ("idle", kip_idle_blend, kip_idle_len),
        ("thinking", kip_thinking_blend, kip_thinking_len),
        ("working", kip_working_blend, kip_working_len),
        ("happy", kip_happy_blend, kip_happy_len),
        ("confused", kip_confused_blend, kip_confused_len),
        ("sleeping", kip_sleeping_blend, kip_sleeping_len),
        ("wave", kip_wave_blend, kip_wave_len),
    ] {
        kip.child(name)
            .set(MascotClip { blend, speed: 1.0, amount: 1.0, length });
    }
}

//! Audio cues, ambient rain, instruments, parts, songs, and adaptive music moods
//! (ported from `scene/widgets/sound.flecs`).

use crate::audio::{Instrument, Mood, Part, RainOn, Song};
use harness_native_flecs::prelude::*;
use harness_native_ui_timeline_api::{Gain, Lasts, Onset, Pan, Pitch, Sound, Voice};

struct NoteSpec {
    name: &'static str,
    voice: Voice,
    at: f32,
    dur: Option<f32>,
    hz: f32,
    amp: f32,
    pan: Option<(f32, f32)>,
}

fn add_cue(cue_root: EntityView<'_>, name: &str, amp: f32, notes: &[NoteSpec]) {
    let c = cue_root.child(name).set(Gain { amp });
    for n in notes {
        let e = c
            .child(n.name)
            .set(Sound { voice: n.voice })
            .set(Onset { at: n.at })
            .set(Pitch { hz: n.hz })
            .set(Gain { amp: n.amp });
        if let Some(dur) = n.dur {
            e.set(Lasts { dur });
        }
        if let Some((pos, sweep)) = n.pan {
            e.set(Pan { pos, sweep });
        }
    }
}

fn inst(
    partials: &str,
    attack: f32,
    decay: f32,
    hold: bool,
    damp: f32,
    fm: f32,
    fm_ratio: f32,
    fm_decay: f32,
    drop: f32,
    drop_rate: f32,
    noise: f32,
    noise_decay: f32,
    room: f32,
) -> Instrument {
    Instrument {
        partials: ScriptString::from(partials),
        attack,
        decay,
        hold,
        damp,
        fm,
        fm_ratio,
        fm_decay,
        drop,
        drop_rate,
        noise,
        noise_decay,
        room,
    }
}

fn part(role: &str, steps: &str, octave: i32, pan: f32, chance: f32, beats: f32, hz: f32) -> Part {
    Part { role: ScriptString::from(role), steps: ScriptString::from(steps), octave, pan, chance, beats, hz }
}

pub fn build(w: WorldRef<'_>) {
    let sound = w.entity_named("hn::sound").add(flecs::OrderedChildren::ID).set(Gain { amp: 1.0 });
    sound.child("key").set(Pitch { hz: 220.0 });

    // ---- ambient rain (`hn::sound::ambient`) ----
    let ambient = sound.child("ambient").set(Gain { amp: 0.05 });
    ambient
        .child("roof")
        .set(RainOn {
            azimuth: 0.0,
            elevation: 80.0,
            distance: 2.5,
            hiss: 0.35,
            rate: 45.0,
            low: 160.0,
            high: 480.0,
            ring: 48.0,
            bend: 0.0,
        })
        .set(Gain { amp: 1.0 });
    ambient
        .child("window")
        .set(RainOn {
            azimuth: -75.0,
            elevation: 5.0,
            distance: 1.4,
            hiss: 0.1,
            rate: 9.0,
            low: 2400.0,
            high: 5200.0,
            ring: 95.0,
            bend: 0.0,
        })
        .set(Gain { amp: 0.6 });
    ambient
        .child("basin")
        .set(RainOn {
            azimuth: 120.0,
            elevation: -25.0,
            distance: 3.0,
            hiss: 0.0,
            rate: 1.4,
            low: 620.0,
            high: 1100.0,
            ring: 20.0,
            bend: 0.35,
        })
        .set(Gain { amp: 0.7 });
    ambient
        .child("garden")
        .set(RainOn {
            azimuth: 25.0,
            elevation: 0.0,
            distance: 9.0,
            hiss: 1.0,
            rate: 0.0,
            low: 500.0,
            high: 6500.0,
            ring: 1.0,
            bend: 0.0,
        })
        .set(Gain { amp: 2.2 });

    // ---- cues (`hn::sound::cue`) ----
    let cue = sound.child("cue");
    add_cue(
        cue,
        "emotion_negative",
        0.22,
        &[NoteSpec { name: "a", voice: Voice::Mallet, at: 0.0, dur: Some(0.35), hz: 330.0, amp: 0.035, pan: None }],
    );
    add_cue(
        cue,
        "exec",
        0.31,
        &[
            NoteSpec { name: "a", voice: Voice::Click, at: 0.0, dur: None, hz: 880.0, amp: 0.05, pan: Some((-0.2, 0.0)) },
            NoteSpec { name: "b", voice: Voice::Click, at: 0.07, dur: None, hz: 1320.0, amp: 0.05, pan: Some((0.2, 0.0)) },
        ],
    );
    add_cue(
        cue,
        "read",
        0.27,
        &[
            NoteSpec { name: "a", voice: Voice::Mallet, at: 0.0, dur: Some(0.8), hz: 440.0, amp: 0.05, pan: None },
            NoteSpec { name: "b", voice: Voice::Mallet, at: 0.09, dur: Some(0.9), hz: 554.37, amp: 0.04, pan: None },
        ],
    );
    add_cue(
        cue,
        "edit",
        0.27,
        &[
            NoteSpec { name: "a", voice: Voice::Click, at: 0.0, dur: None, hz: 1100.0, amp: 0.04, pan: Some((-0.3, 0.0)) },
            NoteSpec { name: "b", voice: Voice::Click, at: 0.06, dur: None, hz: 1100.0, amp: 0.04, pan: None },
            NoteSpec { name: "c", voice: Voice::Click, at: 0.12, dur: None, hz: 1320.0, amp: 0.05, pan: Some((0.3, 0.0)) },
        ],
    );
    add_cue(
        cue,
        "search",
        0.25,
        &[
            NoteSpec { name: "a", voice: Voice::Whoosh, at: 0.0, dur: Some(0.35), hz: 1800.0, amp: 0.04, pan: Some((-0.5, 1.0)) },
            NoteSpec { name: "b", voice: Voice::Click, at: 0.3, dur: None, hz: 1760.0, amp: 0.04, pan: Some((0.4, 0.0)) },
        ],
    );
    add_cue(
        cue,
        "net",
        0.23,
        &[
            NoteSpec { name: "a", voice: Voice::Bell, at: 0.0, dur: Some(1.6), hz: 659.25, amp: 0.03, pan: Some((-0.4, 0.0)) },
            NoteSpec { name: "b", voice: Voice::Bell, at: 0.12, dur: Some(1.8), hz: 880.0, amp: 0.025, pan: Some((0.4, 0.0)) },
        ],
    );
    add_cue(
        cue,
        "build",
        0.35,
        &[
            NoteSpec { name: "a", voice: Voice::Mallet, at: 0.0, dur: Some(1.0), hz: 110.0, amp: 0.06, pan: None },
            NoteSpec { name: "b", voice: Voice::Click, at: 0.01, dur: None, hz: 660.0, amp: 0.05, pan: None },
        ],
    );
    add_cue(
        cue,
        "spawn",
        0.27,
        &[
            NoteSpec { name: "a", voice: Voice::Whoosh, at: 0.0, dur: Some(0.6), hz: 3000.0, amp: 0.04, pan: Some((-0.6, 1.2)) },
            NoteSpec { name: "b", voice: Voice::Mallet, at: 0.45, dur: Some(1.0), hz: 880.0, amp: 0.05, pan: Some((0.5, 0.0)) },
        ],
    );
    add_cue(
        cue,
        "wait",
        0.19,
        &[NoteSpec { name: "a", voice: Voice::Mallet, at: 0.0, dur: Some(1.2), hz: 329.63, amp: 0.04, pan: None }],
    );
    add_cue(
        cue,
        "sql",
        0.25,
        &[
            NoteSpec { name: "a", voice: Voice::Mallet, at: 0.0, dur: Some(0.6), hz: 277.18, amp: 0.04, pan: None },
            NoteSpec { name: "b", voice: Voice::Mallet, at: 0.06, dur: Some(0.6), hz: 329.63, amp: 0.04, pan: None },
            NoteSpec { name: "c", voice: Voice::Mallet, at: 0.12, dur: Some(0.8), hz: 440.0, amp: 0.04, pan: None },
        ],
    );
    add_cue(
        cue,
        "think",
        0.15,
        &[NoteSpec { name: "a", voice: Voice::Bell, at: 0.0, dur: Some(2.0), hz: 554.37, amp: 0.03, pan: None }],
    );
    add_cue(
        cue,
        "fresh",
        0.3,
        &[
            NoteSpec { name: "a", voice: Voice::Whoosh, at: 0.0, dur: Some(0.25), hz: 2400.0, amp: 0.02, pan: Some((-0.4, 0.8)) },
            NoteSpec { name: "b", voice: Voice::Mallet, at: 0.08, dur: Some(1.2), hz: 440.0, amp: 0.045, pan: Some((-0.2, 0.0)) },
            NoteSpec { name: "c", voice: Voice::Mallet, at: 0.2, dur: Some(1.6), hz: 659.25, amp: 0.045, pan: Some((0.2, 0.0)) },
        ],
    );
    add_cue(
        cue,
        "send",
        0.22,
        &[
            NoteSpec { name: "a", voice: Voice::Mallet, at: 0.0, dur: Some(0.7), hz: 554.37, amp: 0.04, pan: None },
            NoteSpec { name: "b", voice: Voice::Mallet, at: 0.07, dur: Some(0.9), hz: 739.99, amp: 0.035, pan: None },
        ],
    );
    add_cue(
        cue,
        "copy",
        0.2,
        &[
            NoteSpec { name: "a", voice: Voice::Click, at: 0.0, dur: None, hz: 1320.0, amp: 0.04, pan: None },
            NoteSpec { name: "b", voice: Voice::Click, at: 0.05, dur: None, hz: 1760.0, amp: 0.04, pan: None },
        ],
    );
    add_cue(
        cue,
        "select",
        0.1,
        &[NoteSpec { name: "a", voice: Voice::Click, at: 0.0, dur: None, hz: 740.0, amp: 0.03, pan: None }],
    );
    add_cue(
        cue,
        "open",
        0.14,
        &[NoteSpec { name: "a", voice: Voice::Whoosh, at: 0.0, dur: Some(0.2), hz: 3200.0, amp: 0.02, pan: Some((0.0, 0.0)) }],
    );
    add_cue(
        cue,
        "archive",
        0.2,
        &[
            NoteSpec { name: "a", voice: Voice::Mallet, at: 0.0, dur: Some(0.6), hz: 440.0, amp: 0.04, pan: None },
            NoteSpec { name: "b", voice: Voice::Mallet, at: 0.09, dur: Some(1.0), hz: 329.63, amp: 0.04, pan: None },
        ],
    );
    add_cue(
        cue,
        "fail",
        0.28,
        &[
            NoteSpec { name: "a", voice: Voice::Mallet, at: 0.0, dur: Some(1.2), hz: 220.0, amp: 0.05, pan: None },
            NoteSpec { name: "b", voice: Voice::Mallet, at: 0.16, dur: Some(1.8), hz: 196.0, amp: 0.05, pan: None },
        ],
    );
    add_cue(
        cue,
        "ready",
        0.25,
        &[NoteSpec { name: "a", voice: Voice::Bell, at: 0.0, dur: Some(3.0), hz: 440.0, amp: 0.03, pan: None }],
    );
    add_cue(
        cue,
        "done",
        0.25,
        &[
            NoteSpec { name: "a", voice: Voice::Mallet, at: 0.0, dur: Some(0.5), hz: 440.0, amp: 0.05, pan: None },
            NoteSpec { name: "b", voice: Voice::Mallet, at: 0.1, dur: Some(0.6), hz: 659.25, amp: 0.04, pan: None },
        ],
    );

    // ---- instruments (`hn::sound::inst::*`) ----
    let _ = sound.child("inst");
    let inst_pad = w.prefab("hn::sound::inst::Pad").set(inst(
        "1 0.33  2.004 0.14  2.997 0.06",
        1.2, 1.4, true, 0.0, 0.0, 1.0, 1.0, 0.0, 1.0, 0.0, 1.0, 0.35,
    ));
    let inst_bass = w.prefab("hn::sound::inst::Bass").set(inst(
        "1 1  2 0.28",
        0.008, 2.6, false, 0.0, 0.0, 1.0, 1.0, 0.0, 1.0, 0.0, 1.0, 0.12,
    ));
    let inst_pluck = w.prefab("hn::sound::inst::Pluck").set(inst(
        "1 0.7  2.002 0.35  3.005 0.23  4.01 0.17  5.015 0.14  6.02 0.11",
        0.0025, 1.6, false, 1.3, 0.0, 1.0, 1.0, 0.0, 1.0, 0.0, 1.0, 0.32,
    ));
    let inst_bell = w.prefab("hn::sound::inst::Bell").set(inst(
        "1 0.6",
        0.003, 1.1, false, 0.0, 1.6, 3.5, 2.2, 0.0, 1.0, 0.0, 1.0, 0.45,
    ));
    let inst_kick = w.prefab("hn::sound::inst::Kick").set(inst(
        "1 1",
        0.001, 9.0, false, 0.0, 0.0, 1.0, 1.0, 90.0, 32.0, 0.0, 1.0, 0.03,
    ));
    let inst_taiko = w.prefab("hn::sound::inst::Taiko").set(inst(
        "1 1",
        0.001, 6.5, false, 0.0, 0.0, 1.0, 1.0, 50.0, 22.0, 0.25, 70.0, 0.25,
    ));
    let inst_hat = w.prefab("hn::sound::inst::Hat").set(inst(
        "",
        0.001, 55.0, false, 0.0, 0.0, 1.0, 1.0, 0.0, 1.0, 0.5, 55.0, 0.03,
    ));
    let inst_flute = w.prefab("hn::sound::inst::Flute").set(inst(
        "1 0.6  2 0.1  3 0.045",
        0.09, 3.2, true, 0.0, 0.0, 1.0, 1.0, 0.0, 1.0, 0.012, 2.5, 0.5,
    ));
    let inst_piano = w.prefab("hn::sound::inst::Piano").set(inst(
        "1 0.7  2.001 0.26  3.003 0.1  4.007 0.04",
        0.006, 0.9, false, 2.2, 0.0, 1.0, 1.0, 0.0, 1.0, 0.0, 1.0, 0.5,
    ));
    let inst_marimba = w.prefab("hn::sound::inst::Marimba").set(inst(
        "1 0.8  3.93 0.16  9.5 0.03",
        0.002, 3.4, false, 1.8, 0.0, 1.0, 1.0, 0.0, 1.0, 0.0, 1.0, 0.3,
    ));
    let inst_strings = w.prefab("hn::sound::inst::Strings").set(inst(
        "1 0.3  2.003 0.16  3.004 0.1  4.006 0.05  5.01 0.03",
        1.6, 1.1, true, 0.0, 0.0, 1.0, 1.0, 0.0, 1.0, 0.0, 1.0, 0.45,
    ));
    let inst_harp = w.prefab("hn::sound::inst::Harp").set(inst(
        "1 0.75  2 0.3  3 0.12  4.002 0.05",
        0.003, 0.9, false, 0.9, 0.0, 1.0, 1.0, 0.0, 1.0, 0.0, 1.0, 0.45,
    ));
    let inst_glass = w.prefab("hn::sound::inst::Glass").set(inst(
        "1 0.5  2.76 0.12  5.4 0.04",
        0.004, 0.8, false, 0.6, 0.0, 1.0, 1.0, 0.0, 1.0, 0.0, 1.0, 0.55,
    ));

    // ---- parts (`hn::sound::part::*`) ----
    let _ = sound.child("part");
    let part_pad = w.prefab("hn::sound::part::Pad").is_a(inst_pad).set(part("chord", "0", 1, 0.0, 1.0, 4.0, 0.0));
    let part_bass = w.prefab("hn::sound::part::Bass").is_a(inst_bass).set(part("root", "0 8", 0, 0.0, 1.0, 1.0, 0.0));
    let part_bass_push = w.prefab("hn::sound::part::BassPush").is_a(inst_bass).set(part("root", "0 6 8 14", 0, 0.0, 1.0, 1.0, 0.0));
    let part_arp = w.prefab("hn::sound::part::Arp").is_a(inst_pluck).set(part("arp", "0 2 4 6 8 10 12 14", 2, 0.0, 1.0, 1.0, 0.0));
    let part_arp_fast = w.prefab("hn::sound::part::ArpFast").is_a(inst_pluck).set(part("arp", "0 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15", 2, 0.0, 1.0, 1.0, 0.0));
    let part_lead = w.prefab("hn::sound::part::Lead").is_a(inst_pluck).set(part("motif", "", 2, 0.0, 1.0, 1.0, 0.0));
    let part_lead_sparse = w.prefab("hn::sound::part::LeadSparse").is_a(inst_pluck).set(part("motif", "", 2, 0.0, 0.3, 1.0, 0.0));
    let part_pad_strings = w.prefab("hn::sound::part::PadStrings").is_a(inst_strings).set(part("chord", "0", 1, 0.0, 1.0, 4.0, 0.0));
    let part_lead_flute = w.prefab("hn::sound::part::LeadFlute").is_a(inst_flute).set(part("motif", "", 2, 0.1, 0.8, 1.5, 0.0));
    let part_lead_piano = w.prefab("hn::sound::part::LeadPiano").is_a(inst_piano).set(part("motif", "", 1, -0.1, 0.85, 1.0, 0.0));
    let part_lead_marimba = w.prefab("hn::sound::part::LeadMarimba").is_a(inst_marimba).set(part("motif", "", 2, 0.0, 0.9, 1.0, 0.0));
    let part_arp_harp = w.prefab("hn::sound::part::ArpHarp").is_a(inst_harp).set(part("arp", "0 3 6 8 11 14", 2, 0.0, 1.0, 1.0, 0.0));
    let part_arp_piano = w.prefab("hn::sound::part::ArpPiano").is_a(inst_piano).set(part("arp", "0 4 6 8 12 14", 1, 0.0, 1.0, 1.0, 0.0));
    let part_arp_marimba = w.prefab("hn::sound::part::ArpMarimba").is_a(inst_marimba).set(part("arp", "0 2 3 6 8 10 11 14", 2, 0.0, 1.0, 1.0, 0.0));
    let part_bells_glass = w.prefab("hn::sound::part::BellsGlass").is_a(inst_glass).set(part("sparkle", "0 6 12", 3, 0.0, 0.16, 1.0, 0.0));
    let part_bells_rare = w.prefab("hn::sound::part::BellsRare").is_a(inst_bell).set(part("sparkle", "0 8", 3, 0.0, 0.1, 1.0, 0.0));
    let part_bells = w.prefab("hn::sound::part::Bells").is_a(inst_bell).set(part("sparkle", "0 4 8 12", 3, 0.0, 0.22, 1.0, 0.0));
    let part_kick = w.prefab("hn::sound::part::Kick").is_a(inst_kick).set(part("hit", "0 8", 0, 0.0, 1.0, 1.0, 46.0));
    let part_kick_busy = w.prefab("hn::sound::part::KickBusy").is_a(inst_kick).set(part("hit", "0 3 8 11", 0, 0.0, 1.0, 1.0, 46.0));
    let part_taiko = w.prefab("hn::sound::part::Taiko").is_a(inst_taiko).set(part("hit", "4 12", 0, 0.2, 1.0, 1.0, 96.0));
    let part_taiko_busy = w.prefab("hn::sound::part::TaikoBusy").is_a(inst_taiko).set(part("hit", "4 12 14", 0, 0.2, 1.0, 1.0, 96.0));
    let part_hat = w.prefab("hn::sound::part::Hat").is_a(inst_hat).set(part("hit", "2 6 10 14", 0, -0.3, 1.0, 1.0, 0.0));
    let part_hat_busy = w.prefab("hn::sound::part::HatBusy").is_a(inst_hat).set(part("hit", "1 2 3 5 6 7 9 10 11 13 14 15", 0, -0.3, 1.0, 1.0, 0.0));

    // ---- songs (`hn::sound::song`) ----
    let song = sound.child("song");
    song.child("sencha").set(Song {
        key: 0,
        tempo: 1.0,
        bars: 48,
        scale: ScriptString::from("0 2 4 7 9"),
        night: ScriptString::from("0 2 3 7 8"),
        chords: ScriptString::from("0 3 0 2 0 3 2 4"),
        bridge: ScriptString::from("3 2 0 4 3 2 4 0"),
    });

    let oolong = song.child("oolong").set(Song {
        key: -5,
        tempo: 0.88,
        bars: 40,
        scale: ScriptString::from("0 2 5 7 9"),
        night: ScriptString::from("0 1 5 7 8"),
        chords: ScriptString::from("0 0 3 0 0 2 3 0"),
        bridge: ScriptString::from("3 3 0 0 2 3 0 0"),
    });
    oolong.child("pad").is_a(part_pad_strings);
    oolong.child("lead").is_a(part_lead_flute);
    oolong.child("bells").is_a(part_bells_glass);

    let jasmine = song.child("jasmine").set(Song {
        key: 3,
        tempo: 0.92,
        bars: 48,
        scale: ScriptString::from("0 2 4 5 7 9 11"),
        night: ScriptString::from("0 2 3 5 7 8 10"),
        chords: ScriptString::from("0 5 3 4 0 5 3 3"),
        bridge: ScriptString::from("3 4 5 2 3 4 0 0"),
    });
    jasmine.child("lead").is_a(part_lead_piano);
    jasmine.child("arp").is_a(part_arp_piano);

    let puerh = song.child("puerh").set(Song {
        key: -2,
        tempo: 1.04,
        bars: 56,
        scale: ScriptString::from("0 3 5 7 10"),
        night: ScriptString::from("0 1 5 7 10"),
        chords: ScriptString::from("0 0 3 2 0 0 4 3"),
        bridge: ScriptString::from("2 2 3 3 4 4 3 0"),
    });
    puerh.child("lead").is_a(part_lead_marimba);
    puerh.child("arp").is_a(part_arp_marimba);

    let hojicha = song.child("hojicha").set(Song {
        key: -7,
        tempo: 1.06,
        bars: 48,
        scale: ScriptString::from("0 2 4 7 9 11"),
        night: ScriptString::from("0 2 3 7 9 10"),
        chords: ScriptString::from("0 4 3 0 2 4 3 0"),
        bridge: ScriptString::from("3 0 4 2 3 0 4 4"),
    });
    hojicha.child("pad").is_a(part_pad_strings);
    hojicha.child("arp").is_a(part_arp_harp);
    hojicha.child("bells").is_a(part_bells_glass);

    let matcha = song.child("matcha").set(Song {
        key: 2,
        tempo: 0.96,
        bars: 40,
        scale: ScriptString::from("0 2 4 6 9"),
        night: ScriptString::from("0 2 3 7 9"),
        chords: ScriptString::from("0 2 0 3 0 2 4 3"),
        bridge: ScriptString::from("4 3 2 0 4 3 0 0"),
    });
    matcha.child("lead").is_a(part_lead_flute);
    matcha.child("arp").is_a(part_arp_harp);

    // ---- moods (`hn::sound::mood`) ----
    let mood = sound.child("mood").set(Gain { amp: 0.55 });

    let rest = mood.child("rest").set(Mood {
        tempo: 48.0,
        scale: ScriptString::from(""),
        night: ScriptString::from(""),
        chords: ScriptString::from(""),
    });
    rest.child("pad").is_a(part_pad).set(Gain { amp: 0.04 });
    rest.child("lead").is_a(part_lead_sparse).set(Gain { amp: 0.045 });
    rest.child("bells").is_a(part_bells_rare).set(Gain { amp: 0.025 });

    let calm = mood.child("calm").set(Mood {
        tempo: 60.0,
        scale: ScriptString::from(""),
        night: ScriptString::from(""),
        chords: ScriptString::from(""),
    });
    calm.child("pad").is_a(part_pad).set(Gain { amp: 0.06 });
    calm.child("lead").is_a(part_lead).set(Gain { amp: 0.065 });
    calm.child("bells").is_a(part_bells).set(Gain { amp: 0.03 });

    let flow = mood.child("flow").set(Mood {
        tempo: 80.0,
        scale: ScriptString::from(""),
        night: ScriptString::from(""),
        chords: ScriptString::from(""),
    });
    flow.child("pad").is_a(part_pad).set(Gain { amp: 0.05 });
    flow.child("bass").is_a(part_bass).set(Gain { amp: 0.12 });
    flow.child("arp").is_a(part_arp).set(Gain { amp: 0.055 });
    flow.child("lead").is_a(part_lead).set(Gain { amp: 0.08 });
    flow.child("bells").is_a(part_bells).set(Gain { amp: 0.015 });

    let drive = mood.child("drive").set(Mood {
        tempo: 104.0,
        scale: ScriptString::from(""),
        night: ScriptString::from(""),
        chords: ScriptString::from(""),
    });
    drive.child("pad").is_a(part_pad).set(Gain { amp: 0.04 });
    drive.child("bass").is_a(part_bass_push).set(Gain { amp: 0.18 });
    drive.child("arp").is_a(part_arp_fast).set(Gain { amp: 0.09 });
    drive.child("lead").is_a(part_lead).set(Gain { amp: 0.09 });
    drive.child("kick").is_a(part_kick).set(Gain { amp: 0.25 });
    drive.child("taiko").is_a(part_taiko).set(Gain { amp: 0.16 });
    drive.child("hat").is_a(part_hat).set(Gain { amp: 0.045 });

    let battle = mood.child("battle").set(Mood {
        tempo: 132.0,
        scale: ScriptString::from("0 3 5 7 10"),
        night: ScriptString::from("0 3 5 7 10"),
        chords: ScriptString::from("0 0 2 3"),
    });
    battle.child("pad").is_a(part_pad).set(Gain { amp: 0.033 });
    battle.child("bass").is_a(part_bass_push).set(Gain { amp: 0.24 });
    battle.child("arp").is_a(part_arp_fast).set(Gain { amp: 0.12 });
    battle.child("lead").is_a(part_lead).set(Gain { amp: 0.12 });
    battle.child("kick").is_a(part_kick_busy).set(Gain { amp: 0.45 });
    battle.child("taiko").is_a(part_taiko_busy).set(Gain { amp: 0.3 });
    battle.child("hat").is_a(part_hat_busy).set(Gain { amp: 0.08 });
}

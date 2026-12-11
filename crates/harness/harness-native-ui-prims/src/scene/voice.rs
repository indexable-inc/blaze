//! Soundtrack voice prefabs (`voice::*`, ported from `scene/voice.flecs`).

use harness_native_flecs::prelude::*;
use harness_native_ui_timeline_api::{Gain, Lasts, Pan, Pitch, Sound, Voice};

pub(crate) fn build(w: WorldRef<'_>) {
    let base = w.prefab("voice::Base").set(Pan { pos: 0.0, sweep: 0.0 });

    w.prefab("voice::Bell")
        .is_a(base)
        .set(Sound { voice: Voice::Bell })
        .set(Lasts { dur: 1.6 })
        .set(Pitch { hz: 880.0 })
        .set(Gain { amp: 0.04 });

    w.prefab("voice::Mallet")
        .is_a(base)
        .set(Sound { voice: Voice::Mallet })
        .set(Lasts { dur: 1.8 })
        .set(Pitch { hz: 440.0 })
        .set(Gain { amp: 0.05 });

    w.prefab("voice::Bass")
        .is_a(base)
        .set(Sound { voice: Voice::Bass })
        .set(Lasts { dur: 2.0 })
        .set(Pitch { hz: 55.0 })
        .set(Gain { amp: 0.08 });

    w.prefab("voice::Click")
        .is_a(base)
        .set(Sound { voice: Voice::Click })
        .set(Pitch { hz: 3000.0 })
        .set(Gain { amp: 0.06 });

    w.prefab("voice::Thud")
        .is_a(base)
        .set(Sound { voice: Voice::Thud })
        .set(Gain { amp: 0.25 });

    w.prefab("voice::Whoosh")
        .is_a(base)
        .set(Sound { voice: Voice::Whoosh })
        .set(Lasts { dur: 0.6 })
        .set(Pitch { hz: 2000.0 })
        .set(Gain { amp: 0.03 })
        .set(Pan { pos: -0.5, sweep: 1.0 });

    w.prefab("voice::Fire")
        .is_a(base)
        .set(Sound { voice: Voice::Fire })
        .set(Lasts { dur: 3.0 });
}

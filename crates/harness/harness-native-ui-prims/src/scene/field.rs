//! Text field prefabs beyond `ui::TextArea` (`ui::field` module, ported from `scene/field.flecs`).

use super::{fit, grow, size, var_f32};
use harness_native_flecs::prelude::*;
use harness_native_ui_layout_api::{CaretScroll, GrowLimit};

pub(crate) fn build(w: WorldRef<'_>) {
    let _module = w.module("ui::field");
    let text_area = w.lookup("ui::TextArea");

    w.prefab("ui::field::GrowingTextArea")
        .is_a(text_area)
        .set(size(grow(), fit()))
        .set(GrowLimit { share: var_f32(w, "textarea_grow_share"), keep: 0.0 })
        .set(CaretScroll {
            margin: var_f32(w, "textarea_caret_margin"),
            omega: var_f32(w, "textarea_glide_omega"),
            zeta: var_f32(w, "textarea_glide_zeta"),
        });
}

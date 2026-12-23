//! Design tokens, theme tones, root look prefabs, and syntax-highlighting `code_ink` palette
//! (ported from `scene/00-tokens.flecs`).

use harness_native_flecs::prelude::*;
use harness_native_ui_look_api::{Edge, Fill, Rgba, Shape};

// A missing or mistyped live token must not abort the whole scene. Keep the
// affected dimension at zero or the fill transparent and identify the token.
pub(super) fn tone(w: WorldRef<'_>, name: &str) -> Fill {
    w.try_var::<Fill>(name).unwrap_or_else(|| {
        eprintln!("harness-native: missing fill token {name}, using transparent");
        fill([0.0; 4], [0.0; 4])
    })
}

pub(super) fn tok(w: WorldRef<'_>, name: &str) -> f32 {
    w.try_var::<f32>(name)
        .or_else(|| w.try_var::<f64>(name).map(crate::narrow))
        .or_else(|| w.try_var::<i32>(name).map(|v| crate::signed_f32(i64::from(v))))
        .unwrap_or_else(|| {
            eprintln!("harness-native: missing numeric token {name}, using zero");
            0.0
        })
}

pub(super) fn tok_i32(w: WorldRef<'_>, name: &str) -> i32 {
    w.try_var::<i32>(name)
        .or_else(|| w.try_var::<f32>(name).map(|v| crate::pixel(f64::from(v))))
        .or_else(|| w.try_var::<f64>(name).map(crate::pixel))
        .unwrap_or_else(|| {
            eprintln!("harness-native: missing integer token {name}, using zero");
            0
        })
}

const fn rgba([r, g, b, a]: [f32; 4]) -> Rgba {
    Rgba { r, g, b, a }
}

const fn fill(d: [f32; 4], l: [f32; 4]) -> Fill {
    Fill { dark: rgba(d), light: rgba(l) }
}

fn bind_fill(w: WorldRef<'_>, path: &'static str, token: &'static str) {
    let f = tone(w, token);
    if let Some(e) = w.try_lookup(path) {
        e.set(f);
    }
    w.on_var_changed(token, move |w| {
        if let Some(e) = w.try_lookup(path) {
            e.set(tone(w, token));
        }
    });
}

fn bind_edge(w: WorldRef<'_>, path: &'static str, token: &'static str) {
    let f = tone(w, token);
    if let Some(e) = w.try_lookup(path) {
        e.set(Edge { dark: f.dark, light: f.light });
    }
    w.on_var_changed(token, move |w| {
        if let Some(e) = w.try_lookup(path) {
            let f = tone(w, token);
            e.set(Edge { dark: f.dark, light: f.light });
        }
    });
}

pub fn build(w: WorldRef<'_>) {
    // ---- Mutable theme colour tokens (`export mut tone_*`) ----
    let tone_ground = fill([0.039, 0.043, 0.051, 1.0], [0.949, 0.945, 0.933, 1.0]);
    let tone_sidebar = fill([0.039, 0.043, 0.051, 0.72], [0.949, 0.945, 0.933, 0.66]);
    let tone_card = fill([0.067, 0.071, 0.086, 1.0], [0.965, 0.961, 0.949, 1.0]);
    let tone_raised = fill([0.086, 0.094, 0.11, 1.0], [0.965, 0.961, 0.949, 1.0]);
    let tone_well = fill([0.027, 0.031, 0.035, 1.0], [0.922, 0.918, 0.898, 1.0]);
    let tone_term_ground = fill([0.039, 0.043, 0.051, 1.0], [0.039, 0.043, 0.051, 1.0]);
    let tone_line = fill([0.102, 0.11, 0.129, 1.0], [0.863, 0.859, 0.835, 1.0]);
    let tone_line_strong = fill([0.149, 0.161, 0.188, 1.0], [0.804, 0.800, 0.776, 1.0]);
    let tone_ink_strong = fill([0.929, 0.937, 0.949, 1.0], [0.086, 0.086, 0.090, 1.0]);
    let tone_ink = fill([0.855, 0.863, 0.882, 1.0], [0.275, 0.275, 0.290, 1.0]);
    let tone_ink_muted = fill([0.545, 0.565, 0.6, 1.0], [0.420, 0.416, 0.431, 1.0]);
    let tone_ink_faint = fill([0.353, 0.373, 0.412, 1.0], [0.635, 0.631, 0.616, 1.0]);
    let tone_hover = fill([1.0, 1.0, 1.0, 0.04], [0.086, 0.086, 0.090, 0.04]);
    let tone_wash = fill([1.0, 1.0, 1.0, 0.06], [0.086, 0.086, 0.090, 0.06]);
    let tone_selection = fill([0.102, 0.114, 0.137, 1.0], [0.086, 0.086, 0.090, 0.06]);
    let tone_selection_focus = fill([0.137, 0.149, 0.176, 1.0], [0.086, 0.086, 0.090, 0.085]);
    let tone_press = fill([1.0, 1.0, 1.0, 0.1], [0.086, 0.086, 0.090, 0.11]);
    let tone_scrim = fill([0.0, 0.0, 0.0, 0.36], [0.0, 0.0, 0.0, 0.14]);
    let tone_clear = fill([0.0, 0.0, 0.0, 0.0], [0.0, 0.0, 0.0, 0.0]);
    let tone_text_selection = fill([0.122, 0.227, 0.42, 0.9], [0.086, 0.086, 0.090, 0.18]);
    let tone_copy_sheen = fill([0.72, 0.82, 1.0, 0.24], [0.22, 0.443, 0.882, 0.16]);
    let tone_sheen = fill([0.9, 0.95, 1.0, 1.0], [0.11, 0.30, 0.74, 1.0]);
    let tone_accent = fill([0.302, 0.557, 1.0, 1.0], [0.22, 0.443, 0.882, 1.0]);
    let tone_accent_wash = fill([0.302, 0.557, 1.0, 0.16], [0.22, 0.443, 0.882, 0.16]);
    let tone_on_accent = fill([1.0, 1.0, 1.0, 1.0], [1.0, 1.0, 1.0, 1.0]);
    let tone_aside = fill([0.063, 0.094, 0.161, 1.0], [0.904, 0.921, 0.948, 1.0]);
    let tone_aside_line = fill([0.302, 0.557, 1.0, 0.4], [0.22, 0.443, 0.882, 0.35]);
    let tone_link = fill([0.478, 0.655, 1.0, 1.0], [0.149, 0.459, 0.749, 1.0]);
    let tone_code_ink = fill([0.808, 0.816, 0.839, 1.0], [0.031, 0.031, 0.031, 1.0]);
    let tone_success = fill([0.427, 0.69, 0.514, 1.0], [0.125, 0.541, 0.235, 1.0]);
    let tone_warning = fill([0.835, 0.588, 0.216, 1.0], [0.761, 0.49, 0.016, 1.0]);
    let tone_error = fill([0.961, 0.494, 0.518, 1.0], [0.788, 0.31, 0.31, 1.0]);
    let tone_success_wash = fill([0.427, 0.69, 0.514, 0.12], [0.125, 0.541, 0.235, 0.1]);
    let tone_warning_wash = fill([0.835, 0.588, 0.216, 0.12], [0.761, 0.49, 0.016, 0.11]);
    let tone_error_wash = fill([0.961, 0.494, 0.518, 0.12], [0.788, 0.31, 0.31, 0.1]);
    let tone_knob = fill([0.95, 0.95, 0.96, 1.0], [1.0, 1.0, 1.0, 1.0]);
    let tone_scroller_knob = fill([1.0, 1.0, 1.0, 0.18], [0.086, 0.086, 0.090, 0.20]);
    let tone_scroller_track = fill([1.0, 1.0, 1.0, 0.03], [0.086, 0.086, 0.090, 0.03]);
    let tone_guide = fill([0.122, 0.133, 0.153, 1.0], [0.086, 0.086, 0.090, 0.10]);
    let tone_level_groove = fill([1.0, 1.0, 1.0, 0.12], [0.0, 0.0, 0.0, 0.09]);
    let tone_level_tick = fill([1.0, 1.0, 1.0, 0.30], [0.0, 0.0, 0.0, 0.24]);
    let tone_level_knob = fill([0.95, 0.95, 0.96, 1.0], [1.0, 1.0, 1.0, 1.0]);
    let tone_level_knob_edge = fill([0.0, 0.0, 0.0, 0.30], [0.0, 0.0, 0.0, 0.18]);
    let tone_stats_plate = fill([0.0, 0.0, 0.0, 0.62], [0.0, 0.0, 0.0, 0.62]);
    let tone_stats_ink = fill([1.0, 1.0, 1.0, 0.90], [1.0, 1.0, 1.0, 0.90]);
    let tone_stats_bar = fill([0.427, 0.69, 0.514, 0.85], [0.427, 0.69, 0.514, 0.85]);
    let tone_stats_hot = fill([0.961, 0.494, 0.518, 1.0], [0.961, 0.494, 0.518, 1.0]);
    let tone_gh_open = fill([0.247, 0.725, 0.314, 1.0], [0.102, 0.498, 0.216, 1.0]);
    let tone_gh_draft = fill([0.569, 0.596, 0.631, 1.0], [0.349, 0.388, 0.431, 1.0]);
    let tone_gh_merged = fill([0.671, 0.490, 0.973, 1.0], [0.510, 0.314, 0.875, 1.0]);
    let tone_gh_closed = fill([0.973, 0.318, 0.286, 1.0], [0.812, 0.133, 0.180, 1.0]);
    let tone_gh_ci_pending = fill([0.824, 0.600, 0.133, 1.0], [0.604, 0.404, 0.0, 1.0]);
    let tone_series1 = fill([0.224, 0.529, 0.898, 1.0], [0.165, 0.471, 0.839, 1.0]);
    let tone_series2 = fill([0.851, 0.349, 0.149, 1.0], [0.922, 0.408, 0.204, 1.0]);
    let tone_series3 = fill([0.098, 0.620, 0.439, 1.0], [0.106, 0.686, 0.478, 1.0]);
    let tone_series4 = fill([0.788, 0.522, 0.000, 1.0], [0.929, 0.631, 0.000, 1.0]);
    let tone_series5 = fill([0.835, 0.318, 0.506, 1.0], [0.910, 0.482, 0.643, 1.0]);
    let tone_series6 = fill([0.000, 0.514, 0.000, 1.0], [0.000, 0.514, 0.000, 1.0]);
    let tone_series7 = fill([0.565, 0.522, 0.914, 1.0], [0.384, 0.314, 0.839, 1.0]);
    let tone_series8 = fill([0.902, 0.404, 0.404, 1.0], [0.890, 0.286, 0.282, 1.0]);
    let tone_gen_video_bar = fill([0.08, 0.08, 0.09, 0.72], [0.08, 0.08, 0.09, 0.72]);
    let tone_gen_video_ink = fill([1.0, 1.0, 1.0, 0.82], [1.0, 1.0, 1.0, 0.82]);
    let tone_gen_video_ink_hover = fill([1.0, 1.0, 1.0, 1.0], [1.0, 1.0, 1.0, 1.0]);
    let tone_gen_video_track = fill([1.0, 1.0, 1.0, 0.28], [1.0, 1.0, 1.0, 0.28]);
    let tone_gen_video_fill = fill([1.0, 1.0, 1.0, 0.92], [1.0, 1.0, 1.0, 0.92]);

    for (name, val) in [
        ("tone_ground", tone_ground),
        ("tone_sidebar", tone_sidebar),
        ("tone_card", tone_card),
        ("tone_raised", tone_raised),
        ("tone_well", tone_well),
        ("tone_term_ground", tone_term_ground),
        ("tone_line", tone_line),
        ("tone_line_strong", tone_line_strong),
        ("tone_ink_strong", tone_ink_strong),
        ("tone_ink", tone_ink),
        ("tone_ink_muted", tone_ink_muted),
        ("tone_ink_faint", tone_ink_faint),
        ("tone_hover", tone_hover),
        ("tone_wash", tone_wash),
        ("tone_selection", tone_selection),
        ("tone_selection_focus", tone_selection_focus),
        ("tone_press", tone_press),
        ("tone_scrim", tone_scrim),
        ("tone_clear", tone_clear),
        ("tone_text_selection", tone_text_selection),
        ("tone_copy_sheen", tone_copy_sheen),
        ("tone_sheen", tone_sheen),
        ("tone_accent", tone_accent),
        ("tone_level_fill", tone_ink),
        ("tone_level_scale", tone_ink_faint),
        ("tone_accent_wash", tone_accent_wash),
        ("tone_on_accent", tone_on_accent),
        ("tone_aside", tone_aside),
        ("tone_aside_line", tone_aside_line),
        ("tone_link", tone_link),
        ("tone_code_ink", tone_code_ink),
        ("tone_success", tone_success),
        ("tone_warning", tone_warning),
        ("tone_error", tone_error),
        ("tone_success_wash", tone_success_wash),
        ("tone_warning_wash", tone_warning_wash),
        ("tone_error_wash", tone_error_wash),
        ("tone_knob", tone_knob),
        ("tone_scroller_knob", tone_scroller_knob),
        ("tone_scroller_track", tone_scroller_track),
        ("tone_guide", tone_guide),
        ("tone_level_groove", tone_level_groove),
        ("tone_level_tick", tone_level_tick),
        ("tone_level_knob", tone_level_knob),
        ("tone_level_knob_edge", tone_level_knob_edge),
        ("tone_kind_claude", tone_ink_muted),
        ("tone_kind_codex", tone_ink_muted),
        ("tone_kind_cursor", tone_ink_muted),
        ("tone_stats_plate", tone_stats_plate),
        ("tone_stats_ink", tone_stats_ink),
        ("tone_stats_bar", tone_stats_bar),
        ("tone_stats_hot", tone_stats_hot),
        ("tone_gh_open", tone_gh_open),
        ("tone_gh_draft", tone_gh_draft),
        ("tone_gh_merged", tone_gh_merged),
        ("tone_gh_closed", tone_gh_closed),
        ("tone_gh_ci_success", tone_gh_open),
        ("tone_gh_ci_failure", tone_gh_closed),
        ("tone_gh_ci_pending", tone_gh_ci_pending),
        ("tone_series1", tone_series1),
        ("tone_series2", tone_series2),
        ("tone_series3", tone_series3),
        ("tone_series4", tone_series4),
        ("tone_series5", tone_series5),
        ("tone_series6", tone_series6),
        ("tone_series7", tone_series7),
        ("tone_series8", tone_series8),
        ("tone_gen_video_bar", tone_gen_video_bar),
        ("tone_gen_video_ink", tone_gen_video_ink),
        ("tone_gen_video_ink_hover", tone_gen_video_ink_hover),
        ("tone_gen_video_track", tone_gen_video_track),
        ("tone_gen_video_fill", tone_gen_video_fill),
        ("tone_gen_wheel_0", fill([0.950, 0.209, 0.209, 1.0], [0.950, 0.209, 0.209, 1.0])),
        ("tone_gen_wheel_1", fill([0.950, 0.580, 0.209, 1.0], [0.950, 0.580, 0.209, 1.0])),
        ("tone_gen_wheel_2", fill([0.950, 0.950, 0.209, 1.0], [0.950, 0.950, 0.209, 1.0])),
        ("tone_gen_wheel_3", fill([0.580, 0.950, 0.209, 1.0], [0.580, 0.950, 0.209, 1.0])),
        ("tone_gen_wheel_4", fill([0.209, 0.950, 0.209, 1.0], [0.209, 0.950, 0.209, 1.0])),
        ("tone_gen_wheel_5", fill([0.209, 0.950, 0.580, 1.0], [0.209, 0.950, 0.580, 1.0])),
        ("tone_gen_wheel_6", fill([0.209, 0.950, 0.950, 1.0], [0.209, 0.950, 0.950, 1.0])),
        ("tone_gen_wheel_7", fill([0.209, 0.580, 0.950, 1.0], [0.209, 0.580, 0.950, 1.0])),
        ("tone_gen_wheel_8", fill([0.209, 0.209, 0.950, 1.0], [0.209, 0.209, 0.950, 1.0])),
        ("tone_gen_wheel_9", fill([0.580, 0.209, 0.950, 1.0], [0.580, 0.209, 0.950, 1.0])),
        ("tone_gen_wheel_10", fill([0.950, 0.209, 0.950, 1.0], [0.950, 0.209, 0.950, 1.0])),
        ("tone_gen_wheel_11", fill([0.950, 0.209, 0.580, 1.0], [0.950, 0.209, 0.580, 1.0])),
    ] {
        w.define_mut_var::<Fill>(name, val);
    }

    // ---- Integer const tokens (weights and counts) ----
    for (name, val) in [
        ("weight_row", 500_i32),
        ("weight_tree", 450_i32),
        ("weight_tree_on", 540_i32),
        ("weight_label", 600_i32),
        ("weight_learn_display", 620_i32),
        ("tree_guides", 6_i32),
        ("chat_mention_cols_n", 64_i32),
    ] {
        w.define_const::<i32>(name, val);
    }

    // ---- Derived f32 constants ----
    let tree_omega: f32 = 64.0;
    let tree_zeta: f32 = 1.0;
    let menu_item_h: f32 = 26.0;
    let menu_gutter_l: f32 = 6.0;
    let menu_check: f32 = 11.0;
    let menu_gutter_gap: f32 = 5.0;
    let menu_label_x: f32 = menu_gutter_l + menu_check + menu_gutter_gap;
    let chat_gap_block: f32 = 10.0;
    let size_chat: f32 = 14.0;
    let chat_measure: f32 = 52.0;
    let chat_w: f32 = size_chat * chat_measure;
    let chat_list_mark_w: f32 = 18.0;
    let chat_item_gap: f32 = 3.0;
    let chat_foot_pad_t: f32 = 8.0;
    let chat_foot_pad_b: f32 = 16.0;
    let chat_composer_pad_t: f32 = 14.0;
    let chat_composer_pad_b: f32 = 8.0;
    let chat_composer_gap: f32 = 10.0;
    let chat_send: f32 = 28.0;
    let line_chat_pick_detail: f32 = 15.0;
    let chat_pick_detail_t: f32 = 3.0;
    let chat_pick_detail_b: f32 = 4.0;
    let chat_pick_detail_h: f32 = chat_pick_detail_t + 2.0 * line_chat_pick_detail + chat_pick_detail_b;
    let chat_input_keep: f32 =
        chat_foot_pad_t + chat_foot_pad_b + chat_composer_pad_t + chat_composer_pad_b + chat_composer_gap + chat_send;
    let chat_line_pad: f32 = 4.0;
    let chat_line_inset: f32 = 22.0;
    let chat_view_code: f32 = 20.0;

    // ---- Float const tokens (`export const *`) ----
    for (name, val) in [
        // Type
        ("size_caption", 11.0_f32),
        ("size_body", 13.0),
        ("size_chrome", 11.5),
        ("line_chrome", 14.0),
        ("size_row", 13.0),
        ("size_run", 12.0),
        ("size_label", 11.0),
        ("size_code", 11.5),
        // Archive & tree metrics
        ("row_h", 30.0),
        ("indent_step", 12.0),
        ("icon_box", 16.0),
        ("chevron_box", 12.0),
        ("disclose_w", 18.0),
        ("tree_row_h", 30.0),
        ("tree_run_h", 22.0),
        ("tree_gutter", 12.0),
        ("tree_icon", 16.0),
        ("tree_under_dot", 8.0),
        ("tree_under_gap", 3.0),
        ("tree_chevron", 9.0),
        ("tree_kind", 12.0),
        ("tree_kind_gap", 6.0),
        ("tree_trail_max", 84.0),
        ("tree_effort_w", 30.0),
        ("tree_guide_w", 1.0),
        ("tree_mark", 11.0),
        ("tree_pad", 2.0),
        ("tree_pad_r", 8.0),
        ("tree_gap", 6.0),
        ("line_row", 16.0),
        ("pill_inset", 2.0),
        ("radius_row", 8.0),
        // Work bar, block, shimmer
        ("work_bar_h", 2.0),
        ("work_bar_share", 0.28),
        ("work_bar_period", 1.6),
        ("block_size", 24.0),
        ("block_turn", 0.32),
        ("sheen_think_period", 2.6),
        ("sheen_think_rest", 1.1),
        ("sheen_think_band", 36.0),
        ("sheen_think_strength", 0.7),
        ("sheen_think_ease", 0.6),
        ("sheen_still", 0.35),
        // Sidebar margins & badges
        ("group_h", 28.0),
        ("side_inset", 8.0),
        ("label_inset", 16.0),
        ("row_gap", 8.0),
        ("row_pad", 8.0),
        ("dot_size", 6.0),
        ("dot_radius", 3.0),
        ("badge_h", 15.0),
        ("badge_radius", 4.0),
        ("badge_pad", 5.0),
        ("size_badge", 10.0),
        ("line_badge", 12.0),
        // Springs & tree motion
        ("breath_omega", 3.2),
        ("breath_zeta", 1.0),
        ("breath_floor", 0.3),
        ("sidebar_omega", 60.0),
        ("sidebar_zeta", 1.0),
        ("tree_omega", tree_omega),
        ("tree_zeta", tree_zeta),
        ("turn_omega", tree_omega),
        ("turn_zeta", tree_zeta),
        ("pill_omega", tree_omega),
        ("pill_zeta", tree_zeta),
        ("tree_fold_omega", tree_omega),
        ("tree_fold_zeta", tree_zeta),
        ("tree_glide_omega", tree_omega),
        ("tree_glide_zeta", tree_zeta),
        ("tree_fold_lead", 0.45),
        ("tree_fold_rise", 4.0),
        ("pill_jump_rows", 8.0),
        ("tree_reveal_margin", 8.0),
        ("tree_fade_len", 22.0),
        // Sidebar drag
        ("side_min", 180.0),
        ("side_max", 300.0),
        ("side_latch", 8.0),
        ("side_give", 24.0),
        ("side_soft", 48.0),
        ("side_rearm", 8.0),
        ("side_grab", 5.0),
        ("side_reach", 10.0),
        ("side_keep", 320.0),
        ("window_back_omega", 44.0),
        ("window_back_zeta", 1.0),
        // Overlay scrollers
        ("scroller_thin", 6.0),
        ("scroller_wide", 10.0),
        ("scroller_inset", 2.0),
        ("scroller_min", 24.0),
        ("scroller_grab", 16.0),
        ("scroller_hold", 0.7),
        ("scroller_keep", 24.0),
        ("scroller_show_omega", 40.0),
        ("scroller_show_zeta", 1.0),
        ("scroller_hide_omega", 13.0),
        ("scroller_hide_zeta", 1.0),
        ("scroller_wide_omega", 32.0),
        ("scroller_wide_zeta", 1.0),
        ("scroller_page_omega", 44.0),
        ("scroller_page_zeta", 1.0),
        // Traffic lights & generic springs
        ("lights_omega", 48.0),
        ("lights_zeta", 1.0),
        ("spring_transition_omega", 56.0),
        ("spring_transition_zeta", 1.0),
        ("spring_matched_omega", 64.0),
        ("spring_matched_zeta", 1.0),
        ("spring_layout_omega", 56.0),
        ("spring_layout_zeta", 1.0),
        ("spring_pose_omega", 56.0),
        ("spring_pose_zeta", 1.0),
        // Archive & buttons
        ("size_title", 15.0),
        ("field_h", 32.0),
        ("button_h", 30.0),
        ("button_pad", 14.0),
        ("chip_h", 26.0),
        ("chip_radius", 13.0),
        ("section_h", 30.0),
        ("arch_took_w", 56.0),
        ("arch_time_w", 84.0),
        ("tree_linger_s", 5.0),
        ("archive_after_s", 600.0),
        ("archive_done_after_s", 3600.0),
        // Overlays & menus
        ("overlay_radius", 14.0),
        ("overlay_pad", 8.0),
        ("menu_radius", 10.0),
        ("menu_pad", 5.0),
        ("menu_gap", 6.0),
        ("menu_min_w", 120.0),
        ("menu_max_w", 380.0),
        ("menu_lift_blur", 18.0),
        ("menu_lift_alpha", 0.28),
        ("menu_lift_dy", 6.0),
        ("menu_item_h", menu_item_h),
        ("menu_item_radius", 6.0),
        ("menu_item_pad_r", 10.0),
        ("menu_gutter_l", menu_gutter_l),
        ("menu_check", menu_check),
        ("menu_gutter_gap", menu_gutter_gap),
        ("menu_label_x", menu_label_x),
        ("menu_trail_gap", 20.0),
        ("menu_head_h", 20.0),
        ("menu_sep_pad", 5.0),
        ("menu_meta_gap", 5.0),
        ("size_menu_meta", 12.0),
        // Level slider
        ("level_groove_h", 4.0),
        ("level_groove_radius", 2.0),
        ("level_knob", 14.0),
        ("level_tick", 3.0),
        ("level_gap", 5.0),
        ("level_head_h", 18.0),
        ("size_level_head", 12.0),
        ("size_level_scale", 10.5),
        ("line_level_scale", 13.0),
        ("level_omega", 52.0),
        ("level_zeta", 0.9),
        // Search menu, palette, picker, keycap
        ("menu_mark", 13.0),
        ("menu_caret_w", 1.5),
        ("size_menu", 13.0),
        ("line_menu", 16.0),
        ("size_menu_head", 11.0),
        ("palette_w", 640.0),
        ("palette_top", 96.0),
        ("palette_query_h", 48.0),
        ("palette_row_h", 36.0),
        ("picker_w", 300.0),
        ("picker_rise", 80.0),
        ("picker_head_h", 24.0),
        ("picker_row_h", 34.0),
        ("picker_mark", 18.0),
        ("keycap_min", 18.0),
        ("keycap_h", 18.0),
        ("keycap_pad", 5.0),
        ("keycap_radius", 4.0),
        ("size_keycap", 11.0),
        ("line_keycap", 13.0),
        // Controls, bubbles, icon button press, model icons
        ("radius_control", 8.0),
        ("radius_card", 12.0),
        ("radius_bubble", 8.0),
        ("bubble_max_w", 480.0),
        ("icon_press_scale", 0.92),
        ("icon_press_dim", 0.7),
        ("spring_press_omega", 38.0),
        ("spring_press_zeta", 0.62),
        ("model_icon_size", 14.0),
        ("model_icon_stroke", 1.25),
        // Stats
        ("size_stats", 11.0),
        ("line_stats", 14.0),
        ("radius_stats", 6.0),
        // Selection, copy flash, caret, strike, math, textarea, table
        ("plate_selection_radius", 4.0),
        ("plate_selection_n", 2.0),
        ("copy_secs", 0.16),
        ("copy_rise", 0.18),
        ("copy_grow", 0.025),
        ("copy_sweep", 0.28),
        ("copy_band", 30.0),
        ("copy_tilt", 0.6),
        ("copy_ink", 0.6),
        ("copy_add_dark", 1.0),
        ("copy_add_light", 0.0),
        ("caret_w", 1.5),
        ("caret_h", 1.25),
        ("caret_radius", 0.75),
        ("caret_glide", 0.0),
        ("caret_hold", 0.5),
        ("caret_blink", 1.06),
        ("caret_fade", 0.09),
        ("strike_w", 1.0),
        ("strike_rise_em", 0.27),
        ("strike_alpha", 0.7),
        ("math_inline_scale", 1.1),
        ("math_display_scale", 1.25),
        ("math_inline_pad", 2.0),
        ("math_display_pad", 10.0),
        ("math_stroke_em", 0.0375),
        ("textarea_max_h", 132.0),
        ("textarea_grow_share", 0.85),
        ("textarea_caret_margin", 6.0),
        ("textarea_glide_omega", 48.0),
        ("textarea_glide_zeta", 1.0),
        ("textarea_hint_inset", 4.0),
        ("table_row", 24.0),
        ("table_gap", 14.0),
        ("table_pad", 6.0),
        ("size_table", 12.5),
        ("result_snippet_h", 36.0),
        // Chat pane
        ("chat_pad", 24.0),
        ("chat_fade_len", 12.0),
        ("chat_follow_omega", 40.0),
        ("chat_follow_zeta", 1.0),
        ("chat_follow_far", 2000.0),
        ("chat_glyph_dur", 0.18),
        ("chat_glyph_rise", 2.0),
        ("chat_pace_lag", 0.25),
        ("chat_pace_min", 30.0),
        ("chat_pace_max", 1400.0),
        ("chat_pace_most", 2.0),
        ("chat_gap_block", chat_gap_block),
        ("chat_gap_turn", 32.0),
        ("chat_gap_reply", 16.0),
        ("chat_block_half", chat_gap_block / 2.0),
        ("chat_bubble_pad_x", 14.0),
        ("chat_bubble_pad_y", 8.0),
        ("line_chat_bubble", 20.0),
        ("chat_bubble_lead", 48.0),
        ("size_chat", size_chat),
        ("line_chat", 21.0),
        ("chat_measure", chat_measure),
        ("chat_w", chat_w),
        ("size_chat_h1", 21.0),
        ("line_chat_h1", 27.0),
        ("chat_h1_above", 20.0),
        ("chat_h1_below", 4.0),
        ("size_chat_h2", 18.0),
        ("line_chat_h2", 24.0),
        ("chat_h2_above", 16.0),
        ("chat_h2_below", 2.0),
        ("size_chat_h3", 15.5),
        ("line_chat_h3", 22.0),
        ("chat_h3_above", 12.0),
        ("chat_h3_below", 0.0),
        ("chat_list_mark_w", chat_list_mark_w),
        ("chat_list_inset", 2.0),
        ("chat_list_nest_w", chat_list_mark_w),
        ("chat_item_gap", chat_item_gap),
        ("chat_item_half", chat_item_gap / 2.0),
        ("size_chat_bullet", 10.0),
        ("line_chat_code", 17.0),
        ("chat_bubble_radius", 18.0),
        ("chat_bubble_max_w", chat_w * 0.8),
        ("chat_foot_pad_t", chat_foot_pad_t),
        ("chat_foot_pad_b", chat_foot_pad_b),
        ("chat_composer_radius", 18.0),
        ("chat_activity_h", 22.0),
        ("chat_activity_gap", 6.0),
        ("chat_activity_radius", 7.0),
        ("chat_activity_pad", 8.0),
        ("chat_activity_icon", 11.0),
        ("chat_activity_icon_gap", 5.0),
        ("chat_activity_max_w", 260.0),
        ("chat_activity_below", 8.0),
        ("chat_activity_pop_w", 300.0),
        ("chat_activity_pop_pad", 12.0),
        ("chat_activity_pop_gap", 4.0),
        ("chat_activity_pop_item", 64.0),
        ("chat_queued_gap", 6.0),
        ("chat_queued_fade", 0.35),
        ("chat_turn_steps", 22.0),
        ("chat_turn_steps_icon", 13.0),
        ("chat_turn_steps_gap", 4.0),
        ("chat_attach_h", 64.0),
        ("chat_attach_max_w", 160.0),
        ("chat_attach_gap", 8.0),
        ("chat_attach_radius", 8.0),
        ("chat_attach_remove", 18.0),
        ("chat_attach_icon", 10.0),
        ("chat_attach_inset", 4.0),
        ("chat_sent_h", 120.0),
        ("chat_composer_pad", 8.0),
        ("chat_composer_pad_t", chat_composer_pad_t),
        ("chat_composer_pad_b", chat_composer_pad_b),
        ("chat_composer_text_inset", 8.0),
        ("chat_composer_gap", chat_composer_gap),
        ("chat_attach_below", chat_composer_gap),
        ("chat_aside_gap", 8.0),
        ("chat_aside_radius", 14.0),
        ("chat_aside_pad_x", 14.0),
        ("chat_aside_pad_t", 6.0),
        ("chat_aside_pad_b", 10.0),
        ("chat_aside_head_gap", 2.0),
        ("chat_aside_close", 20.0),
        ("chat_aside_icon", 10.0),
        ("size_chat_status", 12.0),
        ("line_chat_status", 15.0),
        ("chat_status_t", 4.0),
        ("chat_bar_h", 24.0),
        ("chat_send", chat_send),
        ("chat_send_icon", 14.0),
        ("chat_send_stroke", 1.6),
        ("chat_send_stop", 10.0),
        ("chat_bar_trail", 8.0),
        ("chat_bar_gap", 2.0),
        ("chat_plan_lead", 4.0),
        ("chat_plan_trail", 2.0),
        ("chat_plan_gap", 5.0),
        ("chat_plan_meter_w", 18.0),
        ("chat_plan_meter_h", 3.0),
        ("chat_plan_meter_radius", 1.5),
        ("chat_pick_h", 22.0),
        ("chat_pick_pad_x", 6.0),
        ("chat_pick_radius", 7.0),
        ("chat_pick_gap", 3.0),
        ("chat_pick_chevron", 7.0),
        ("chat_ring", 12.0),
        ("chat_ring_stroke", 1.4),
        ("chat_working", 13.0),
        ("chat_working_stroke", 1.1),
        ("chat_working_breath", 0.45),
        ("chat_effort_lead", 5.0),
        ("chat_effort_h", 8.0),
        ("chat_effort_bar_w", 2.0),
        ("chat_effort_gap", 1.5),
        ("chat_effort_bar_radius", 1.0),
        ("chat_effort_floor", 0.3),
        ("chat_pick_menu_w", 252.0),
        ("chat_mention_w", 340.0),
        ("chat_mention_icon", 16.0),
        ("chat_mention_preview_w", 380.0),
        ("chat_mention_preview_h", 8.0 * menu_item_h),
        ("chat_mention_preview_pad", 10.0),
        ("size_chat_pick_detail", 11.5),
        ("line_chat_pick_detail", line_chat_pick_detail),
        ("chat_pick_detail_t", chat_pick_detail_t),
        ("chat_pick_detail_b", chat_pick_detail_b),
        ("chat_pick_detail_h", chat_pick_detail_h),
        ("chat_pick_level_t", 2.0),
        ("chat_pick_level_b", 4.0),
        ("chat_pick_swipe_step", 22.0),
        ("chat_pick_commit_secs", 0.35),
        ("chat_pick_word_secs", 1.2),
        ("chat_input_keep", chat_input_keep),
        // Context popover
        ("chat_ctx_w", 296.0),
        ("chat_ctx_pad", 10.0),
        ("chat_ctx_gap", 0.0),
        ("chat_ctx_pie", 112.0),
        ("chat_ctx_dim", 0.6),
        ("size_ctx_pct", 20.0),
        ("line_ctx_pct", 24.0),
        ("chat_ctx_bar_pad", 7.0),
        ("chat_ctx_row_h", 20.0),
        ("chat_ctx_dot", 7.0),
        ("chat_ctx_dot_gap", 7.0),
        ("chat_ctx_share_w", 36.0),
        ("chat_ctx_foot_pad", 7.0),
        ("chat_ctx_foot_gap", 2.0),
        ("chat_row_estimate", 44.0),
        // Chat lines & steps
        ("chat_tool_h", 24.0),
        ("chat_line_pad", chat_line_pad),
        ("chat_line_chevron", 10.0),
        ("chat_line_status", 12.0),
        ("chat_think_stroke", 1.2),
        ("chat_guide_x", 8.0),
        ("chat_guide_w", 1.0),
        ("chat_line_inset", chat_line_inset),
        ("chat_nest", chat_line_inset - chat_line_pad),
        ("chat_line_word_gap", 5.0),
        ("chat_tally_gap", 3.0),
        ("chat_tally_between", 10.0),
        ("chat_line_icon", 14.0),
        ("chat_view_code", chat_view_code),
        ("chat_view_code_hang", chat_view_code + 2.0),
        ("chat_code_radius", 5.0),
        // Inline peek
        ("inline_peek_dwell_s", 0.35),
        ("inline_peek_w", 360.0),
        ("chat_ref_w", 520.0),
        ("inline_peek_pad", 12.0),
        ("inline_peek_gap", 6.0),
        ("inline_peek_image_h", 160.0),
        ("inline_peek_radius", 8.0),
        ("inline_peek_icon_w", 16.0),
        ("inline_peek_icon_radius", 3.0),
        ("inline_peek_page_h", 240.0),
        ("inline_peek_badge_pad", 6.0),
        ("inline_peek_lines_n", 8.0),
        ("inline_peek_mark_w", 12.0),
        ("inline_peek_check_h", 22.0),
        ("inline_peek_check_gap", 6.0),
        ("inline_peek_check_pad", 4.0),
        ("inline_peek_check_radius", 5.0),
        ("inline_peek_entries_n", 12.0),
        ("inline_peek_entry_icon_w", 14.0),
        ("inline_peek_entry_gap", 2.0),
        ("line_peek_entry", 18.0),
        ("size_peek_title", 14.0),
        ("line_peek_title", 19.0),
        ("size_peek_body", 12.5),
        ("line_peek_body", 17.5),
        ("size_peek_meta", 11.5),
        ("line_peek_meta", 15.0),
        // GenUI
        ("gen_gap", 8.0),
        ("size_gen_stat", 22.0),
        ("line_gen_stat", 28.0),
        ("gen_control_h", 28.0),
        ("gen_switch_w", 30.0),
        ("gen_switch_h", 18.0),
        ("gen_switch_knob", 14.0),
        ("gen_box", 16.0),
        ("gen_dot", 6.0),
        ("gen_rail", 4.0),
        ("gen_slider_knob", 16.0),
        ("gen_field_w", 320.0),
        ("gen_option_h", 26.0),
        ("size_gen_control", 13.0),
        ("gen_inert_fade", 0.55),
        // Library (Cmd-O)
        ("library_w", 820.0),
        ("library_list_w", 348.0),
        ("library_body_h", 416.0),
        ("library_query_h", 52.0),
        ("library_footer_h", 32.0),
        ("library_row_h", 50.0),
        ("library_row_pad", 12.0),
        ("library_row_gap", 4.0),
        ("library_pad", 8.0),
        ("library_preview_pad", 22.0),
        ("library_preview_gap", 12.0),
        // GenUI tier 3
        ("size_gen_small", 12.0),
        ("gen_float_w", 280.0),
        ("gen_menu_w", 160.0),
        ("gen_dialog_w", 380.0),
        ("gen_toast_w", 420.0),
        ("gen_float_gap", 6.0),
        ("gen_split_h", 240.0),
        ("gen_split_hit", 13.0),
        ("gen_tab_h", 30.0),
        ("gen_chip_h", 28.0),
        ("gen_file_h", 24.0),
        ("gen_icon", 18.0),
        ("gen_image_h", 360.0),
        ("size_gen_title", 15.0),
        ("gen_bone_h", 10.0),
        ("gen_shader_h", 200.0),
        ("radius_gen_media", 8.0),
        ("gen_video_bar_h", 32.0),
        ("gen_video_bar_pad", 8.0),
        ("gen_video_rail", 3.0),
        ("gen_video_knob", 12.0),
        ("radius_gen_video_bar", 8.0),
        // Kip chrome sizes
        ("kip_empty", 72.0),
        ("kip_archive", 44.0),
        // GenUI new elements (lane E)
        ("gen_file_row_h", 32.0),
        ("gen_file_pad", 8.0),
        ("gen_file_gap", 8.0),
        ("gen_file_icon", 16.0),
        ("gen_file_radius", 8.0),
        ("line_gen_file", 22.0),
        ("line_gen_meta", 16.0),
        ("gen_cell_gap", 6.0),
        ("gen_cell_head_gap", 8.0),
        ("gen_swatch", 22.0),
        ("gen_swatch_radius", 11.0),
        ("gen_swatch_ring", 30.0),
        ("gen_swatch_ring_radius", 15.0),
        ("gen_swatch_ring_border", 2.0),
        ("gen_swatch_gap", 2.0),
        ("gen_swatch_hover_pad", -1.0),
        ("gen_swatch_hover_radius", 14.0),
        ("gen_swatch_custom", 10.0),
        ("gen_swatch_custom_radius", 5.0),
        ("gen_drop_radius", 10.0),
        ("gen_drop_pad", 16.0),
        ("gen_drop_gap", 8.0),
        ("gen_drop_min_h", 96.0),
        ("gen_drop_hot_border", 1.5),
        // GenUI motion & universal props
        ("gen_glide_omega", 18.0),
        ("gen_glide_zeta", 1.0),
        ("gen_sweep_period", 1.4),
        ("gen_sweep_share", 0.34),
        ("gen_sweep_low", 0.25),
        ("gen_pending_delay", 0.15),
        ("gen_pending_omega", 14.0),
        ("gen_pending_zeta", 1.0),
        ("gen_match_radius", 3.0),
        ("gen_settle_rate", 6.6),
        ("gen_settle_zeta", 1.0),
        ("gen_drag_slop", 3.0),
        ("gen_shape_omega", 22.0),
        ("gen_shape_zeta", 1.0),
        // Embedded browser & maps
        ("gen_browser_aspect", 1.6),
        ("gen_browser_load", 2.0),
        ("gen_map_aspect", 1.6667),
        ("web_pane_w", 520.0),
        ("web_pane_min", 320.0),
        ("web_pane_max", 1200.0),
        ("web_grab", 5.0),
        ("web_keep", 360.0),
        ("web_toolbar_h", 40.0),
        ("web_url_h", 26.0),
        ("web_menu_w", 240.0),
        ("web_popup_w", 360.0),
        ("web_popup_h", 480.0),
        // Hover help
        ("tooltip_max_w", 340.0),
        ("tooltip_pad_x", 12.0),
        ("tooltip_pad_y", 10.0),
        ("tooltip_gap", 4.0),
        ("tooltip_offset", 14.0),
        // Native questions
        ("question_gap", 16.0),
        ("question_heading_gap", 6.0),
        ("question_option_gap", 4.0),
        ("question_option_pad", 12.0),
        ("question_option_min_h", 52.0),
        ("question_options_max_h", 320.0),
        ("question_radius", 8.0),
        ("question_border", 1.0),
        ("question_title_size", 19.0),
        ("question_title_line", 26.0),
        ("question_label_size", 14.0),
        ("question_label_line", 20.0),
        ("question_detail_size", 12.0),
        ("question_detail_line", 18.0),
        ("question_eyebrow_size", 11.0),
        ("question_eyebrow_line", 16.0),
        ("question_field_h", 42.0),
        ("question_submit_h", 36.0),
        ("question_submit_min_w", 112.0),
        ("question_action_gap", 10.0),
        ("question_receipt_gap", 4.0),
        ("question_max_w", 660.0),
        // Learn
        ("learn_w", 600.0),
        ("learn_pad", 32.0),
        ("learn_top", 0.16),
        ("size_learn_display", 28.0),
        ("line_learn_display", 34.0),
        ("size_learn_title", 22.0),
        ("line_learn_title", 28.0),
        ("size_learn", 16.0),
        ("line_learn", 25.0),
        ("size_learn_small", 13.0),
        ("line_learn_small", 18.0),
        ("learn_radius", 14.0),
        ("learn_gap", 12.0),
        ("learn_section", 28.0),
        ("learn_field_h", 52.0),
        ("learn_option_h", 46.0),
        ("learn_option_pad", 16.0),
        ("learn_key", 22.0),
        ("learn_bar_h", 6.0),
        ("learn_bar_radius", 3.0),
        ("learn_head_h", 44.0),
        ("learn_button_h", 40.0),
        ("learn_button_pad", 22.0),
        ("learn_course_pad", 18.0),
        ("learn_meter_h", 4.0),
        ("learn_code_pad", 14.0),
        ("learn_disc", 26.0),
        ("learn_lesson_h", 40.0),
    ] {
        w.define_const::<f32>(name, val);
    }

    // ---- Root look prefabs (`Strong`, `Ink`, `Muted`, `Faint`, `Accent`, `Wash`, `Plate`) ----
    let _ = w.prefab("Strong");
    bind_fill(w, "Strong", "tone_ink_strong");

    let _ = w.prefab("Ink");
    bind_fill(w, "Ink", "tone_ink");

    let _ = w.prefab("Muted");
    bind_fill(w, "Muted", "tone_ink_muted");

    let _ = w.prefab("Faint");
    bind_fill(w, "Faint", "tone_ink_faint");

    let _ = w.prefab("Accent");
    bind_fill(w, "Accent", "tone_accent");

    let _ = w.prefab("Wash");
    bind_fill(w, "Wash", "tone_wash");

    let radius_card = tok(w, "radius_card");
    w.prefab("Plate").set(Shape { radius: radius_card, n: 4.0, border: 1.0, feather: 0.0 });
    bind_fill(w, "Plate", "tone_card");
    bind_edge(w, "Plate", "tone_line");

    // Keep `ui::selection` synced if `tone_text_selection` changes after prims build.
    w.on_var_changed("tone_text_selection", |w| {
        if let Some(e) = w.try_lookup("ui::selection") {
            e.set(tone(w, "tone_text_selection"));
        }
    });

    // ---- Syntax highlighting (`code_ink.*`) ----
    let code_ink = w.entity_named("code_ink").add(flecs::OrderedChildren::ID);
    for (name, f) in [
        ("keyword", fill([0.812, 0.557, 0.427, 1.0], [0.0, 0.2, 0.702, 1.0])),
        ("function", fill([0.337, 0.659, 0.961, 1.0], [0.0, 0.384, 0.478, 1.0])),
        ("type", fill([0.737, 0.745, 0.769, 1.0], [0.0, 0.0, 0.0, 1.0])),
        ("constructor", fill([0.337, 0.659, 0.961, 1.0], [0.0, 0.384, 0.478, 1.0])),
        ("attribute", fill([0.702, 0.682, 0.376, 1.0], [0.62, 0.533, 0.051, 1.0])),
        ("string", fill([0.416, 0.671, 0.451, 1.0], [0.024, 0.49, 0.09, 1.0])),
        ("escape", fill([0.812, 0.557, 0.427, 1.0], [0.0, 0.216, 0.651, 1.0])),
        ("number", fill([0.165, 0.675, 0.722, 1.0], [0.09, 0.314, 0.922, 1.0])),
        ("constant", fill([0.78, 0.49, 0.733, 1.0], [0.529, 0.063, 0.58, 1.0])),
        ("property", fill([0.78, 0.49, 0.733, 1.0], [0.529, 0.063, 0.58, 1.0])),
        ("label", fill([0.737, 0.745, 0.769, 1.0], [0.0, 0.0, 0.0, 1.0])),
        ("operator", fill([0.737, 0.745, 0.769, 1.0], [0.0, 0.0, 0.0, 1.0])),
        ("comment", fill([0.478, 0.494, 0.522, 1.0], [0.549, 0.549, 0.549, 1.0])),
    ] {
        code_ink.child(name).set(f);
    }
    code_ink
        .child("variable")
        .child("builtin")
        .set(fill([0.812, 0.557, 0.427, 1.0], [0.0, 0.2, 0.702, 1.0]));
}

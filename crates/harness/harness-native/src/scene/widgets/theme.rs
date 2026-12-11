//! `hn::Theme` role table: tones, metrics, springs, and feel parameters (ported from `scene/widgets/theme.flecs`).

use crate::look::{FoldIn, MentionLook, PaneDrag, PickFeel, SideDrag};
use harness_native_flecs::prelude::*;
use harness_native_ui_layout_api::{Padding, Size, Sizing};
use harness_native_ui_look_api::Fill;
use harness_native_ui_motion_api::{Motion, Pace};
use harness_native_ui_timeline_api::{Ease, GlyphsArrive};

fn bind_role_fill(w: WorldRef<'_>, theme: EntityView<'_>, role: &'static str, token: &'static str) {
    theme.child(role).set(w.var::<Fill>(token));
    let path = format!("hn::Theme::{role}");
    w.on_var_changed(token, move |w| {
        if let Some(e) = w.try_lookup(&path) {
            e.set(w.var::<Fill>(token));
        }
    });
}

fn fixed_w(theme: EntityView<'_>, name: &str, v: f32) {
    theme.child(name).set(Size { w: Sizing::fixed(v), h: Sizing::fixed(1.0) });
}

pub fn build(w: WorldRef<'_>) {
    let theme = w.prefab("hn::Theme");

    // Colour roles (bound live to their `export mut` tone tokens).
    for (role, token) in [
        ("ground", "tone_ground"),
        ("sidebar", "tone_sidebar"),
        ("card", "tone_card"),
        ("raised", "tone_raised"),
        ("well", "tone_well"),
        ("term_ground", "tone_term_ground"),
        ("line", "tone_line"),
        ("line_strong", "tone_line_strong"),
        ("ink_strong", "tone_ink_strong"),
        ("ink", "tone_ink"),
        ("ink_muted", "tone_ink_muted"),
        ("ink_faint", "tone_ink_faint"),
        ("hover", "tone_hover"),
        ("wash", "tone_wash"),
        ("selection", "tone_selection"),
        ("selection_focus", "tone_selection_focus"),
        ("press", "tone_press"),
        ("scrim", "tone_scrim"),
        ("clear", "tone_clear"),
        ("text_selection", "tone_text_selection"),
        ("copy_sheen", "tone_copy_sheen"),
        ("sheen", "tone_sheen"),
        ("accent", "tone_accent"),
        ("accent_wash", "tone_accent_wash"),
        ("on_accent", "tone_on_accent"),
        ("aside", "tone_aside"),
        ("aside_line", "tone_aside_line"),
        ("link", "tone_link"),
        ("code_ink", "tone_code_ink"),
        ("success", "tone_success"),
        ("warning", "tone_warning"),
        ("error", "tone_error"),
        ("success_wash", "tone_success_wash"),
        ("warning_wash", "tone_warning_wash"),
        ("error_wash", "tone_error_wash"),
        ("kind_claude", "tone_kind_claude"),
        ("kind_codex", "tone_kind_codex"),
        ("kind_cursor", "tone_kind_cursor"),
        ("kind_shell", "tone_ink_muted"),
    ] {
        bind_role_fill(w, theme, role, token);
    }

    // Scalar metrics encoded as Size.
    fixed_w(theme, "archive_after", w.var::<f32>("archive_after_s"));
    fixed_w(theme, "chat_working_breath_at", w.var::<f32>("chat_working_breath"));
    theme.child("work_bar").set(Size {
        w: Sizing::fixed(w.var::<f32>("work_bar_share")),
        h: Sizing::fixed(w.var::<f32>("work_bar_period")),
    });
    fixed_w(theme, "chat_activity_air", w.var::<f32>("chat_activity_below"));
    fixed_w(theme, "tree_linger_for", w.var::<f32>("tree_linger_s"));
    fixed_w(theme, "archive_done_after", w.var::<f32>("archive_done_after_s"));
    fixed_w(theme, "indent", w.var::<f32>("indent_step"));
    fixed_w(theme, "row_inset", w.var::<f32>("row_pad"));
    fixed_w(theme, "disclose", w.var::<f32>("disclose_w"));

    let badge_pad = w.var::<f32>("badge_pad");
    theme.child("badge_on").set(Padding { l: badge_pad, r: badge_pad, t: 0.0, b: 0.0 });

    // Springs (note: `sidebar` also holds `Fill` from above).
    theme.child("breath").set(Motion { omega: w.var::<f32>("breath_omega"), zeta: w.var::<f32>("breath_zeta") });
    theme.child("turn").set(Motion { omega: w.var::<f32>("turn_omega"), zeta: w.var::<f32>("turn_zeta") });
    theme.child("sidebar").set(Motion { omega: w.var::<f32>("sidebar_omega"), zeta: w.var::<f32>("sidebar_zeta") });
    theme.child("lights").set(Motion { omega: w.var::<f32>("lights_omega"), zeta: w.var::<f32>("lights_zeta") });

    fixed_w(theme, "chat_list_nest", w.var::<f32>("chat_list_nest_w"));
    fixed_w(theme, "chat_attach_tall", w.var::<f32>("chat_attach_h"));
    fixed_w(theme, "chat_attach_wide", w.var::<f32>("chat_attach_max_w"));
    fixed_w(theme, "chat_sent_tall", w.var::<f32>("chat_sent_h"));
    fixed_w(theme, "inline_peek_dwell", w.var::<f32>("inline_peek_dwell_s"));
    fixed_w(theme, "inline_peek_lines", w.var::<f32>("inline_peek_lines_n"));
    fixed_w(theme, "inline_peek_entries", w.var::<f32>("inline_peek_entries_n"));

    theme
        .child("chat_stream")
        .set(Motion { omega: w.var::<f32>("chat_follow_omega"), zeta: w.var::<f32>("chat_follow_zeta") })
        .set(Size { w: Sizing::fixed(w.var::<f32>("chat_follow_far")), h: Sizing::fixed(1.0) })
        .set(GlyphsArrive {
            dur: w.var::<f32>("chat_glyph_dur"),
            by: w.var::<f32>("chat_glyph_rise"),
            ease: Ease::Out,
            born: 0.0,
        })
        .set(Pace {
            lag: w.var::<f32>("chat_pace_lag"),
            min: w.var::<f32>("chat_pace_min"),
            max: w.var::<f32>("chat_pace_max"),
            most: w.var::<f32>("chat_pace_most"),
        });

    theme.child("side_drag").set(SideDrag {
        min: w.var::<f32>("side_min"),
        max: w.var::<f32>("side_max"),
        latch: w.var::<f32>("side_latch"),
        give: w.var::<f32>("side_give"),
        soft: w.var::<f32>("side_soft"),
        rearm: w.var::<f32>("side_rearm"),
        grab: w.var::<f32>("side_grab"),
        reach: w.var::<f32>("side_reach"),
        keep: w.var::<f32>("side_keep"),
    });

    theme.child("web_drag").set(PaneDrag {
        min: w.var::<f32>("web_pane_min"),
        max: w.var::<f32>("web_pane_max"),
        grab: w.var::<f32>("web_grab"),
        keep: w.var::<f32>("web_keep"),
    });

    theme.child("window_back").set(Motion {
        omega: w.var::<f32>("window_back_omega"),
        zeta: w.var::<f32>("window_back_zeta"),
    });

    theme.child("chat_pick").set(PickFeel {
        step: w.var::<f32>("chat_pick_swipe_step"),
        commit: w.var::<f32>("chat_pick_commit_secs"),
        word: w.var::<f32>("chat_pick_word_secs"),
    });

    let preview_w = w.var::<f32>("chat_mention_preview_w");
    let preview_h = w.var::<f32>("chat_mention_preview_h");
    let preview_pad = w.var::<f32>("chat_mention_preview_pad");
    let line_peek_meta = w.var::<f32>("line_peek_meta");
    let inline_peek_gap = w.var::<f32>("inline_peek_gap");
    theme.child("chat_mention").set(MentionLook {
        cols: w.var::<i32>("chat_mention_cols_n") as u32,
        line: w.var::<f32>("line_chat_code"),
        entry: w.var::<f32>("line_peek_entry") + w.var::<f32>("inline_peek_entry_gap"),
        image_w: preview_w - 2.0 * preview_pad,
        image_h: preview_h - 2.0 * preview_pad - line_peek_meta - inline_peek_gap,
    });

    theme
        .child("tree_fold")
        .set(Motion { omega: w.var::<f32>("tree_fold_omega"), zeta: w.var::<f32>("tree_fold_zeta") })
        .set(FoldIn { lead: w.var::<f32>("tree_fold_lead"), rise: w.var::<f32>("tree_fold_rise") });

    theme
        .child("tree_scroll")
        .set(Motion { omega: w.var::<f32>("tree_glide_omega"), zeta: w.var::<f32>("tree_glide_zeta") })
        .set(Size { w: Sizing::fixed(w.var::<f32>("tree_reveal_margin")), h: Sizing::fixed(1.0) });
}

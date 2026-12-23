//! Inline components vocabulary (`ui::inline` module, ported from `scene/inline.flecs`).

use super::{fill, shape, var_f32};
use harness_native_flecs::prelude::*;
use harness_native_ui_text_api::InlineRef;

fn inline_glyph(glyph: &str) -> InlineRef {
    InlineRef { glyph: ScriptString::from(glyph), ..InlineRef::default() }
}

pub(crate) fn build(w: WorldRef<'_>) {
    let m = w.module("ui::inline");

    let tone_ink_muted = fill(w, "tone_ink_muted");
    let tone_clear = fill(w, "tone_clear");
    let tone_wash = fill(w, "tone_wash");
    let tone_press = fill(w, "tone_press");
    let tone_ink_faint = fill(w, "tone_ink_faint");
    let tone_gh_ci_success = fill(w, "tone_gh_ci_success");
    let tone_gh_ci_failure = fill(w, "tone_gh_ci_failure");
    let tone_gh_ci_pending = fill(w, "tone_gh_ci_pending");
    let tone_gh_open = fill(w, "tone_gh_open");
    let tone_gh_draft = fill(w, "tone_gh_draft");
    let tone_gh_merged = fill(w, "tone_gh_merged");
    let tone_gh_closed = fill(w, "tone_gh_closed");
    let radius_control = var_f32(w, "radius_control");

    m.child("look")
        .set(tone_ink_muted)
        .set(shape(radius_control, 4.0, 0.0, 0.0));
    m.child("rest").set(tone_clear);
    m.child("meta").set(tone_ink_muted);
    m.child("hover").set(tone_wash);
    m.child("pressed").set(tone_press);
    m.child("underline").set(tone_ink_faint);
    let _live = m.child("live");

    let marks = m.child("marks");
    let success = marks
        .child("success")
        .set(inline_glyph("\u{f444}"))
        .set(tone_gh_ci_success);
    success.child("card").set(inline_glyph("\u{f42e}"));

    let failure = marks
        .child("failure")
        .set(inline_glyph("\u{f444}"))
        .set(tone_gh_ci_failure);
    failure.child("card").set(inline_glyph("\u{f467}"));

    let pending = marks
        .child("pending")
        .set(inline_glyph("\u{f444}"))
        .set(tone_gh_ci_pending);
    pending.child("card").set(inline_glyph("\u{f444}"));

    let path = m.child("Path").set(InlineRef {
        target: ScriptString::from("loc"),
        line: ScriptString::from("line"),
        file_icon: true,
        key: ScriptString::from("path:{loc}"),
        feed: ScriptString::from("fs"),
        ..InlineRef::default()
    });
    path.child("folder")
        .set(InlineRef { file_icon: true, folder: true, ..InlineRef::default() });
    path.child("file")
        .set(InlineRef { file_icon: true, ..InlineRef::default() });
    path.child("unknown")
        .set(InlineRef { file_icon: true, ..InlineRef::default() });

    m.child("Cite").set(InlineRef {
        target: ScriptString::from("loc"),
        line: ScriptString::from("line"),
        file_icon: false,
        plain: true,
        ..InlineRef::default()
    });

    let file_ref = m.child("FileRef").set(InlineRef {
        target: ScriptString::from("path"),
        line: ScriptString::from("line"),
        file_icon: true,
        key: ScriptString::from("path:{path}"),
        feed: ScriptString::from("fs"),
        ..InlineRef::default()
    });
    file_ref
        .child("folder")
        .set(InlineRef { file_icon: true, folder: true, ..InlineRef::default() });
    file_ref
        .child("file")
        .set(InlineRef { file_icon: true, ..InlineRef::default() });
    file_ref
        .child("unknown")
        .set(InlineRef { file_icon: true, ..InlineRef::default() });

    m.child("Symbol").set(InlineRef {
        target: ScriptString::from("loc"),
        line: ScriptString::from("line"),
        file_icon: false,
        glyph: ScriptString::from("\u{ea8c}"),
        ..InlineRef::default()
    });

    let link = m.child("Link").set(InlineRef {
        target: ScriptString::from("href"),
        line: ScriptString::from(""),
        file_icon: false,
        glyph: ScriptString::from("\u{eb01}"),
        url: ScriptString::from("href"),
        key: ScriptString::from("page:{href}"),
        feed: ScriptString::from("page"),
        ..InlineRef::default()
    });
    link.child("unknown")
        .set(inline_glyph("\u{eb01}"))
        .set(tone_ink_muted);

    let pr = m.child("PR").set(InlineRef {
        target: ScriptString::from(""),
        line: ScriptString::from(""),
        file_icon: false,
        glyph: ScriptString::from("\u{f407}"),
        label: ScriptString::from("#{n}"),
        href: ScriptString::from("https://github.com/{repo}/pull/{n}"),
        key: ScriptString::from("pr:{repo}#{n}"),
        feed: ScriptString::from("github.pr"),
        mark: true,
        ..InlineRef::default()
    });
    pr.child("open").set(inline_glyph("\u{f407}")).set(tone_gh_open);
    pr.child("draft").set(inline_glyph("\u{f4dd}")).set(tone_gh_draft);
    pr.child("merged").set(inline_glyph("\u{f419}")).set(tone_gh_merged);
    pr.child("closed").set(inline_glyph("\u{f4dc}")).set(tone_gh_closed);
    pr.child("unknown").set(inline_glyph("\u{f407}")).set(tone_ink_muted);

    let issue = m.child("Issue").set(InlineRef {
        target: ScriptString::from(""),
        line: ScriptString::from(""),
        file_icon: false,
        glyph: ScriptString::from("\u{f41b}"),
        label: ScriptString::from("#{n}"),
        href: ScriptString::from("https://github.com/{repo}/issues/{n}"),
        key: ScriptString::from("issue:{repo}#{n}"),
        feed: ScriptString::from("github.issue"),
        mark: false,
        ..InlineRef::default()
    });
    issue.child("open").set(inline_glyph("\u{f41b}")).set(tone_gh_open);
    issue.child("closed").set(inline_glyph("\u{f41d}")).set(tone_gh_merged);
    issue.child("not_planned").set(inline_glyph("\u{f468}")).set(tone_gh_draft);
    issue.child("unknown").set(inline_glyph("\u{f41b}")).set(tone_ink_muted);

    m.child("unknown").set(InlineRef {
        target: ScriptString::from(""),
        line: ScriptString::from(""),
        file_icon: false,
        glyph: ScriptString::from("\u{ea6c}"),
        ..InlineRef::default()
    });
}

//! Comprehensive unit tests for `blaze-ui`:
//! - Rust -> WGSL & MSL 2.4 shader generation and collision-free WebGPU bindings
//! - CPU software rasterizer validation of our SDF rounded-rect + border + clip math
//! - `IsA` Style Prefab live theme cascade & per-entity local override
//! - Deterministic two-pass flex/stack/scroll/clip layout
//! - Clip-aware hit-testing, ECS interaction tags, sliders, toggles, text input
//! - Binary-tree ECS docking (split, drag-to-dock, maximize, prune)
//! - End-to-end self-hosting `WorkbenchApp` frame rendering & live self-inspection

use core::fmt::Write as _;

use blaze_ecs::IncrementalCount;
use blaze_ecs::guarded::{guard, guard_in};
use blaze_own::{FixedString, String as OwnString, cap::Vec};
use blaze_own::testing::heap;
use gpu::emit::StackWriter;
use gpu::prelude::{Position, Vec2 as GVec2, Vec4 as GVec4, vec2 as gvec2, vec4 as gvec4};

use crate::components::{
    BadgeTone, ComputedRect, Focused, Hovered, Inspects, LabelText, SliderState, TextInputState,
    ToggleState, TreeRowState, WidgetKind,
};
use crate::dock::{DropZone, SplitDir};
use crate::input::{InputEvent, Key, UiEvent};
use crate::shaders::{emit_ui_glyph_msl, emit_ui_glyph_wgsl, emit_ui_sdf_msl, emit_ui_sdf_wgsl};
use crate::style::{LayoutStyle, PaintStyle, Sizing};
use crate::types::{Edges, Rect, ThemeKind};
use crate::ui::UiContext;
use crate::virtual_list::VirtualList;
use crate::workbench::WorkbenchApp;
use crate::UiError;

fn test_alloc() -> blaze_own::Alloc<'static> {
    heap().alloc()
}

#[test]
fn rust_authored_ui_shaders_emit_valid_wgsl_and_msl24() {
    let mut sdf_wgsl = StackWriter::<16384>::new();
    assert!(emit_ui_sdf_wgsl(&mut sdf_wgsl).is_ok());
    let sw = sdf_wgsl.as_str();
    assert!(sw.contains("@group(0) @binding(0) var<uniform> vp: Viewport;"));
    assert!(sw.contains("@group(0) @binding(1) var<storage, read> insts: array<RectInst>;"));
    assert!(sw.contains("@group(0) @binding(2) var<storage, read> clips: array<ClipRect>;"));
    assert!(!sw.contains("_gpu_sizes"));
    assert!(sw.contains("fn sd_round_box("));
    assert!(sw.contains("fn sd_segment("));
    assert!(sw.contains("@vertex"));
    assert!(sw.contains("@fragment"));
    assert!(!sw.contains("meta:"), "WGSL reserves `meta` as a keyword");
    assert!(sw.contains("@interpolate(flat) clip_id: u32,"));

    let mut glyph_wgsl = StackWriter::<16384>::new();
    assert!(emit_ui_glyph_wgsl(&mut glyph_wgsl).is_ok());
    let gw = glyph_wgsl.as_str();
    assert!(!gw.contains("meta:"), "WGSL reserves `meta` as a keyword");
    assert!(gw.contains("@group(0) @binding(0) var<uniform> vp: Viewport;"));
    assert!(gw.contains("@group(0) @binding(1) var<storage, read> glyphs: array<GlyphInst>;"));
    assert!(gw.contains("@group(0) @binding(2) var<storage, read> clips: array<ClipRect>;"));
    assert!(gw.contains("@group(0) @binding(3) var atlas_samp: sampler;"));
    assert!(gw.contains("@group(0) @binding(4) var atlas_tex: texture_2d<f32>;"));
    // Verify textureSample runs BEFORE discard for strict WebGPU uniformity compliance.
    let sample_pos = gw.find("textureSample(atlas_tex, atlas_samp, v.uv)").unwrap_or(usize::MAX);
    let discard_pos = gw.find("discard;").unwrap_or(0);
    assert!(sample_pos < discard_pos, "textureSample must execute before discard in WGSL");

    let mut sdf_msl = StackWriter::<16384>::new();
    assert!(emit_ui_sdf_msl(&mut sdf_msl).is_ok());
    assert!(sdf_msl.as_str().contains("#include <metal_stdlib>"));
    assert!(sdf_msl.as_str().contains("vertex ui_sdf_vs_out ui_sdf_vs("));
    assert!(sdf_msl.as_str().contains("fragment float4 ui_sdf_fs("));

    let mut glyph_msl = StackWriter::<16384>::new();
    assert!(emit_ui_glyph_msl(&mut glyph_msl).is_ok());
    assert!(glyph_msl.as_str().contains("atlas_tex.sample(atlas_samp, v.uv)"));
}

#[test]
fn cpu_software_rasterizer_verifies_sdf_rounded_rect_and_clip_math() {
    fn sd_round_box(p: GVec2, center: GVec2, half_ext: GVec2, r: f32) -> f32 {
        let rc = r.min(half_ext.x.min(half_ext.y));
        let q = gvec2((p.x - center.x).abs() - half_ext.x + rc, (p.y - center.y).abs() - half_ext.y + rc);
        let out = gvec2(q.x.max(0.0), q.y.max(0.0)).length();
        out + q.x.max(q.y).min(0.0) - rc
    }

    let mut fb = [GVec4::splat(0.0); 16 * 16];
    let quad: [GVec2; 6] = [
        gvec2(-1.0, -1.0),
        gvec2(1.0, -1.0),
        gvec2(1.0, 1.0),
        gvec2(-1.0, -1.0),
        gvec2(1.0, 1.0),
        gvec2(-1.0, 1.0),
    ];
    gpu::cpu::rasterize_triangles(
        16,
        16,
        2,
        1,
        &mut fb,
        None,
        |vid, _iid| {
            let k = quad[usize::try_from(vid.get()).unwrap_or(0)];
            (Position(gvec4(k.x, k.y, 0.0, 1.0)), gvec2((k.x + 1.0) * 8.0, (1.0 - k.y) * 8.0))
        },
        |a, b, c, bary| *a * bary.x + *b * bary.y + *c * bary.z,
        |_frag_pos, ctx| {
            let p = *ctx.value();
            // Rounded rect [2,2..14,14] r=3 clipped to left half [0,0..8,16]
            let cd = sd_round_box(p, gvec2(4.0, 8.0), gvec2(4.0, 8.0), 0.0);
            let clip_a = (0.5 - cd).clamp(0.0, 1.0);
            if clip_a <= 0.01 {
                return gpu::cpu::FragOutcome::Discard;
            }
            let d = sd_round_box(p, gvec2(8.0, 8.0), gvec2(6.0, 6.0), 3.0);
            let a = (0.5 - d).clamp(0.0, 1.0) * clip_a;
            if a <= 0.01 {
                return gpu::cpu::FragOutcome::Discard;
            }
            gpu::cpu::FragOutcome::Keep(gvec4(0.88, 0.28, 0.10, a))
        },
    );

    // Interior pixel inside clip (x=5, y=8) is shaded; right-side pixel (x=11, y=8) is clipped!
    assert!(fb[8 * 16 + 5].w > 0.9);
    assert!(fb[8 * 16 + 11].w < 0.01);
}

#[test]
fn isa_style_prefab_cascades_live_and_allows_local_override() -> Result<(), UiError> {
    let alloc = test_alloc();
    with alloc = alloc {
        let mut owner = guard_in(UiContext::new_in(alloc)?, alloc);
        let ui = &mut owner.0;
        let b1 = ui.spawn_button(ui.root, "BtnA", "Save", 1, false)?;
        let b2 = ui.spawn_button(ui.root, "BtnB", "Cancel", 2, false)?;

        // Both buttons inherit Obsidian button style via `IsA(Style::Button)`.
        let s1_dark = ui.world.get_inherited::<PaintStyle>(b1)?.copied().ok_or(UiError::InvalidEntity(b1))?;
        let s2_dark = ui.world.get_inherited::<PaintStyle>(b2)?.copied().ok_or(UiError::InvalidEntity(b2))?;
        assert_eq!(s1_dark.bg, s2_dark.bg);

        // Give `b2` a local radius override; switch theme to Paper -> `b1` updates live, `b2` keeps local.
        let mut custom = s2_dark;
        custom.radius = 15.0;
        ui.world.set_copy(b2, custom)?;

        ui.set_theme(ThemeKind::Paper)?;
        let s1_light = ui.world.get_inherited::<PaintStyle>(b1)?.copied().ok_or(UiError::InvalidEntity(b1))?;
        let s2_light = ui.world.get_inherited::<PaintStyle>(b2)?.copied().ok_or(UiError::InvalidEntity(b2))?;
        assert_ne!(s1_light.bg, s1_dark.bg, "IsA prefab cascade must update b1 live");
        assert_eq!(s2_light.radius, 15.0, "local component override must win over prefab");
    }
    Ok(())
}

#[test]
fn two_pass_layout_flex_clip_and_input_interaction_work_end_to_end() -> Result<(), UiError> {
    let alloc = test_alloc();
    with alloc = alloc {
        let mut owner = guard_in(UiContext::new_in(alloc)?, alloc);
        let ui = &mut owner.0;
        let bar = ui.spawn_toolbar(ui.root, "Bar", 40.0)?;
        let btn = ui.spawn_button(bar, "RunBtn", "Run", 77, true)?;
        let body = ui
            .spawn_container(
                ui.root,
                "Body",
                crate::WidgetKind::Panel,
                LayoutStyle::column().fill().pad(Edges::all(10.0)).gap(8.0).clip(true),
                Some(ui.prefabs.panel),
            )?;
        let tog = ui.spawn_toggle(body, "FlagToggle", "Enable LTO", false, 88)?;
        let sld = ui
            .spawn_slider(body, "ScaleSlider", "Scale", SliderState::new(0.5, 0.0, 1.0, 0.1, 1), 89)?;
        let inp = ui.spawn_text_input(body, "QueryInput", "", "Search...", 90)?;

        ui.render_frame(800.0, 600.0, 2.0, 0.0, None)?;

        let bar_r = ui.world.get::<ComputedRect>(bar)?.ok_or(UiError::InvalidEntity(bar))?;
        let body_r = ui.world.get::<ComputedRect>(body)?.ok_or(UiError::InvalidEntity(body))?;
        assert_eq!(bar_r.rect.h, 40.0);
        assert_eq!(body_r.rect.h, 560.0);
        assert!(body_r.child_clip_id > 0, "clipped panel registers a GPU ClipRect");

        // Hover & click button -> updates `Hovered` tag and emits `UiEvent::Click { action: 77 }`.
        let btn_r = ui.world.get::<ComputedRect>(btn)?.ok_or(UiError::InvalidEntity(btn))?.rect;
        let bc = btn_r.center();
        ui.handle_input(InputEvent::PointerMove { x: bc.x, y: bc.y })?;
        assert!(ui.world.has_tag_typed::<Hovered>(btn)?);
        ui.handle_input(InputEvent::PointerDown { x: bc.x, y: bc.y, button: 0, shift: false })?;
        ui.handle_input(InputEvent::PointerUp { x: bc.x, y: bc.y, button: 0 })?;

        // Click toggle -> flips `ToggleState::checked` to true.
        let tc = ui.world.get::<ComputedRect>(tog)?.ok_or(UiError::InvalidEntity(tog))?.rect.center();
        ui.handle_input(InputEvent::PointerDown { x: tc.x, y: tc.y, button: 0, shift: false })?;
        ui.handle_input(InputEvent::PointerUp { x: tc.x, y: tc.y, button: 0 })?;
        assert!(ui.world.get::<ToggleState>(tog)?.ok_or(UiError::InvalidEntity(tog))?.checked);

        // Drag slider to far right -> updates `SliderState::value` to 1.0.
        let sr = ui.world.get::<ComputedRect>(sld)?.ok_or(UiError::InvalidEntity(sld))?.rect;
        ui.handle_input(InputEvent::PointerDown { x: sr.right() - 2.0, y: sr.center().y, button: 0, shift: false })?;
        ui.handle_input(InputEvent::PointerUp { x: sr.right() - 2.0, y: sr.center().y, button: 0 })?;
        let slider = ui.world.get::<SliderState>(sld)?.ok_or(UiError::InvalidEntity(sld))?;
        assert!((slider.value - 1.0).abs() < 1e-4);

        // Focus TextInput & type "ecs" then Backspace -> "ec".
        let ic = ui.world.get::<ComputedRect>(inp)?.ok_or(UiError::InvalidEntity(inp))?.rect.center();
        ui.handle_input(InputEvent::PointerDown { x: ic.x, y: ic.y, button: 0, shift: false })?;
        ui.handle_input(InputEvent::PointerUp { x: ic.x, y: ic.y, button: 0 })?;
        assert!(ui.world.has_tag_typed::<Focused>(inp)?);
        for ch in ['e', 'c', 's'] {
            ui.handle_input(InputEvent::TextChar(ch))?;
        }
        ui.handle_input(InputEvent::KeyDown { key: Key::Backspace, shift: false, ctrl_or_meta: false })?;
        assert_eq!(
            ui.world
                .get::<TextInputState<blaze_own::Alloc<'static>>>(inp)?
                .ok_or(UiError::InvalidEntity(inp))?
                .text
                .as_str(),
            "ec"
        );

        let mut events = guard(Vec::new(), alloc);
        let evs = &mut events.0;
        ui.drain_events(evs)?;
        assert!(evs.iter().any(|e| matches!(e, UiEvent::Click { action: 77, .. })));
        assert!(evs.iter().any(|e| matches!(e, UiEvent::ToggleChanged { action: 88, checked: true, .. })));
        assert!(evs.iter().any(|e| matches!(e, UiEvent::SliderChanged { action: 89, .. })));
        assert!(evs.iter().any(|e| matches!(e, UiEvent::TextChanged { action: 90, .. })));
    }
    Ok(())
}

#[test]
fn pointer_hits_require_visible_area_inside_a_registered_rounded_clip() -> Result<(), UiError> {
    let alloc = test_alloc();
    with alloc = alloc {
        let mut owner = guard_in(UiContext::new_in(alloc)?, alloc);
        let ui = &mut owner.0;
        let button = ui.spawn_button(ui.root, "Button", "Go", 10, false)?;
        ui.render_frame(100.0, 100.0, 1.0, 0.0, None)?;
        let bounds = Rect::new(0.0, 0.0, 40.0, 40.0);
        let rounded = ui.draw.add_clip(0, bounds, 50.0)?;
        let empty = ui.draw.add_clip(0, Rect::ZERO, 0.0)?;
        let edge = ui.draw.add_clip(0, Rect::new(40.0, 0.0, 10.0, 40.0), 0.0)?;
        let mut cr = ComputedRect { rect: bounds, clip_id: rounded, ..ComputedRect::default() };
        ui.world.set_copy(button, cr)?;
        ui.handle_input(InputEvent::PointerMove { x: 1.0, y: 1.0 })?;
        assert_eq!(ui.input.hovered, None);
        ui.handle_input(InputEvent::PointerMove { x: 20.0, y: 1.0 })?;
        assert_eq!(ui.input.hovered, Some(button));

        for (rect, id, x) in [(bounds, edge, 40.0), (bounds, empty, 0.0), (Rect::ZERO, 0, 0.0)] {
            cr.rect = rect;
            cr.clip_id = id;
            ui.world.set_copy(button, cr)?;
            ui.handle_input(InputEvent::PointerMove { x, y: 0.0 })?;
            assert_eq!(ui.input.hovered, None);
        }
        cr.rect = bounds;
        cr.clip_id = u32::MAX;
        ui.world.set_copy(button, cr)?;
        assert_eq!(
            ui.handle_input(InputEvent::PointerMove { x: 20.0, y: 20.0 }),
            Err(crate::UiError::CapacityExceeded)
        );
    }
    Ok(())
}

#[test]
fn flex_row_subtext_resizes_its_auto_parent() -> Result<(), UiError> {
    let alloc = test_alloc();
    with alloc = alloc {
        let mut owner = guard_in(UiContext::new_in(alloc)?, alloc);
        let ui = &mut owner.0;
        let bar = ui.spawn_toolbar(ui.root, "Bar", 40.0)?;
        let group = ui.spawn_container(
            bar, "Group", WidgetKind::Container, LayoutStyle::column(), None,
        )?;
        let row = ui.spawn_property_row(group, "Row", "Key", "1")?;
        ui.render_frame(500.0, 100.0, 1.0, 0.0, None)?;
        let before = ui.world.get::<ComputedRect>(group)?.ok_or(UiError::InvalidEntity(group))?.rect.w;
        assert!(ui.set_sub_text(row, "a longer value")?);
        ui.render_frame(500.0, 100.0, 1.0, 0.0, None)?;
        let after = ui.world.get::<ComputedRect>(group)?.ok_or(UiError::InvalidEntity(group))?.rect.w;
        assert!(after > before);
    }
    Ok(())
}

#[test]
fn focused_input_only_reports_committed_utf8_edits() -> Result<(), UiError> {
    let alloc = test_alloc();
    with alloc = alloc {
        let mut owner = guard_in(UiContext::new_in(alloc)?, alloc);
        let ui = &mut owner.0;
        let field = ui.spawn_text_input(ui.root, "Query", "abc", "", 90)?;
        ui.input.focused = Some(field);
        for _ in 0..31 {
            ui.handle_input(InputEvent::TextChar('🦀'))?;
        }
        ui.input.events.clear();
        ui.handle_input(InputEvent::TextChar('é'))?;
        ui.handle_input(InputEvent::KeyDown {
            key: Key::Char('a'), shift: false, ctrl_or_meta: true,
        })?;
        assert!(ui.input.events.is_empty());
        ui.handle_input(InputEvent::TextChar('x'))?;
        ui.handle_input(InputEvent::TextChar('y'))?;
        assert_eq!(ui.input.events.len(), 1);
        ui.input.events.clear();
        ui.world.add_tag_typed::<crate::Disabled>(field)?;
        ui.handle_input(InputEvent::KeyDown {
            key: Key::Backspace, shift: false, ctrl_or_meta: false,
        })?;
        ui.handle_input(InputEvent::TextChar('z'))?;
        assert!(ui.input.events.is_empty());
        let st = ui.world.get::<TextInputState<blaze_own::Alloc<'static>>>(field)?
            .ok_or(UiError::InvalidEntity(field))?;
        assert_eq!(st.cursor, 128);
        assert!(st.text.as_str().ends_with('x'));
    }
    Ok(())
}

#[test]
fn ecs_dock_workspace_splits_drags_maximizes_and_prunes_empty_leaves() -> Result<(), UiError> {
    let alloc = test_alloc();
    with alloc = alloc {
        let mut owner = guard_in(UiContext::new_in(alloc)?, alloc);
        let ui = &mut owner.0;
        let p1 = ui.spawn_pane_root("P1", false)?;
        let p2 = ui.spawn_pane_root("P2", false)?;
        let p3 = ui.spawn_pane_root("P3", false)?;

        let l1 = ui.dock.spawn_leaf(&mut ui.world, "L1")?;
        let l2 = ui.dock.spawn_leaf(&mut ui.world, "L2")?;
        let t1 = ui.dock.add_tab(&mut ui.world, l1, "Tab1", 1, p1)?;
        let t2 = ui.dock.add_tab(&mut ui.world, l2, "Tab2", 2, p2)?;
        let _t3 = ui.dock.add_tab(&mut ui.world, l2, "Tab3", 3, p3)?;
        let split = ui.dock.spawn_split(&mut ui.world, "RootSplit", SplitDir::Horizontal, 0.5, l1, l2)?;
        ui.dock.root = Some(split);

        let bounds = Rect::new(0.0, 0.0, 1000.0, 600.0);
        ui.render_frame(bounds.w, bounds.h, 1.0, 0.0, Some(bounds))?;
        assert_eq!(ui.dock.leaves.len(), 2);
        assert_eq!(ui.dock.splitters.len(), 1);

        let Some(leaf) = ui.dock.leaves.first() else { panic!("missing dock leaf") };
        let header = leaf.header.center();
        ui.handle_input(InputEvent::DoubleClick { x: header.x, y: header.y })?;
        ui.render_frame(bounds.w, bounds.h, 1.0, 0.0, Some(bounds))?;
        assert_eq!(ui.dock.leaves.len(), 1);
        ui.handle_input(InputEvent::KeyDown {
            key: Key::Escape, shift: false, ctrl_or_meta: false,
        })?;
        ui.render_frame(bounds.w, bounds.h, 1.0, 0.0, Some(bounds))?;
        assert_eq!(ui.dock.leaves.len(), 2);

        // Drag Tab1 onto Leaf2's Center -> Leaf1 becomes empty and auto-prunes so Leaf2 is new root!
        assert!(ui.dock.drop_tab(&mut ui.world, t1, l1, l2, DropZone::Center)?);
        ui.dock.compute_layout(&ui.world, bounds)?;
        assert_eq!(ui.dock.leaves.len(), 1);
        assert_eq!(ui.dock.tabs_of(&ui.world, l2)?.0.len(), 3);

        // Drag Tab2 onto Leaf2's Bottom -> creates a vertical split with 2 leaves again.
        assert!(ui.dock.drop_tab(&mut ui.world, t2, l2, l2, DropZone::Bottom)?);
        ui.dock.compute_layout(&ui.world, bounds)?;
        assert_eq!(ui.dock.leaves.len(), 2);

        // Maximize Tab2 -> single full-viewport leaf; toggle again -> restores 2 leaves.
        ui.dock.toggle_maximize(t2);
        ui.dock.compute_layout(&ui.world, bounds)?;
        assert_eq!(ui.dock.leaves.len(), 1);
        assert_eq!(ui.dock.leaves.first().map(|leaf| leaf.rect), Some(bounds));
        ui.dock.toggle_maximize(t2);
        ui.dock.compute_layout(&ui.world, bounds)?;
        assert_eq!(ui.dock.leaves.len(), 2);
    }
    Ok(())
}

#[test]
fn self_hosting_workbench_renders_full_gpu_buffers_and_inspects_own_ecs() -> Result<(), UiError> {
    let alloc = test_alloc();
    with alloc = alloc {
        let mut owner = guard_in(WorkbenchApp::new_in(alloc)?, alloc);
        let app = &mut owner.0;
        app.render_frame(1440.0, 900.0, 2.0, 0.5)?;
        app.render_frame(1440.0, 900.0, 2.0, 1.0)?;

        assert!(app.ui.draw.clips.len() >= 4, "nested rounded GPU clips registered");
        assert!(app.ui.draw.rects.len() >= 40, "rich SDF UI geometry emitted");
        assert!(app.ui.draw.glyphs.len() >= 200, "instanced Berkeley Mono glyphs emitted");

        // Verify self-inspection (`Inspects` relation points to a live entity in the UI world).
        let inspects_rel = app.ui.world.relation_entity::<Inspects>()?;
        let Some(pane) = app.ui.world.entity_by_name("Pane::Inspector") else {
            panic!("missing entity Pane::Inspector");
        };
        let targets = guard(app.ui.world.targets_of(pane, inspects_rel)?, alloc);
        assert_eq!(targets.0.as_slice(), &[app.inspected]);

        // Switch theme live via `IsA` prefab cascade and re-render cleanly.
        app.ui.set_theme(ThemeKind::Paper)?;
        app.render_frame(1440.0, 900.0, 2.0, 1.5)?;
        assert_eq!(app.ui.theme.kind, ThemeKind::Paper);
    }
    Ok(())
}

#[test]
fn incremental_3000_rows_sparse_edit_noop_hover_reactive_and_boundary() -> Result<(), UiError> {
    let alloc = test_alloc();
    with alloc = alloc {
        let mut owner = guard_in(UiContext::new_in(alloc)?, alloc);
        let ui = &mut owner.0;

        // Top bar with a fixed-width reactive `unread` badge + a fixed-size sibling card (layout boundary!).
        let bar = ui.spawn_toolbar(ui.root, "BenchBar", 36.0)?;
        let unread_badge = ui.spawn_badge(bar, "UnreadBadge", "0 unread", BadgeTone::Fire)?;
        ui.world
            .set_copy(unread_badge, LayoutStyle::row().width(Sizing::Fixed(110.0)).height(Sizing::Fixed(20.0)))?;

        let card = ui
            .spawn_container(
                ui.root,
                "SiblingCard",
                WidgetKind::Card,
                LayoutStyle::row().width(Sizing::Fixed(320.0)).height(Sizing::Fixed(32.0)).pad(Edges::all(4.0)),
                Some(ui.prefabs.card),
            )?;
        let auto_lbl = ui.spawn_label(card, "AutoCardLabel", "Ready", false)?;

        // Scrollable 3,000-row list mirroring zortax's "A Critique of GPUI" sparse-update benchmark.
        let list = ui
            .spawn_container(
                ui.root,
                "List3000",
                WidgetKind::Panel,
                LayoutStyle::column().fill().scrollable(true).clip(true),
                Some(ui.prefabs.panel),
            )?;

        let mut count = guard(IncrementalCount::<u32>::new(&mut ui.reactive)?, alloc);
        let unread = &mut count.0;
        let mut rows = guard(Vec::new(), alloc);
        let rows = &mut rows.0;
        rows.try_reserve_exact(3000)?;
        let mut name_buf = FixedString::<8>::new();
        let mut lbl_buf = FixedString::<16>::new();
        for i in 0u32..3000u32 {
            name_buf.clear();
            lbl_buf.clear();
            write!(name_buf, "Row{i}")?;
            write!(lbl_buf, "Thread #{i:04}")?;
            let e = ui
                .spawn_tree_row(
                    list,
                    name_buf.as_str(),
                    lbl_buf.as_str(),
                    "meta",
                    TreeRowState { depth: 0, has_children: false, expanded: false, target: None },
                    10_000 + i,
                )?;
            rows.try_push(e).map_err(|r| r.why)?;
            let _ = unread.upsert(&mut ui.reactive, i, i % 10 == 0)?;
        }

        // Bind unread badge as a run-once reactive hole (closure runs ONLY when unread count changes!).
        let unread_sig = unread.signal();
        ui.bind_label(unread_badge, move |cx, out| {
            let n = cx.val(unread_sig);
            let Ok(()) = write!(out, "{n} unread") else { panic!("writing unread badge") };
        })?;

        // Frame 1: initial full layout + retained GPU slab extraction.
        ui.render_frame(1200.0, 800.0, 2.0, 0.0, None)?;
        assert!(ui.draw.full_upload);
        assert!(ui.last_stats.layout_nodes_visited >= 3000);
        assert!(ui.last_stats.paint_nodes_visited >= 3000);
        assert_eq!(
            ui.world.get::<LabelText<blaze_own::Alloc<'static>>>(unread_badge)?
                .ok_or(UiError::InvalidEntity(unread_badge))?.0.as_str(),
            "300 unread"
        );

        // Frame 2: Idle frame -> TRUE 0 µs / 0 layout / 0 paint / 0 GPU bytes!
        ui.render_frame(1200.0, 800.0, 2.0, 0.016, None)?;
        assert!(!ui.draw.full_upload);
        assert_eq!(ui.last_stats.layout_nodes_visited, 0);
        assert_eq!(ui.last_stats.paint_nodes_visited, 0);
        assert_eq!(ui.last_stats.gpu_bytes_patched, 0);

        // Frame 3: Equal write (no-op) on row 1500 -> equality-guarded, 0 work!
        let row_1500 = rows[1500];
        assert!(!ui.set_label_text(row_1500, "Thread #1500")?);
        ui.render_frame(1200.0, 800.0, 2.0, 0.032, None)?;
        assert!(!ui.draw.full_upload);
        assert_eq!(ui.last_stats.layout_nodes_visited, 0);
        assert_eq!(ui.last_stats.paint_nodes_visited, 0);
        assert_eq!(ui.last_stats.gpu_bytes_patched, 0);

        // Frame 4: Sparse 1-label edit at 3,000 rows -> 0 layout nodes, 1 painted entity, partial GPU patch!
        assert!(ui.set_label_text(row_1500, "Thread #1500 patched!")?);
        ui.render_frame(1200.0, 800.0, 2.0, 0.048, None)?;
        assert!(!ui.draw.full_upload);
        assert_eq!(ui.last_stats.layout_nodes_visited, 0);
        assert_eq!(ui.last_stats.paint_nodes_visited, 1);
        assert!(ui.last_stats.gpu_bytes_patched > 0 && ui.last_stats.gpu_bytes_patched < 4096);

        // Frame 5: Hover row 2 at 3,000 rows -> Flecs 4.2 DontFragment (0 table migrations!), 0 layout, <= 2 painted!
        let tables_before = ui.world.table_count();
        let r2_rect = ui.world.get::<ComputedRect>(rows[2])?.ok_or(UiError::InvalidEntity(rows[2]))?.rect;
        ui.handle_input(InputEvent::PointerMove { x: r2_rect.center().x, y: r2_rect.center().y })?;
        assert!(ui.world.has_tag_typed::<Hovered>(rows[2])?);
        assert_eq!(
            ui.world.table_count(),
            tables_before,
            "DontFragment Hovered tag must cause ZERO archetype table migrations"
        );
        ui.render_frame(1200.0, 800.0, 2.0, 0.064, None)?;
        assert!(!ui.draw.full_upload);
        assert_eq!(ui.last_stats.layout_nodes_visited, 0);
        assert!(ui.last_stats.paint_nodes_visited >= 1 && ui.last_stats.paint_nodes_visited <= 2);
        assert!(ui.last_stats.gpu_bytes_patched > 0 && ui.last_stats.gpu_bytes_patched < 4096);

        // Frame 6: Toggle 1 unread flag out of 3,000 -> O(1) IncrementalCount delta + 1 reactive hole eval + 0 layout!
        assert!(unread.upsert(&mut ui.reactive, 1500, false)?);
        ui.render_frame(1200.0, 800.0, 2.0, 0.080, None)?;
        assert!(!ui.draw.full_upload);
        assert_eq!(ui.last_stats.layout_nodes_visited, 0);
        assert_eq!(ui.last_stats.paint_nodes_visited, 1);
        assert!(ui.last_stats.reactive_evals >= 1);
        assert_eq!(
            ui.world.get::<LabelText<blaze_own::Alloc<'static>>>(unread_badge)?
                .ok_or(UiError::InvalidEntity(unread_badge))?.0.as_str(),
            "299 unread"
        );

        // Frame 7: Mutating an Auto-sized label inside a fixed-size sibling card stops at the layout boundary!
        assert!(ui.set_label_text(auto_lbl, "Localized Layout Boundary!")?);
        ui.render_frame(1200.0, 800.0, 2.0, 0.096, None)?;
        assert!(!ui.draw.full_upload);
        assert!(
            ui.last_stats.layout_nodes_visited > 0 && ui.last_stats.layout_nodes_visited <= 4,
            "layout must stop at SiblingCard boundary instead of re-laying out 3,000 rows (got {})",
            ui.last_stats.layout_nodes_visited
        );
    }
    Ok(())
}

#[test]
fn virtual_list_100k_rows_fixed_and_variable_heights() -> Result<(), UiError> {
    let alloc = test_alloc();
    with alloc = alloc {
        let mut owner = guard_in(UiContext::new_in(alloc)?, alloc);
        let ui = &mut owner.0;
        let container = ui
            .spawn_container(
                ui.root,
                "VListHost",
                WidgetKind::Panel,
                LayoutStyle::column().fill().clip(true),
                Some(ui.prefabs.panel),
            )?;

        // 1. Fixed-height VirtualList over 100,000 items backed by a fixed 30-entity pool.
        let mut vlist = VirtualList::new_fixed_in(100_000, 24.0, alloc);
        vlist.mount_pool(ui, container, "VRow", 30, 50_000)?;
        assert_eq!(vlist.total_items(), 100_000);
        assert_eq!(vlist.pool.len(), 30);
        let entities_after_mount = ui.world.live_count();

        let bind = |idx: usize, lbl: &mut OwnString<_>, sub: &mut OwnString<_>| {
            let Ok(()) = write!(lbl, "Item #{idx:06}") else { panic!("writing virtual label") };
            let Ok(()) = write!(sub, "row {idx}") else { panic!("writing virtual subtext") };
        };
        let _ = vlist.sync_visible(ui, 600.0, bind)?;
        ui.render_frame(800.0, 600.0, 2.0, 0.0, None)?;
        assert_eq!(ui.world.live_count(), entities_after_mount);

        // Jump straight to row 50,000 -> zero new ECS entities, zero layout nodes!
        vlist.scroll_by(50_000.0 * 24.0, 600.0);
        let updated_mid = vlist.sync_visible(ui, 600.0, bind)?;
        assert!(updated_mid > 0);
        let vis_mid = vlist.visible_range(600.0, 0);
        assert_eq!(vis_mid.first_row, 50_000);
        assert_eq!(ui.world.live_count(), entities_after_mount);
        assert_eq!(
            ui.world.get::<LabelText<blaze_own::Alloc<'static>>>(vlist.pool[0])?
                .ok_or(UiError::InvalidEntity(vlist.pool[0]))?.0.as_str(),
            "Item #050000"
        );
        ui.render_frame(800.0, 600.0, 2.0, 0.016, None)?;
        assert_eq!(ui.last_stats.layout_nodes_visited, 0);
        assert!(!ui.draw.full_upload);

        // Jump near the tail (row 99,990) -> clamps cleanly and hides unused pool slots.
        vlist.scroll_by(50_000.0 * 24.0, 600.0);
        let _ = vlist.sync_visible(ui, 600.0, bind)?;
        let vis_end = vlist.visible_range(600.0, 0);
        assert!(vis_end.first_row + vis_end.count <= 100_000);
        assert_eq!(ui.world.live_count(), entities_after_mount);

        // 2. Variable-height Fenwick VirtualList over 10,000 rows (heights 20..59px).
        let mut heights = guard(Vec::new(), alloc);
        let heights = &mut heights.0;
        heights.try_reserve_exact(10_000)?;
        let mut expected_total = 0.0f32;
        for i in 0u32..10_000u32 {
            let h = 20.0 + f32::from(u16::try_from(i % 40).unwrap_or(0));
            heights.try_push(h).map_err(|r| r.why)?;
            expected_total += h;
        }
        let mut var_list = VirtualList::new_variable_in(heights.as_slice(), alloc)?;
        assert!((var_list.total_height() - expected_total).abs() < 1.0);
        let off_500 = var_list.offset_of(500);
        assert_eq!(var_list.row_at_offset(off_500 + 1.0), 500);
        var_list.set_row_height(100, 120.0);
        let delta = 120.0 - heights[100];
        assert!((var_list.offset_of(500) - (off_500 + delta)).abs() < 0.01);
    }
    Ok(())
}

#[test]
fn workbench_100k_lab_actions_patch_incrementally() -> Result<(), UiError> {
    let alloc = test_alloc();
    with alloc = alloc {
        let mut owner = guard_in(WorkbenchApp::new_in(alloc)?, alloc);
        let app = &mut owner.0;
        app.render_frame(1440.0, 900.0, 2.0, 0.0)?;

        // Select the "100K Lab" tab (index 2 in Leaf::Viewport: GPU Canvas, Shader IR, 100K Lab).
        let Some(leaf_mid) = app.ui.world.entity_by_name("Leaf::Viewport") else {
            panic!("missing entity Leaf::Viewport");
        };
        app.ui.dock.select_tab(&mut app.ui.world, leaf_mid, 2)?;
        app.ui.mark_full_dirty();
        app.render_frame(1440.0, 900.0, 2.0, 0.1)?;
        // Flush telemetry badge sync once, then verify true 0-work idle frame!
        app.render_frame(1440.0, 900.0, 2.0, 0.2)?;
        app.render_frame(1440.0, 900.0, 2.0, 0.3)?;
        assert_eq!(app.ui.last_stats.layout_nodes_visited, 0);
        assert_eq!(app.ui.last_stats.paint_nodes_visited, 0);
        assert_eq!(app.ui.last_stats.gpu_bytes_patched, 0);

        // Click "Edit 1 Label" button -> triggers 0 layout nodes and partial GPU patch!
        let Some(edit_btn) = app.ui.world.entity_by_name("LabEditOne") else {
            panic!("missing entity LabEditOne");
        };
        let ec = app.ui.world.get::<ComputedRect>(edit_btn)?.ok_or(UiError::InvalidEntity(edit_btn))?.rect.center();
        app.handle_input(InputEvent::PointerDown { x: ec.x, y: ec.y, button: 0, shift: false })?;
        app.handle_input(InputEvent::PointerUp { x: ec.x, y: ec.y, button: 0 })?;
        app.render_frame(1440.0, 900.0, 2.0, 0.4)?;
        assert!(!app.ui.draw.full_upload, "Edit 1 Label must use partial GPU buffer patching");
        assert_eq!(app.ui.last_stats.layout_nodes_visited, 0);
        assert!(app.ui.last_stats.gpu_bytes_patched > 0 && app.ui.last_stats.gpu_bytes_patched < 8192);

        // Click "Toggle Unread" -> updates reactive unread badge with 0 layout nodes!
        let Some(tog_btn) = app.ui.world.entity_by_name("LabToggleUnread") else {
            panic!("missing entity LabToggleUnread");
        };
        let tc = app.ui.world.get::<ComputedRect>(tog_btn)?.ok_or(UiError::InvalidEntity(tog_btn))?.rect.center();
        app.handle_input(InputEvent::PointerDown { x: tc.x, y: tc.y, button: 0, shift: false })?;
        app.handle_input(InputEvent::PointerUp { x: tc.x, y: tc.y, button: 0 })?;
        app.render_frame(1440.0, 900.0, 2.0, 0.5)?;
        assert!(!app.ui.draw.full_upload);
        assert_eq!(app.ui.last_stats.layout_nodes_visited, 0);
        assert!(app.ui.last_stats.reactive_evals >= 1);

        // Click "Scroll +500" -> recycles 24 pooled ECS entities to rows 500..524 with 0 layout nodes!
        let Some(scroll_btn) = app.ui.world.entity_by_name("LabScroll100k") else {
            panic!("missing entity LabScroll100k");
        };
        let sc = app.ui.world.get::<ComputedRect>(scroll_btn)?.ok_or(UiError::InvalidEntity(scroll_btn))?.rect.center();
        app.handle_input(InputEvent::PointerDown { x: sc.x, y: sc.y, button: 0, shift: false })?;
        app.handle_input(InputEvent::PointerUp { x: sc.x, y: sc.y, button: 0 })?;
        app.render_frame(1440.0, 900.0, 2.0, 0.6)?;
        assert!(!app.ui.draw.full_upload);
        assert_eq!(app.ui.last_stats.layout_nodes_visited, 0);
    }
    Ok(())
}

#[test]
fn rust_gpu_slug_shader_emits_wgsl_and_msl_and_evaluates_on_cpu_at_any_zoom() -> Result<(), UiError> {
    use crate::slug::{PathBuilder, pack_outline_into, slug_render_cpu};
    use crate::slug_shader::{
        SiteUniform, SlugSiteVaryings, emit_slug_site_msl, emit_slug_site_wgsl, slug_site_fs,
    };

    // 1. Verify real Rust `#[gpu::vertex(ir)]` + `#[gpu::fragment(ir)]` + `#[gpu::helper]`
    //    emits linked WebGPU WGSL and Metal MSL 2.4 cleanly!
    let mut wgsl = StackWriter::<32768>::new();
    assert!(emit_slug_site_wgsl(&mut wgsl).is_ok());
    let w = wgsl.as_str();
    assert!(w.contains("fn slug_root_code("));
    assert!(w.contains("fn slug_solve_horiz("));
    assert!(w.contains("fn slug_solve_vert("));
    assert!(w.contains("@group(0) @binding(0) var<uniform> u: SiteUniform;"));
    assert!(w.contains("@group(0) @binding(1) var<storage, read> insts: array<SiteInst>;"));
    assert!(w.contains("@group(0) @binding(2) var<storage, read> curves: array<vec4<f32>>;"));
    assert!(w.contains("@group(0) @binding(3) var<storage, read> bands: array<u32>;"));
    assert!(w.contains("textureSampleLevel(atlas_tex, atlas_samp, v.uv, 0"));
    assert!(w.contains("pow(cov, gam)"));
    assert!(w.contains("mix(v.color.xyz, u.pulse_ink.xyz, lit)"));

    let mut msl = StackWriter::<32768>::new();
    assert!(emit_slug_site_msl(&mut msl).is_ok());
    let m = msl.as_str();
    assert!(m.contains("#include <metal_stdlib>"));
    assert!(m.contains("uint slug_root_code("));
    assert!(m.contains("vertex slug_site_vs_out slug_site_vs("));
    assert!(m.contains("fragment float4 slug_site_fs("));

    // 2. Build a vector glyph (CCW unit square [0.1..0.9] x [0.0..0.8] in em space) and pack into den buffers!
    let alloc = test_alloc();
    let mut pb = PathBuilder::new_in(alloc);
    pb.move_to([0.1, 0.0])?;
    pb.line_to([0.9, 0.0])?;
    pb.line_to([0.9, 0.8])?;
    pb.line_to([0.1, 0.8])?;
    let Some(outline) = pb.finish()? else { panic!("expected a square outline") };
    let mut curves = guard(Vec::new(), alloc);
    let mut bands = guard(Vec::new(), alloc);
    let meta = pack_outline_into(&outline, &mut curves.0, &mut bands.0, alloc)?;
    let curves = &curves.0;
    let bands = &bands.0;
    assert!(meta.drawable);

    // 3. Evaluate BOTH `slug_render_cpu` AND the ACTUAL Rust GPU fragment shader `slug_site_fs`
    //    at 16 ppem (100% zoom) and 256 ppem (1600% trackpad zoom)!
    let mut curves_v4 = guard(Vec::<GVec4>::new(), alloc);
    with alloc = alloc {
        for &[a, b, c, d] in curves.as_slice() {
            curves_v4.0.try_push(gvec4(a, b, c, d)).map_err(|r| r.why)?;
        }
    }
    let curves_v4 = &curves_v4.0;
    let tex_px = [GVec4::splat(1.0)];
    let tex = gpu::Texture2d::from_rgba32f(1, 1, &tex_px);
    let smp = gpu::Sampler::LINEAR_CLAMP;
    let uniform = SiteUniform {
        view_origin: gvec4(1280.0, 800.0, 0.0, 0.0),
        pulse: gvec4(0.0, 0.0, 1.0, 0.0),
        pulse_ink: gvec4(1.0, 1.0, 1.0, 1.0),
        slug: gvec4(0.0, 1.0, 1.0, 0.25),
    };

    for ppem in [16.0f32, 256.0f32] {
        let cov_in = slug_render_cpu(curves.as_slice(), bands.as_slice(), [0.5, 0.4], meta.band_tf, meta.gdata, [ppem, ppem], 0.0);
        let cov_out = slug_render_cpu(curves.as_slice(), bands.as_slice(), [0.02, 0.4], meta.band_tf, meta.gdata, [ppem, ppem], 0.0);
        assert!(cov_in > 0.99, "interior must be filled at {ppem} ppem (got {cov_in})");
        assert!(cov_out < 0.01, "exterior must be empty at {ppem} ppem (got {cov_out})");

        let v_in = SlugSiteVaryings {
            pos: Position(gvec4(0.0, 0.0, 0.0, 1.0)),
            uv: gvec2(0.5, 0.4),
            local: gvec2(0.0, 0.0),
            color: gpu::Flat(gvec4(1.0, 1.0, 1.0, 1.0)),
            half_ext: gpu::Flat(gvec2(10.0, 10.0)),
            radii: gpu::Flat(gvec4(0.0, 0.0, 0.0, 0.0)),
            fx: gpu::Flat(gvec4(0.0, 0.0, ppem, 0.0)),
            band_tf: gpu::Flat(gvec4(meta.band_tf[0], meta.band_tf[1], meta.band_tf[2], meta.band_tf[3])),
            gdata: gpu::Flat(gpu::prelude::uvec4(meta.gdata[0], meta.gdata[1], meta.gdata[2], meta.gdata[3])),
            ppem: gpu::Flat(ppem),
        };
        let px_in = slug_site_fs(v_in, &uniform, curves_v4.as_slice(), bands.as_slice(), &smp, &tex);
        assert!(px_in.w > 0.99, "real Rust slug_site_fs must match CPU oracle inside glyph at {ppem} ppem");

        let mut v_out = v_in;
        v_out.uv = gvec2(0.02, 0.4);
        let px_out = slug_site_fs(v_out, &uniform, curves_v4.as_slice(), bands.as_slice(), &smp, &tex);
        assert!(px_out.w < 0.01, "real Rust slug_site_fs must match CPU oracle outside glyph at {ppem} ppem");
    }
    Ok(())
}

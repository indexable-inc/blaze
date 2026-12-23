//! The Rust shaders (`harness-native-shaders`) against this crate's host types:
//! buffer structs byte for byte `pack.rs`'s, emitted MSL entry points and binding slots
//! matching the host renderer (`gpu.rs`, `kip.rs`), and HDR and sRGB curves matching `hdr.rs`,
//! value for value.
use core::mem::{align_of, offset_of, size_of};

// `::gpu` is the gpu crate; `crate::gpu` is this crate's Metal renderer.
use ::gpu::Table;
use ::gpu::vec::{Vec3, vec2, vec3};
use harness_native_shaders::harness as port;

use crate::{hdr, pack};

#[track_caller]
fn assert_same_layout<Host, Shader>(offsets: &[(usize, usize)]) {
    let name = core::any::type_name::<Host>();
    assert_eq!(size_of::<Host>(), size_of::<Shader>(), "{name}: size");
    assert_eq!(align_of::<Host>(), align_of::<Shader>(), "{name}: alignment");
    for (field, (host, shader)) in offsets.iter().enumerate() {
        assert_eq!(host, shader, "{name}: offset of field {field}");
    }
}

#[test]
fn port_structs_are_packs() {
    use crate::kip::QuadParams;
    use harness_native_shaders::mascot::MascotQuad;

    assert_same_layout::<pack::Frame, port::Frame>(&[
        (offset_of!(pack::Frame, view), offset_of!(port::Frame, view)),
        (offset_of!(pack::Frame, scale), offset_of!(port::Frame, scale)),
        (offset_of!(pack::Frame, time), offset_of!(port::Frame, time)),
        (offset_of!(pack::Frame, dark), offset_of!(port::Frame, dark)),
        (offset_of!(pack::Frame, live), offset_of!(port::Frame, live)),
        (offset_of!(pack::Frame, textfx), offset_of!(port::Frame, textfx)),
        (offset_of!(pack::Frame, tune), offset_of!(port::Frame, tune)),
        (offset_of!(pack::Frame, slug), offset_of!(port::Frame, slug)),
        (offset_of!(pack::Frame, place), offset_of!(port::Frame, place)),
    ]);
    assert_same_layout::<QuadParams, MascotQuad>(&[
        (offset_of!(QuadParams, rect), offset_of!(MascotQuad, rect)),
        (offset_of!(QuadParams, shape), offset_of!(MascotQuad, shape)),
        (offset_of!(QuadParams, color), offset_of!(MascotQuad, color)),
    ]);
    assert_same_layout::<pack::PanelInst, port::PanelInst>(&[
        (offset_of!(pack::PanelInst, rect), offset_of!(port::PanelInst, rect)),
        (offset_of!(pack::PanelInst, fill_d), offset_of!(port::PanelInst, fill_d)),
        (offset_of!(pack::PanelInst, fill_l), offset_of!(port::PanelInst, fill_l)),
        (offset_of!(pack::PanelInst, edge_d), offset_of!(port::PanelInst, edge_d)),
        (offset_of!(pack::PanelInst, edge_l), offset_of!(port::PanelInst, edge_l)),
        (offset_of!(pack::PanelInst, shape), offset_of!(port::PanelInst, shape)),
        (offset_of!(pack::PanelInst, fx), offset_of!(port::PanelInst, fx)),
        (offset_of!(pack::PanelInst, fx2), offset_of!(port::PanelInst, fx2)),
        (offset_of!(pack::PanelInst, lens), offset_of!(port::PanelInst, lens)),
        (offset_of!(pack::PanelInst, fx3), offset_of!(port::PanelInst, fx3)),
        (offset_of!(pack::PanelInst, clip), offset_of!(port::PanelInst, clip)),
        (offset_of!(pack::PanelInst, clipx), offset_of!(port::PanelInst, clipx)),
    ]);
    assert_same_layout::<pack::LineInst, port::LineInst>(&[
        (offset_of!(pack::LineInst, seg), offset_of!(port::LineInst, seg)),
        (offset_of!(pack::LineInst, around), offset_of!(port::LineInst, around)),
        (offset_of!(pack::LineInst, col_d), offset_of!(port::LineInst, col_d)),
        (offset_of!(pack::LineInst, col_l), offset_of!(port::LineInst, col_l)),
        (offset_of!(pack::LineInst, shape), offset_of!(port::LineInst, shape)),
        (offset_of!(pack::LineInst, clip), offset_of!(port::LineInst, clip)),
        (offset_of!(pack::LineInst, clipx), offset_of!(port::LineInst, clipx)),
    ]);
    assert_same_layout::<pack::PathInst, port::PathInst>(&[
        (offset_of!(pack::PathInst, rect), offset_of!(port::PathInst, rect)),
        (offset_of!(pack::PathInst, col_d), offset_of!(port::PathInst, col_d)),
        (offset_of!(pack::PathInst, col_l), offset_of!(port::PathInst, col_l)),
        (offset_of!(pack::PathInst, shape), offset_of!(port::PathInst, shape)),
        (offset_of!(pack::PathInst, clip), offset_of!(port::PathInst, clip)),
        (offset_of!(pack::PathInst, clipx), offset_of!(port::PathInst, clipx)),
    ]);
    assert_same_layout::<pack::ImageInst, port::ImageInst>(&[
        (offset_of!(pack::ImageInst, rect), offset_of!(port::ImageInst, rect)),
        (offset_of!(pack::ImageInst, size), offset_of!(port::ImageInst, size)),
        (offset_of!(pack::ImageInst, clip), offset_of!(port::ImageInst, clip)),
        (offset_of!(pack::ImageInst, clipx), offset_of!(port::ImageInst, clipx)),
        (offset_of!(pack::ImageInst, light), offset_of!(port::ImageInst, light)),
        (offset_of!(pack::ImageInst, hdr), offset_of!(port::ImageInst, hdr)),
    ]);
    assert_same_layout::<pack::SurfaceInst, port::SurfaceInst>(&[
        (offset_of!(pack::SurfaceInst, rect), offset_of!(port::SurfaceInst, rect)),
        (offset_of!(pack::SurfaceInst, shape), offset_of!(port::SurfaceInst, shape)),
        (offset_of!(pack::SurfaceInst, clip), offset_of!(port::SurfaceInst, clip)),
        (offset_of!(pack::SurfaceInst, clipx), offset_of!(port::SurfaceInst, clipx)),
        (offset_of!(pack::SurfaceInst, uv), offset_of!(port::SurfaceInst, uv)),
        (offset_of!(pack::SurfaceInst, hdr), offset_of!(port::SurfaceInst, hdr)),
    ]);
    assert_same_layout::<pack::SpriteInst, port::SpriteInst>(&[
        (offset_of!(pack::SpriteInst, rect), offset_of!(port::SpriteInst, rect)),
        (offset_of!(pack::SpriteInst, shape), offset_of!(port::SpriteInst, shape)),
        (offset_of!(pack::SpriteInst, fg), offset_of!(port::SpriteInst, fg)),
        (offset_of!(pack::SpriteInst, bg), offset_of!(port::SpriteInst, bg)),
    ]);
    assert_same_layout::<pack::GlyphInst, port::GlyphInst>(&[
        (offset_of!(pack::GlyphInst, rect), offset_of!(port::GlyphInst, rect)),
        (offset_of!(pack::GlyphInst, uv), offset_of!(port::GlyphInst, uv)),
        (offset_of!(pack::GlyphInst, col_d), offset_of!(port::GlyphInst, col_d)),
        (offset_of!(pack::GlyphInst, col_l), offset_of!(port::GlyphInst, col_l)),
        (offset_of!(pack::GlyphInst, anim), offset_of!(port::GlyphInst, anim)),
        (offset_of!(pack::GlyphInst, kind), offset_of!(port::GlyphInst, kind)),
        (offset_of!(pack::GlyphInst, clip), offset_of!(port::GlyphInst, clip)),
        (offset_of!(pack::GlyphInst, band), offset_of!(port::GlyphInst, band)),
        (offset_of!(pack::GlyphInst, gdata), offset_of!(port::GlyphInst, gdata)),
        (offset_of!(pack::GlyphInst, fx), offset_of!(port::GlyphInst, fx)),
        (offset_of!(pack::GlyphInst, fade), offset_of!(port::GlyphInst, fade)),
        (offset_of!(pack::GlyphInst, clipx), offset_of!(port::GlyphInst, clipx)),
    ]);
}

/// Every harness and mascot entry point is registered in `GPU_ENTRIES` in order, emits valid MSL
/// through `gpu::emit::emit_msl`, and assigns per-entry resource slots starting from 0 per table.
#[test]
fn port_binds_what_the_host_binds() {
    let entries: Vec<_> = harness_native_shaders::GPU_ENTRIES.0.iter().map(|e| e.desc).collect();
    let names: Vec<&str> = entries.iter().map(|d| d.name).collect();
    assert_eq!(
        names,
        [
            "panel_vs",
            "panel_fs",
            "line_vs",
            "line_fs",
            "path_vs",
            "path_fs",
            "image_vs",
            "image_fs",
            "surface_vs",
            "surface_fs",
            "sprite_vs",
            "sprite_fs",
            "glyph_vs",
            "glyph_fs",
            "mascot_vs",
            "mascot_fs",
            "mascot_quad_vs",
            "mascot_quad_fs",
        ]
    );
    for d in &entries {
        let (mut b, mut t, mut s) = (0u32, 0u32, 0u32);
        for p in d.params {
            match p.slot.table {
                Table::None => {}
                Table::Buffer => {
                    assert_eq!(p.slot.index, b, "{}.{}: buffer slot", d.name, p.name);
                    b += 1;
                }
                Table::Texture => {
                    assert_eq!(p.slot.index, t, "{}.{}: texture slot", d.name, p.name);
                    t += 1;
                }
                Table::Sampler => {
                    assert_eq!(p.slot.index, s, "{}.{}: sampler slot", d.name, p.name);
                    s += 1;
                }
            }
        }
    }
    let mut harness_msl = String::new();
    assert!(harness_native_shaders::emit_msl(&port::MODULE, &mut harness_msl).is_ok());
    for name in &names[..14] {
        assert!(harness_msl.contains(name), "emitted harness MSL missing {name}");
    }
    let mut mascot_msl = String::new();
    assert!(harness_native_shaders::emit_msl(&harness_native_shaders::mascot::MODULE, &mut mascot_msl).is_ok());
    for name in &names[14..] {
        assert!(mascot_msl.contains(name), "emitted mascot MSL missing {name}");
    }
}

fn v3(c: [f32; 3]) -> Vec3 {
    vec3(c[0], c[1], c[2])
}

/// The port's HDR and sRGB curves are hdr.rs's: the same operations in the same order, so the same floats.
#[test]
fn port_curves_are_hdrs() {
    blaze_sim::check(blaze_sim::Config::DEFAULT, |tape| {
        let h = tape.f32_in(0.0..=64.0, "h");
        let peak = *tape.one_of(&[0.0f32, f32::INFINITY, 0.5, 1.0, 4.0, 49.26, 200.0], "peak");
        let x = tape.f32_in(-4.0..=400.0, "x");
        let rgb = [x, tape.f32_in(-4.0..=400.0, "g"), tape.f32_in(-4.0..=400.0, "b")];
        let e = [tape.f32_in(-0.5..=1.5, "e.r"), tape.f32_in(-0.5..=1.5, "e.g"), tape.f32_in(-0.5..=1.5, "e.b")];

        assert_eq!(port::tone_map(x, peak, h), hdr::tone_map(x, peak, h), "tone_map({x}, {peak}, {h})");
        assert_eq!(port::tone_map_rgb(v3(rgb), peak, h), v3(hdr::tone_map_rgb(rgb, peak, h)), "tone_map_rgb({rgb:?})");
        assert_eq!(port::hdr_knee(h), hdr::knee(h));
        assert_eq!(port::pq_linear(v3(e)), v3(e.map(hdr::pq_linear)), "pq_linear({e:?})");
        assert_eq!(port::hlg_scene(v3(e)), v3(e.map(hdr::hlg_scene)), "hlg_scene({e:?})");
        assert_eq!(port::hlg_linear(v3(e)), v3(hdr::hlg_linear(e)), "hlg_linear({e:?})");
        assert_eq!(port::bt2020_to_709(v3(rgb)), v3(hdr::bt2020_to_709(rgb)), "bt2020_to_709({rgb:?})");
        // sign() where hdr.rs has copysign: the same for every finite value, zeros equal as floats.
        assert_eq!(port::srgb_encode_ext(v3(rgb)), v3(rgb.map(hdr::srgb_encode_ext)), "srgb_encode_ext({rgb:?})");
        assert_eq!(port::srgb_decode_ext(v3(e)), v3(e.map(hdr::srgb_decode_ext)), "srgb_decode_ext({e:?})");

        let frame = pack::Frame { textfx: [h, 0.0], ..pack::Frame::default() };
        let ours = port::Frame { textfx: vec2(h, 0.0), ..port::Frame::default() };
        assert_eq!(port::frame_headroom(&ours), frame.headroom());
        assert_eq!((port::HDR_WHITE_NITS, port::HDR_HLG_PEAK_NITS, port::HDR_KNEE), (hdr::WHITE_NITS, hdr::HLG_PEAK_NITS, hdr::KNEE));
    });
}

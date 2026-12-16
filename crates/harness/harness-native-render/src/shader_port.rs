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

/// Same size, alignment and offset of every named field (the names are the same on both sides).
macro_rules! same_layout {
    ($host:ty, $port:ty, [$($f:ident),* $(,)?]) => {{
        let name = stringify!($host);
        assert_eq!(size_of::<$host>(), size_of::<$port>(), "{name}: size");
        assert_eq!(align_of::<$host>(), align_of::<$port>(), "{name}: alignment");
        $(assert_eq!(offset_of!($host, $f), offset_of!($port, $f), "{name}.{}: offset", stringify!($f));)*
    }};
}

#[test]
fn port_structs_are_packs() {
    same_layout!(pack::Frame, port::Frame, [view, scale, time, dark, live, textfx, tune, slug, place]);
    same_layout!(crate::kip::QuadParams, harness_native_shaders::mascot::MascotQuad, [rect, shape, color]);
    same_layout!(pack::PanelInst, port::PanelInst, [rect, fill_d, fill_l, edge_d, edge_l, shape, fx, fx2, lens, fx3, clip, clipx]);
    same_layout!(pack::LineInst, port::LineInst, [seg, around, col_d, col_l, shape, clip, clipx]);
    same_layout!(pack::PathInst, port::PathInst, [rect, col_d, col_l, shape, clip, clipx]);
    same_layout!(pack::ImageInst, port::ImageInst, [rect, size, clip, clipx, light, hdr]);
    same_layout!(pack::SurfaceInst, port::SurfaceInst, [rect, shape, clip, clipx, uv, hdr]);
    same_layout!(pack::SpriteInst, port::SpriteInst, [rect, shape, fg, bg]);
    same_layout!(pack::GlyphInst, port::GlyphInst, [rect, uv, col_d, col_l, anim, kind, clip, band, gdata, fx, fade, clipx]);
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

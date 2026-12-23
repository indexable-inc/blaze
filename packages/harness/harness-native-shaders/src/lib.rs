//! The harness renderer's shaders in Rust, compiled natively by Blaze (`gpu::emit`). Each
//! module defines one shader library (`harness` or `mascot`) in pure, CPU-testable Rust with
//! `#[derive(gpu::Pod, gpu::ShaderStruct)]`, `#[gpu::helper]`, `#[gpu::vertex(ir)]`, and
//! `#[gpu::fragment(ir)]`.
//!
//! The host (`harness-native-render`) depends directly on this crate for the emitted Metal Shading
//! Language (`emit_msl(&harness::MODULE, ..)`, `emit_msl(&mascot::MODULE, ..)`), shared buffer
//! layouts, and each entry point's compile-time binding table (`harness::panel_fs::insts` is where
//! `panel_fs` binds `insts`).
pub mod harness;
pub mod mascot;

pub use gpu::emit::emit_msl;

gpu::entries![
    harness::panel_vs,
    harness::panel_fs,
    harness::line_vs,
    harness::line_fs,
    harness::path_vs,
    harness::path_fs,
    harness::image_vs,
    harness::image_fs,
    harness::surface_vs,
    harness::surface_fs,
    harness::sprite_vs,
    harness::sprite_fs,
    harness::glyph_vs,
    harness::glyph_fs,
    mascot::mascot_vs,
    mascot::mascot_fs,
    mascot::mascot_quad_vs,
    mascot::mascot_quad_fs,
];

#[cfg(test)]
mod harness_tests;
#[cfg(test)]
mod tests;

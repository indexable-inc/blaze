use gpu::emit::StackWriter;
use std::{Cx, Out};

fn main(cx: &Cx, out: Out) {
    let mut compute = StackWriter::<16384>::new();
    blaze_v02_shaders::emit_compute_wgsl(&mut compute).expect("compute WGSL fits");

    let mut render_wgsl = StackWriter::<16384>::new();
    blaze_v02_shaders::emit_render(&mut render_wgsl, false).expect("render WGSL fits");

    let mut render_msl = StackWriter::<16384>::new();
    blaze_v02_shaders::emit_render(&mut render_msl, true).expect("render MSL fits");

    let _ = out.line(cx, "===BEGIN_COMPUTE_WGSL===");
    let _ = out.line(cx, compute.as_str());
    let _ = out.line(cx, "===END_COMPUTE_WGSL===");
    let _ = out.line(cx, "===BEGIN_RENDER_WGSL===");
    let _ = out.line(cx, render_wgsl.as_str());
    let _ = out.line(cx, "===END_RENDER_WGSL===");
    let _ = out.line(cx, "===BEGIN_RENDER_MSL===");
    let _ = out.line(cx, render_msl.as_str());
    let _ = out.line(cx, "===END_RENDER_MSL===");
}

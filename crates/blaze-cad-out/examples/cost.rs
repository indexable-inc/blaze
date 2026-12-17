//! What writing a picture costs, for the README's table: PNG bytes and megapixels a second by
//! size, content and compression level. (A glTF binary's cost is measured from real meshes in
//! blaze-cad's `cost` example.) Run with `cargo run --release -p blaze-cad-out --example cost`.
//!
//! Two contents: a flat background with a shaded disc (what a CAD picture is: most of it one
//! colour) and noise (the worst case for the compressor).

#![forbid(unsafe_code)]

use std::time::Instant;

use blaze_cad_out::{Image, Limits, PngKind, PngOpts, png};
use blaze_own::{Alloc, DropWith, LinearGuard, cap};

fn picture<'a>(
    side: u32,
    noise: bool,
    alloc: Alloc<'a>,
) -> Result<LinearGuard<cap::Vec<u8>, impl FnOnce(cap::Vec<u8>) + 'a>, Box<dyn std::error::Error>> {
    let width = usize::try_from(side)?;
    let bytes = width.checked_mul(width).and_then(|n| n.checked_mul(4)).ok_or("RGBA image size overflow")?;
    let pixels = with alloc = alloc { cap::Vec::try_with_capacity(bytes) }?;
    let mut px = LinearGuard::new(pixels, move |v: cap::Vec<u8>| v.drop_with(alloc));
    let mut state: u64 = 0x9e37_79b9_7f4a_7c15;
    let c = f64::from(side) / 2.0;
    for y in 0..side {
        for x in 0..side {
            let rgba = if noise {
                state ^= state << 13;
                state ^= state >> 7;
                state ^= state << 17;
                let [b0, b1, b2, b3, ..] = state.to_le_bytes();
                [b0, b1, b2, b3]
            } else {
                let (dx, dy) = (f64::from(x) - c, f64::from(y) - c);
                let r = (dx * dx + dy * dy).sqrt() / c;
                if r < 0.8 {
                    // Build the greatest byte at or below the intensity, preserving truncation.
                    let intensity = 200.0 * (1.0 - r);
                    let mut shade = 0u8;
                    for bit in (0..8).rev() {
                        let candidate = shade | (1u8 << bit);
                        if f64::from(candidate) <= intensity {
                            shade = candidate;
                        }
                    }
                    [shade, shade, shade.saturating_add(20), 255]
                } else {
                    [246, 246, 244, 255]
                }
            };
            with alloc = alloc { px.try_extend_from_slice(&rgba) }?;
        }
    }
    Ok(px)
}

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let heap = blaze_own::testing::heap();
    let alloc = heap.alloc();
    println!("| pixels | content | level | bytes | Mpx/s |");
    println!("|---|---|---|---|---|");
    for side in [256u32, 1024, 2048] {
        for noise in [false, true] {
            let px = picture(side, noise, alloc)?;
            for (name, level) in [("store", blaze_deflate::Level::Store), ("fast", blaze_deflate::Level::Fast), ("default", blaze_deflate::Level::Default)] {
                let t = Instant::now();
                let out = png(
                    Image { width: side, height: side, kind: PngKind::Rgba8, pixels: px.as_slice() },
                    PngOpts { level, limits: Limits::SHIPPED, alloc, scratch: alloc },
                )
                .map_err(|e| format!("encode {side} px PNG at {name}: {e:?}"))?;
                let s = t.elapsed().as_secs_f64().max(1e-9);
                let mpx = f64::from(side) * f64::from(side) / 1e6;
                println!("| {side} x {side} | {} | {name} | {} | {:.1} |", if noise { "noise" } else { "disc" }, out.len(), mpx / s);
            }
        }
    }
    Ok(())
}

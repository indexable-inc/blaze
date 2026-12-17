//! What the interpreters cost, for the README's table: points a second by model size and lane
//! count, nanoseconds a point an instruction, boxes a second, and what a simplification costs
//! and saves. Run with `cargo run --release -p blaze-cad-field --example cost`.
//!
//! The model is a balanced union of `2^k` placed spheres, rounded boxes and cylinders in a row,
//! the shape of a part with many features; the points are a regular grid over its box.

#![forbid(unsafe_code)]
#![feature(default_field_values)]

use std::time::{Duration, Instant};

use blaze_cad_field::{
    Bound, BoxOpts, CadError, CompileOpts, CylinderOpts, Graph, GraphOpts, Lanes, Placement, Points, Scratch, Solid, SphereOpts, compile, eval_box,
    eval_points, simplify,
};
use blaze_math::{Aabb3, Vec3};
use blaze_own::{Alloc, AllocFailure, DropWith, LinearGuard, cap::Vec};
use blaze_units::Length;

fn model(g: &mut Graph<'_>, parts: u32, alloc: Alloc<'_>) -> Result<Solid<Bound>, CadError> {
    let mut layer = LinearGuard::new(Vec::new(), |v: Vec<Solid<Bound>>| v.drop_with(alloc));
    for i in 0..parts {
        let x = Length::nm(i64::from(i) * 12_000_000);
        let s = match i % 3 {
            0 => g.sphere(SphereOpts { radius: Length::nm(4_000_000), .. })?.weaken::<Bound>(),
            1 => g
                .cuboid(BoxOpts { size: [Length::nm(8_000_000); 3], round: Length::nm(1_000_000), .. })?
                .weaken::<Bound>(),
            _ => g.cylinder(CylinderOpts { radius: Length::nm(3_000_000), height: Length::nm(9_000_000), .. })?.weaken::<Bound>(),
        };
        let placed = g.place(s, Placement::shift(x, Length::ZERO, Length::ZERO))?;
        with alloc = alloc { layer.try_push(placed).map_err(|err| err.why)? };
    }
    g.union_all(layer.as_slice())
}

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let heap = blaze_own::testing::heap();
    let alloc = heap.alloc();
    println!("| parts | instructions | lanes | points/s | ns/point | ns/point/op |");
    println!("|---|---|---|---|---|---|");
    let n = 1u32 << 16;
    let len = usize::try_from(n)?;
    let column = || {
        let values = with alloc = alloc { Vec::try_from_elem(0.0, len)? };
        Ok::<_, AllocFailure>(LinearGuard::new(values, move |v: Vec<f64>| v.drop_with(alloc)))
    };
    let (mut xs, mut ys, mut zs, mut out) = (column()?, column()?, column()?, column()?);
    for k in [0u32, 2, 4, 6, 8] {
        let mut g = Graph::new(GraphOpts { alloc, .. });
        let root = model(&mut g, 1 << k, alloc)?;
        let tape = compile(&g, root.id(), CompileOpts { alloc, .. })?;
        let instructions = f64::from(u32::try_from(tape.len())?);
        let b = g.aabb(root.id());
        for (((i, x), y), z) in (0..n).zip(xs.iter_mut()).zip(ys.iter_mut()).zip(zs.iter_mut()) {
            let u = f64::from(i % 64) / 63.0;
            let v = f64::from((i / 64) % 32) / 31.0;
            let w = f64::from(i / 2048) / 31.0;
            *x = b.lo.x + (b.hi.x - b.lo.x) * u;
            *y = b.lo.y + (b.hi.y - b.lo.y) * v;
            *z = b.lo.z + (b.hi.z - b.lo.z) * w;
        }
        let pts = Points { x: xs.as_slice(), y: ys.as_slice(), z: zs.as_slice() };
        let mut s = Scratch::new(alloc);
        for (lanes, name) in [(Lanes::One, "1"), (Lanes::Four, "4"), (Lanes::Eight, "8")] {
            eval_points(&tape, pts, out.as_mut_slice(), lanes, &mut s)?;
            let reps = 8u32;
            let t0 = Instant::now();
            for _ in 0..reps {
                eval_points(&tape, pts, out.as_mut_slice(), lanes, &mut s)?;
            }
            let ns = t0.elapsed().as_secs_f64().max(1e-9) * 1e9 / f64::from(reps * n);
            println!("| {} | {} | {name} | {:.3e} | {ns:.2} | {:.3} |", 1 << k, tape.len(), 1e9 / ns, ns / instructions);
        }
        // Boxes and simplification: an 8 x 8 x 8 grid of cells over the model's box.
        let cells = 8u32;
        let boxes = cells * cells * cells;
        let side = (b.hi - b.lo) * (1.0 / f64::from(cells));
        let t0 = Instant::now();
        let (mut kept, mut surface) = (0.0, 0u32);
        let mut simplify_time = Duration::ZERO;
        for i in 0..boxes {
            let c = Vec3::new(f64::from(i % cells), f64::from((i / cells) % cells), f64::from(i / (cells * cells)));
            let lo = b.lo + side.mul_each(c);
            let cell = Aabb3::new(lo, lo + side);
            let (iv, choices) = eval_box(&tape, &cell, &mut s)?;
            if iv.lo() <= 0.0 && iv.hi() >= 0.0 {
                let t1 = Instant::now();
                let small = simplify(&tape, choices, alloc)?;
                simplify_time += t1.elapsed();
                surface += 1;
                kept += f64::from(u32::try_from(small.len())?);
            }
        }
        let total = t0.elapsed().as_secs_f64() * 1e9;
        let surface = f64::from(surface.max(1));
        println!(
            "parts {}: {:.0} ns a box (with simplification), simplify {:.0} ns a surface cell, surface cells keep {:.1}% of {} instructions",
            1 << k,
            total / f64::from(boxes),
            simplify_time.as_secs_f64() * 1e9 / surface,
            100.0 * kept / (surface * instructions),
            tape.len(),
        );
    }
    Ok(())
}

use blaze_sim::Config;

use crate::prelude::{
    AccessAxis, AddF32, AddU32, AddressMode, BankConfig, Candidate, Chunks, CuteLayout, Filter,
    Flat, Global, Grid, IVec3, IVec4, InstanceIndex, Linear, Mat2, Mat3, Mat4, MaxF32, MemorySpace,
    MinF32, Monoid, OptGoal, Position, ProceduralAabb, RawOut, Ray, RayFlags, RayQuery, Reg, RtHit,
    Sampler, Schedule, Shared, SharedMem, SpaceKind, Swizzle, TargetModel, TensorMem, Texture2d,
    Texture2dWrite, Thread, TileView, Tiles, Tlas, Triangle, UVec2, UVec3, UVec4, Vec2, Vec3, Vec4,
    Vendor, VertexIndex, Worklist, WorklistStats, abs, asfloat, asint, asuint, at, atan2, ceil, cos,
    cross, distance, dot, exp, exp2, f16tof32, f32tof16, faceforward, floor, fma, frac, fract,
    ivec2, ivec3, ivec4, lerp, ln, log2, normalize, pow, reflect, refract, round, rsqrt, select,
    sign, sin, smoothstep, sqrt, tan, to_f32, trunc, uvec2, uvec3, uvec4, vec2, vec3,
    vec4, workgroup_barrier, workgroup_shared,
};
use crate::{Field, FieldKind, Interp, Kind, Out, Slot, Stage, Table, ValueTy};

#[repr(C)]
#[derive(Copy, Clone, crate::Pod)]
struct Globals {
    view: Vec4,
    tint: Vec4,
}

#[repr(C)]
#[derive(Copy, Clone, crate::Pod)]
struct Inst {
    rect: Vec4,
    info: UVec4,
}

#[derive(Copy, Clone, crate::Varyings)]
struct V {
    uv: Vec2,
    pos: Position,
    id: Flat<u32>,
    edge: Linear<Vec2>,
}

#[crate::vertex]
fn quad_vs(vid: VertexIndex, iid: InstanceIndex, g: &Globals, insts: &[Inst]) -> V {
    let r = insts[crate::usize_from_u32(iid.get())].rect;
    let c = vec2(to_f32(vid.get() & 1), to_f32(vid.get() >> 1));
    let p = r.xy() + c * r.zw();
    V {
        uv: c,
        pos: Position(vec4(p.x / g.view.x, p.y / g.view.y, 0.0, 1.0)),
        id: Flat(iid.get()),
        edge: Linear(c),
    }
}

#[crate::fragment]
fn quad_fs(
    v: V,
    insts: &[Inst],
    g: &Globals,
    tex: &Texture2d,
    smp: &Sampler,
    mask: &Texture2d,
) -> Vec4 {
    let _ = (insts, tex, smp, mask);
    g.tint * v.uv.x
}

/// Slots are counted per entry point and per table, in parameter order; built-ins and the
/// varyings take none. This is the rule the host binds by and the device backend numbers by.
#[test]
fn slots_count_per_entry_and_table_in_parameter_order() {
    let slot = |table, index| Slot { table, index };
    let none = slot(Table::None, 0);
    assert_eq!(quad_vs::vid, none);
    assert_eq!(quad_vs::iid, none);
    assert_eq!(quad_vs::g, slot(Table::Buffer, 0));
    assert_eq!(quad_vs::insts, slot(Table::Buffer, 1));
    // The fragment stage starts again at 0: its first buffer is 0, whatever the vertex stage bound.
    assert_eq!(quad_fs::v, none);
    assert_eq!(quad_fs::insts, slot(Table::Buffer, 0));
    assert_eq!(quad_fs::g, slot(Table::Buffer, 1));
    assert_eq!(quad_fs::tex, slot(Table::Texture, 0));
    assert_eq!(quad_fs::smp, slot(Table::Sampler, 0));
    assert_eq!(quad_fs::mask, slot(Table::Texture, 1));
    assert_eq!(quad_fs::ENTRY.param("mask").map(|p| p.slot), Some(quad_fs::mask));
    assert_eq!(quad_fs::ENTRY.param("nothing"), None);
}

/// The sizes of an entry's storage buffers go in the buffer slot after its last buffer, and an
/// entry without a storage buffer has none.
#[test]
fn storage_sizes_take_the_next_buffer_slot() {
    assert_eq!(quad_vs::ENTRY.sizes, Some(Slot { table: Table::Buffer, index: 2 }));
    assert_eq!(quad_fs::ENTRY.sizes, Some(Slot { table: Table::Buffer, index: 2 }));
    assert_eq!(uniform_only_fs::ENTRY.sizes, None);
}

#[crate::fragment]
fn uniform_only_fs(v: V, g: &Globals) -> Vec4 {
    g.tint * v.uv.y
}

/// Each parameter's kind comes from its type: `&T` a uniform of T's size, `&[T]` storage of T's
/// stride, the built-ins and the varyings as themselves.
#[test]
fn kinds_come_from_the_types() {
    let kinds: Vec<Kind> = quad_vs::ENTRY.params.iter().map(|p| p.kind).collect();
    assert_eq!(
        kinds,
        [
            Kind::VertexIndex,
            Kind::InstanceIndex,
            Kind::Uniform { size: 32 },
            Kind::Storage { stride: 32 }
        ]
    );
    assert_eq!(quad_vs::ENTRY.stage, Stage::Vertex);
    assert_eq!(quad_fs::ENTRY.stage, Stage::Fragment);
    assert_eq!(quad_fs::ENTRY.out, Out::Color);
    assert_eq!(quad_fs::ENTRY.params[0].kind, Kind::Varyings(<V as crate::Varyings>::FIELDS));
}

/// Locations go to the values in field order, skipping the position; interpolation is the type.
#[test]
fn varyings_locations_skip_the_position() {
    let f = <V as crate::Varyings>::FIELDS;
    let value = |ty, interp| FieldKind::Value { ty, interp };
    assert_eq!(
        f,
        [
            Field {
                name: "uv",
                kind: value(ValueTy::Vec2, Interp::Perspective),
                location: Some(0)
            },
            Field { name: "pos", kind: FieldKind::Position, location: None },
            Field { name: "id", kind: value(ValueTy::U32, Interp::Flat), location: Some(1) },
            Field { name: "edge", kind: value(ValueTy::Vec2, Interp::Linear), location: Some(2) },
        ]
    );
    assert_eq!(quad_vs::ENTRY.out, Out::Varyings(f));
}

/// The entry points run on the host as plain Rust: the vertex stage's corner lands where the
/// instance's rect says.
#[test]
fn a_vertex_stage_runs_on_the_host() {
    let g = Globals { view: vec4(100.0, 50.0, 0.0, 0.0), tint: Vec4::splat(1.0) };
    let insts = [Inst { rect: vec4(10.0, 5.0, 20.0, 10.0), info: UVec4::default() }];
    let v = quad_vs(VertexIndex(3), InstanceIndex(0), &g, &insts);
    assert_eq!(v.pos.0, vec4(0.3, 0.3, 0.0, 1.0));
    assert_eq!(*v.id, 0);
    assert_eq!(v.uv, vec2(1.0, 1.0));
}

/// `smoothstep` is 0 and 1 at and past its edges, never leaves 0 to 1, and never decreases;
/// `lerp` is exact at its ends.
#[test]
fn smoothstep_and_lerp_keep_their_ends() {
    blaze_sim::check(Config::DEFAULT, |tape| {
        let e0 = tape.f32_in(-100.0..=100.0, "e0");
        let e1 = e0 + tape.f32_in(1e-3..=100.0, "e1 past e0");
        let x = tape.f32_in(-300.0..=300.0, "x");
        let dx = tape.f32_in(0.0..=50.0, "dx");
        let (y, y2) = (smoothstep(e0, e1, x), smoothstep(e0, e1, x + dx));
        assert!((0.0..=1.0).contains(&y), "smoothstep({e0}, {e1}, {x}) = {y}");
        assert!(y2 + 1e-6 >= y, "smoothstep decreased from {x} ({y}) to {} ({y2})", x + dx);
        assert_eq!(smoothstep(e0, e1, e0 - dx), 0.0);
        assert_eq!(smoothstep(e0, e1, e1 + dx), 1.0);
        let (a, b) = (tape.f32_in(-1e3..=1e3, "a"), tape.f32_in(-1e3..=1e3, "b"));
        assert_eq!(lerp(a, b, 0.0), a);
        assert_eq!(lerp(vec3(a, b, a), vec3(b, a, b), 0.0), vec3(a, b, a));
    });
}

/// `asuint` is the bit pattern: bit 31 the sign (set for -0, which `<` can't see), the exponent and
/// mantissa below it, so it round-trips through `f32::from_bits` exactly.
#[test]
fn asuint_is_the_bits() {
    blaze_sim::check(Config::DEFAULT, |tape| {
        // Any `f32` but NaN: the infinities stay in.
        let x = tape.f32("x");
        tape.assume(!x.is_nan());
        let u = asuint(x);
        assert_eq!(f32::from_bits(u), x);
        assert_eq!(u >> 31, u32::from(x.is_sign_negative()), "{x}'s sign bit");
        assert_eq!(asuint(1.0), 127 << 23);
        assert_eq!(asuint(-0.0) >> 31, 1);
        assert_eq!(asuint(0.0), 0);
    });
}

/// `frac` is what `floor` leaves, 0 to 1 also for negatives; `sign` is -1, 0 or 1 and 0 at 0 and
/// NaN (where `signum` would say 1 and NaN), per component on a vector.
#[test]
fn frac_and_sign_match_gpu_semantics() {
    blaze_sim::check(Config::DEFAULT, |tape| {
        let x = tape.f32_in(-1e4..=1e4, "x");
        let f = frac(x);
        assert!((0.0..=1.0).contains(&f), "frac({x}) = {f}");
        assert_eq!(x - f, x.floor());
        assert_eq!(frac(-0.25), 0.75);
        let s = sign(x);
        assert_eq!(
            s,
            if x > 0.0 {
                1.0
            } else if x < 0.0 {
                -1.0
            } else {
                0.0
            }
        );
        assert_eq!((sign(0.0), sign(-0.0), sign(f32::NAN)), (0.0, 0.0, 0.0));
        assert_eq!(vec3(x, 0.0, -2.0).sign(), vec3(s, 0.0, -1.0));
    });
}

/// `lerp` with a vector `t` blends each component by its own `t`, as the scalar `lerp` would.
#[test]
fn lerp_by_a_vector_is_per_component() {
    blaze_sim::check(Config::DEFAULT, |tape| {
        let a = vec2(tape.f32_in(-1e3..=1e3, "a.x"), tape.f32_in(-1e3..=1e3, "a.y"));
        let b = vec2(tape.f32_in(-1e3..=1e3, "b.x"), tape.f32_in(-1e3..=1e3, "b.y"));
        let t = vec2(tape.f32_in(0.0..=1.0, "t.x"), tape.f32_in(0.0..=1.0, "t.y"));
        assert_eq!(lerp(a, b, t), vec2(lerp(a.x, b.x, t.x), lerp(a.y, b.y, t.y)));
        assert_eq!(lerp(a, b, vec2(0.0, 0.0)), a);
    });
}

/// Float to integer vectors go toward zero (`int2(v)`), back exactly; `clamp` on an integer
/// vector is `max(lo)` then `min(hi)`, so an empty range gives `hi`, matching GPU semantics.
#[test]
fn integer_vectors_convert_and_clamp() {
    assert_eq!(vec2(1.9, -1.9).as_ivec2(), ivec2(1, -1));
    assert_eq!(vec2(-0.5, 0.5).floor().as_ivec2(), ivec2(-1, 0));
    assert_eq!(ivec2(3, -4).as_vec2(), vec2(3.0, -4.0));
    assert_eq!(ivec2(-3, 9).clamp(ivec2(0, 0), ivec2(5, 5)), ivec2(0, 5));
    assert_eq!(ivec2(2, 2).clamp(ivec2(0, 0), ivec2(-1, -1)), ivec2(-1, -1));
    let r = ivec4(1, 2, 3, 4);
    assert_eq!((r.xy(), r.zw(), r.xy().yx()), (ivec2(1, 2), ivec2(3, 4), ivec2(2, 1)));
    assert_eq!(vec2(1.0, 2.0).extend(3.0).extend(4.0), vec4(1.0, 2.0, 3.0, 4.0));
    assert_eq!(core::mem::size_of::<IVec4>(), 16);
}

#[repr(C)]
#[derive(Copy, Clone, crate::Pod)]
struct Lamp {
    o: Vec4,
    light: Vec4,
}

/// A ray-traced lighting kernel shape: a uniform, the TLAS, read-only storage, and storage it writes.
#[crate::kernel(threads = (8, 8))]
fn light_cs(
    t: Thread,
    view: &Globals,
    scene: &Tlas,
    lamps: &[Lamp],
    cells: &[UVec2],
    acc: &RawOut<UVec2>,
) {
    let _ = (t, view, scene, lamps, cells, acc);
}

#[crate::kernel(threads = 64)]
fn flat_cs(t: Thread, out: &RawOut<u32>) {
    let _ = (t, out);
}

/// A kernel's buffers, the TLAS among them, take buffer slots in parameter order (wgpu's Metal
/// backend counts an acceleration structure with the buffers); its Thread takes none; and its
/// RawOut counts as storage, so the sizes buffer follows the last buffer.
#[test]
fn a_kernels_buffers_and_tlas_count_together() {
    let slot = |table, index| Slot { table, index };
    assert_eq!(light_cs::t, slot(Table::None, 0));
    assert_eq!(light_cs::view, slot(Table::Buffer, 0));
    assert_eq!(light_cs::scene, slot(Table::Buffer, 1));
    assert_eq!(light_cs::lamps, slot(Table::Buffer, 2));
    assert_eq!(light_cs::cells, slot(Table::Buffer, 3));
    assert_eq!(light_cs::acc, slot(Table::Buffer, 4));
    assert_eq!(light_cs::ENTRY.sizes, Some(slot(Table::Buffer, 5)));
    // A RawOut alone is storage too.
    assert_eq!(flat_cs::out, slot(Table::Buffer, 0));
    assert_eq!(flat_cs::ENTRY.sizes, Some(slot(Table::Buffer, 1)));
}

/// `threads` is the workgroup's size, an axis left out 1; a kernel returns nothing.
#[test]
fn a_kernel_is_compute_with_its_threads() {
    assert_eq!(light_cs::ENTRY.stage, Stage::Compute { x: 8, y: 8, z: 1 });
    assert_eq!(light_cs::ENTRY.threads(), Some([8, 8, 1]));
    assert_eq!(flat_cs::ENTRY.threads(), Some([64, 1, 1]));
    assert_eq!(quad_fs::ENTRY.threads(), None);
    assert_eq!(light_cs::ENTRY.out, Out::Nothing);
    let kinds: Vec<Kind> = light_cs::ENTRY.params.iter().map(|p| p.kind).collect();
    assert_eq!(
        kinds,
        [
            Kind::Thread,
            Kind::Uniform { size: 32 },
            Kind::Tlas,
            Kind::Storage { stride: 32 },
            Kind::Storage { stride: 8 },
            Kind::RawOut { stride: 8 },
        ]
    );
}

/// What `check` refuses, each next to the same shape it accepts; the macros evaluate it in a
/// const, so each of these is a compile error with this message.
#[test]
fn check_refuses_what_a_stage_may_not_take() {
    use crate::{EntryDesc, ParamDesc, check, layout};
    fn refusal(e: EntryDesc) -> Option<&'static str> {
        check(&e).err()
    }
    const fn parameter(name: &'static str, kind: Kind) -> [ParamDesc; 1] {
        match layout([name], [kind]) {
            Ok(params) => params,
            Err(_) => panic!("invalid test layout"),
        }
    }
    static ONE: [ParamDesc; 1] = parameter("t", Kind::Thread);
    static RAW: [ParamDesc; 1] = parameter("out", Kind::RawOut { stride: 4 });
    static VID: [ParamDesc; 1] = parameter("vid", Kind::VertexIndex);
    let kernel = |x, y, z, params: &'static [ParamDesc], out| EntryDesc {
        name: "k",
        stage: Stage::Compute { x, y, z },
        params,
        out,
        sizes: crate::sizes_slot(params),
    };
    let fragment = |params: &'static [ParamDesc]| EntryDesc {
        name: "f",
        stage: Stage::Fragment,
        params,
        out: Out::Color,
        sizes: crate::sizes_slot(params),
    };
    // Positive controls.
    assert_eq!(refusal(kernel(32, 32, 1, &ONE, Out::Nothing)), None);
    assert_eq!(refusal(kernel(1, 1, 1, &RAW, Out::Nothing)), None);
    // Workgroup bounds.
    assert!(
        refusal(kernel(32, 33, 1, &ONE, Out::Nothing))
            .is_some_and(|msg| msg.contains("at most 1024 threads"))
    );
    assert!(
        refusal(kernel(8, 0, 1, &ONE, Out::Nothing))
            .is_some_and(|msg| msg.contains("at least one thread"))
    );
    // What a kernel returns and takes.
    assert!(
        refusal(kernel(8, 8, 1, &ONE, Out::Color))
            .is_some_and(|msg| msg.contains("a kernel returns nothing"))
    );
    assert!(
        refusal(kernel(8, 8, 1, &VID, Out::Nothing))
            .is_some_and(|msg| msg.contains("its identity is a Thread"))
    );
    // What only a kernel takes.
    assert!(refusal(fragment(&ONE)).is_some_and(|msg| msg.contains("only a kernel")));
    assert!(refusal(fragment(&RAW)).is_some_and(|msg| msg.contains("only a kernel")));
    assert_eq!(refusal(fragment(&[])), None);
    let vertex_nothing =
        EntryDesc { name: "v", stage: Stage::Vertex, params: &[], out: Out::Nothing, sizes: None };
    assert!(refusal(vertex_nothing).is_some_and(|msg| msg.contains("a vertex stage returns")));
}

/// Every half but the NaNs goes to an `f32` and back to itself, and the ones on either side of
/// it in the `f32`s round as Metal does: to the nearest, ties to even.
#[test]
fn halves_round_trip_and_round_to_even() {
    for h in 0u32..=0xffff {
        let nan = (h >> 10) & 0x1f == 0x1f && h & 0x3ff != 0;
        let x = f16tof32(h);
        if nan {
            assert!(
                x.is_nan() && f32tof16(x) & 0x7c00 == 0x7c00 && f32tof16(x) & 0x3ff != 0,
                "{h:#06x}"
            );
        } else {
            assert_eq!(f32tof16(x), h, "{h:#06x} through {x}");
        }
    }
    let one_ulp = 2f32.powi(-10);
    assert_eq!(f32tof16(1.0), 0x3c00);
    assert_eq!(f32tof16(1.0 + one_ulp / 2.0), 0x3c00, "a tie to the even 1.0");
    assert_eq!(f32tof16(1.0 + 1.5 * one_ulp), 0x3c02, "a tie to the even 1 + 2 ulp");
    assert_eq!(f32tof16(65504.0), 0x7bff);
    assert_eq!(f32tof16(65519.0), 0x7bff);
    assert_eq!(f32tof16(65520.0), 0x7c00, "a tie past the largest half is infinity");
    assert_eq!(f32tof16(2f32.powi(-24)), 0x0001);
    assert_eq!(f32tof16(2f32.powi(-25)), 0x0000, "a tie to the even 0");
    assert_eq!(f32tof16(1.5 * 2f32.powi(-25)), 0x0001);
    assert_eq!(f32tof16(-0.0), 0x8000);
    assert_eq!(f32tof16(f32::INFINITY), 0x7c00);
    assert_eq!(f16tof32(0x1_3c00), 1.0, "the bits above 16 are ignored");
}

/// Any `f32` in a half's range comes back within half a half's ulp of itself.
#[test]
fn f32tof16_is_the_nearest_half() {
    blaze_sim::check(Config::DEFAULT, |tape| {
        let x = tape.f32_in(-65504.0..=65504.0, "x");
        let back = f16tof32(f32tof16(x));
        // The gap between halves at x: 2^(e - 10) for a normal, 2^-24 for a subnormal.
        let e = x.abs().log2().floor().max(-14.0);
        let ulp = 2f32.powf(e - 10.0);
        assert!((back - x).abs() <= ulp / 2.0, "{x} came back as {back} (ulp {ulp})");
    });
}

/// A Thread gives back the ids the kernel ABI made it with.
#[test]
fn a_kernel_thread_reads_its_ids() {
    let t = Thread::new_for_tests(uvec3(3, 4, 0), uvec3(3, 4, 0), uvec3(0, 0, 0));
    assert_eq!(
        (t.global().xy(), t.local(), t.group()),
        (uvec2(3, 4), uvec3(3, 4, 0), uvec3(0, 0, 0))
    );
}

// ---------------------------------------------------------------------------
// SOTA Upgrade Tests: pure proc_macro, #![no_std] math, matrices, Pod bytes,
// WGSL layout, safe compute, CPU simulator, RayQuery, 2x2 quads, MSL & WGSL IR
// ---------------------------------------------------------------------------

#[repr(transparent)]
#[derive(Copy, Clone, Debug, PartialEq, crate::Pod)]
struct TransparentPod(Vec4);

#[repr(C, align(16))]
#[derive(Copy, Clone, Debug, PartialEq, crate::Pod)]
struct AlignedPod {
    m: Mat4,
    v: Vec4,
}

#[repr(C)]
#[derive(Copy, Clone, Debug, PartialEq, crate::Pod)]
struct UnitPod;

#[repr(C)]
#[derive(Copy, Clone, crate::Pod)]
struct TuplePod([u8; 0], u32, u32);

#[test]
fn tuple_pod_has_no_bytes_between_words() {
    use crate::Pod as _;
    let value = TuplePod([], 7, 11);
    let bytes = value.as_bytes();
    assert_eq!(bytes.len(), 8);
    assert_eq!(&bytes[..4], &7u32.to_ne_bytes());
    assert_eq!(&bytes[4..], &11u32.to_ne_bytes());
}

#[test]
fn output_partitions_exclude_duplicate_rows_and_planes() {
    let mut data = [3u32];
    let raw = RawOut::from_slice(&mut data);
    let out = crate::compute::Out::new(raw);
    let alias = crate::compute::Out::new(raw);
    let zero = uvec3(0, 0, 0);
    let first = Thread::new_for_tests(zero, zero, zero);
    out.write(&first, 7);
    assert_eq!(alias.read(&first), Some(7));
    for pos in [uvec3(0, 1, 0), uvec3(0, 0, 1)] {
        let t = Thread::new_for_tests(pos, zero, pos);
        assert!(!out.try_write(&t, 11));
        if pos.z != 0 {
            assert!(!out.write_2d(&t, 1, 1, 13));
            assert!(!out.write_tile(&t, Tiles::<1, 1>::new(), 0, 0, 1, 1, 17));
        }
    }
    assert_eq!(data, [7]);
}

#[test]
fn higher_rows_cannot_overwrite_first_row() {
    let mut data = [0u32];
    let zero = uvec3(0, 0, 0);
    let row = Thread::new_for_tests(uvec3(0, 1, 0), zero, zero);
    assert!(!crate::compute::Out::from_slice(&mut data).write(&row, 1));
    assert_eq!(data, [0]);
}

#[test]
fn higher_planes_cannot_read_first_row() {
    let mut data = [0u32];
    let zero = uvec3(0, 0, 0);
    let plane = Thread::new_for_tests(uvec3(0, 0, 1), zero, zero);
    assert_eq!(crate::compute::Out::from_slice(&mut data).read(&plane), None);
}

#[test]
fn higher_rows_cannot_reuse_first_row_chunks() {
    let mut data = [0u32];
    let zero = uvec3(0, 0, 0);
    let row = Thread::new_for_tests(uvec3(0, 1, 0), zero, zero);
    assert!(!crate::compute::Out::from_slice(&mut data).write_chunk(&row, Chunks::<1>::new(), 0, 1));
    assert_eq!(data, [0]);
}

#[derive(Copy, Clone, Debug, crate::Varyings)]
struct IntVaryings {
    pos: Position,
    u2: Flat<UVec2>,
    u3: Flat<UVec3>,
    i3: Flat<IVec3>,
    i4: Flat<IVec4>,
}

#[crate::kernel(threads = (16,))]
fn tuple_1d_cs(mut t: Thread, out: &RawOut<u32>) {
    let idx = t.global().x;
    let _ = &mut t;
    let view = crate::compute::Out::new(out);
    view.try_write(&t, idx * 3 + 1);
}

#[crate::kernel(threads = (4, 4, 2))]
fn tuple_3d_cs(t: Thread, out: &RawOut<UVec3>) {
    let g = t.global();
    let idx = crate::usize_from_u32((g.z * 4 + g.y) * 4 + g.x);
    if idx < out.len() {
        // SAFETY: This test launches a single 4×4×2 group, so the checked
        // row-major index is unique across all 32 lanes.
        unsafe { out.write(idx, g) };
    }
}

#[crate::fragment]
fn sampled_fs(v: V, tex: &Texture2d, smp: &Sampler) -> Vec4 {
    tex.sample(smp, v.uv)
}

#[test]
fn pure_proc_macros_handle_all_forms() {
    assert_eq!(tuple_1d_cs::ENTRY.threads(), Some([16, 1, 1]));
    assert_eq!(tuple_3d_cs::ENTRY.threads(), Some([4, 4, 2]));
    assert_eq!(tuple_1d_cs::t, Slot { table: Table::None, index: 0 });
    assert_eq!(tuple_1d_cs::out, Slot { table: Table::Buffer, index: 0 });
    assert_eq!(core::mem::size_of::<TransparentPod>(), 16);
    assert_eq!(core::mem::size_of::<AlignedPod>(), 80);
    assert_eq!(core::mem::size_of::<UnitPod>(), 0);

    let f = <IntVaryings as crate::Varyings>::FIELDS;
    assert_eq!(f.len(), 5);
    assert_eq!(f[0].location, None);
    assert_eq!(
        f[1],
        Field {
            name: "u2",
            kind: FieldKind::Value { ty: ValueTy::UVec2, interp: Interp::Flat },
            location: Some(0)
        }
    );
    assert_eq!(
        f[2],
        Field {
            name: "u3",
            kind: FieldKind::Value { ty: ValueTy::UVec3, interp: Interp::Flat },
            location: Some(1)
        }
    );
    assert_eq!(
        f[3],
        Field {
            name: "i3",
            kind: FieldKind::Value { ty: ValueTy::IVec3, interp: Interp::Flat },
            location: Some(2)
        }
    );
    assert_eq!(
        f[4],
        Field {
            name: "i4",
            kind: FieldKind::Value { ty: ValueTy::IVec4, interp: Interp::Flat },
            location: Some(3)
        }
    );

    // Non-flat integer varying (e.g. UVec2 / IVec3 / IVec4) must be refused by `layout_fields`.
    for ty in [ValueTy::UVec2, ValueTy::UVec3, ValueTy::IVec3, ValueTy::IVec4] {
        let res = crate::layout_fields(["v"], [FieldKind::Value { ty, interp: Interp::Perspective }]);
        assert!(res.is_err(), "{ty:?} without Flat must be rejected");
    }
}

#[test]
fn wgsl_flat_bindings_match_entry_desc() {
    // quad_vs(vid, iid, g, insts) -> resources at params 2, 3; sizes at binding 2.
    assert_eq!(quad_vs::ENTRY.wgsl_binding(0), None);
    assert_eq!(quad_vs::ENTRY.wgsl_binding(1), None);
    assert_eq!(quad_vs::ENTRY.wgsl_binding(2), Some((0, 0)));
    assert_eq!(quad_vs::ENTRY.wgsl_binding(3), Some((0, 1)));
    assert_eq!(quad_vs::ENTRY.wgsl_binding(4), None);
    assert_eq!(quad_vs::ENTRY.wgsl_sizes_binding(), Some((0, 2)));

    // quad_fs(v, insts, g, tex, smp, mask) -> 5 resources across Buffer/Texture/Sampler flattened to 0..=4; sizes at 5.
    assert_eq!(quad_fs::ENTRY.wgsl_binding(0), None);
    assert_eq!(quad_fs::ENTRY.wgsl_binding(1), Some((0, 0)));
    assert_eq!(quad_fs::ENTRY.wgsl_binding(2), Some((0, 1)));
    assert_eq!(quad_fs::ENTRY.wgsl_binding(3), Some((0, 2)));
    assert_eq!(quad_fs::ENTRY.wgsl_binding(4), Some((0, 3)));
    assert_eq!(quad_fs::ENTRY.wgsl_binding(5), Some((0, 4)));
    assert_eq!(quad_fs::ENTRY.wgsl_sizes_binding(), Some((0, 5)));

    assert_eq!(uniform_only_fs::ENTRY.wgsl_sizes_binding(), None);
    assert_eq!(light_cs::ENTRY.wgsl_binding(2), Some((0, 1))); // scene: &Tlas
    assert_eq!(light_cs::ENTRY.wgsl_sizes_binding(), Some((0, 5)));
}

#[test]
fn no_std_math_matches_std_within_tight_tolerance() {
    let close = |got: f32, want: f32, rel_tol: f32, abs_tol: f32| {
        (got - want).abs() <= abs_tol.max(rel_tol * want.abs())
    };
    blaze_sim::check(Config::DEFAULT, |tape| {
        let x = tape.f32_in(-40.0..=40.0, "x");
        assert!(close(exp(x), x.exp(), 1e-6, 1e-37), "exp({x}): {} vs {}", exp(x), x.exp());
        assert!(close(exp2(x), x.exp2(), 1e-6, 1e-37), "exp2({x}): {} vs {}", exp2(x), x.exp2());

        let pos = tape.f32_in(1e-20..=1e20, "pos");
        assert!(close(ln(pos), pos.ln(), 1e-6, 1e-6), "ln({pos}): {} vs {}", ln(pos), pos.ln());
        assert!(
            close(log2(pos), pos.log2(), 1e-6, 1e-6),
            "log2({pos}): {} vs {}",
            log2(pos),
            pos.log2()
        );
        assert!(close(sqrt(pos), pos.sqrt(), 1e-6, 1e-37), "sqrt({pos})");
        assert!(close(rsqrt(pos), 1.0 / pos.sqrt(), 1e-6, 1e-37), "rsqrt({pos})");

        let base = tape.f32_in(1e-3..=1e3, "base");
        let e = tape.f32_in(-4.0..=4.0, "exp");
        assert!(
            close(pow(base, e), base.powf(e), 2e-6, 1e-6),
            "pow({base}, {e}): {} vs {}",
            pow(base, e),
            base.powf(e)
        );

        let ang = tape.f32_in(-1000.0..=1000.0, "ang");
        assert!(
            close(sin(ang), ang.sin(), 1e-6, 1e-6),
            "sin({ang}): {} vs {}",
            sin(ang),
            ang.sin()
        );
        assert!(
            close(cos(ang), ang.cos(), 1e-6, 1e-6),
            "cos({ang}): {} vs {}",
            cos(ang),
            ang.cos()
        );
        if ang.cos().abs() > 1e-2 {
            assert!(
                close(tan(ang), ang.tan(), 2e-6, 1e-5),
                "tan({ang}): {} vs {}",
                tan(ang),
                ang.tan()
            );
        }

        let ay = tape.f32_in(-100.0..=100.0, "ay");
        let ax = tape.f32_in(-100.0..=100.0, "ax");
        if ay != 0.0 || ax != 0.0 {
            assert!(close(atan2(ay, ax), ay.atan2(ax), 1e-6, 1e-6), "atan2({ay}, {ax})");
        }

        let f = tape.f32_in(-1e4..=1e4, "f");
        assert_eq!(abs(f), f.abs());
        assert_eq!(floor(f), f.floor());
        assert_eq!(ceil(f), f.ceil());
        assert_eq!(round(f), f.round());
        assert_eq!(trunc(f), f.trunc());
        assert_eq!(fract(f), frac(f));
        assert_eq!(fma(f, 1.5, -2.25), f.mul_add(1.5, -2.25));
        assert_eq!(asfloat(asuint(f)), f);
        assert_eq!(asint(f), i32::from_ne_bytes(f.to_ne_bytes()));
    });

    // Edge cases
    assert_eq!(pow(-2.0, 3.0), -8.0);
    assert_eq!(pow(-2.0, 2.0), 4.0);
    assert!(pow(-2.0, 0.5).is_nan());
    assert_eq!(pow(0.0, 0.0), 1.0);
    assert_eq!(exp(0.0), 1.0);
    assert_eq!(ln(1.0), 0.0);
    assert_eq!(log2(1.0), 0.0);
    assert_eq!(log2(0.0), f32::NEG_INFINITY);
    assert!(ln(-1.0).is_nan());
    assert_eq!(atan2(0.0, 1.0), 0.0);
    assert!((atan2(1.0, 0.0) - core::f32::consts::FRAC_PI_2).abs() < 1e-6);
    assert!((atan2(-1.0, 0.0) + core::f32::consts::FRAC_PI_2).abs() < 1e-6);
    assert!((atan2(0.0, -1.0) - core::f32::consts::PI).abs() < 1e-6);
}

#[test]
fn vector_math_and_bitwise_ops_work() {
    assert_eq!(cross(vec3(1.0, 0.0, 0.0), vec3(0.0, 1.0, 0.0)), vec3(0.0, 0.0, 1.0));
    assert!((distance(vec3(1.0, 2.0, 3.0), vec3(4.0, 6.0, 3.0)) - 5.0).abs() < 1e-6);

    // Reflect downward diagonal ray off +Y normal.
    let i = normalize(vec3(1.0, -1.0, 0.0));
    let n = vec3(0.0, 1.0, 0.0);
    let r = reflect(i, n);
    assert!((r - normalize(vec3(1.0, 1.0, 0.0))).length() < 1e-6);

    // Refract normal incidence passes straight through; grazing internal reflection returns zero.
    let straight = refract(vec3(0.0, -1.0, 0.0), n, 0.75);
    assert!((straight - vec3(0.0, -1.0, 0.0)).length() < 1e-6);
    let tir = refract(normalize(vec3(0.99, -0.1, 0.0)), n, 2.0);
    assert_eq!(tir, Vec3::splat(0.0));

    assert_eq!(faceforward(n, vec3(0.0, -1.0, 0.0), n), n);
    assert_eq!(faceforward(n, vec3(0.0, 1.0, 0.0), n), -n);

    // Integer vectors & bitwise ops
    let a = uvec3(0b1100, 0b1010, 0b0011);
    let b = uvec3(0b1010, 0b0011, 0b1111);
    assert_eq!(a & b, uvec3(0b1000, 0b0010, 0b0011));
    assert_eq!(a | b, uvec3(0b1110, 0b1011, 0b1111));
    assert_eq!(a ^ b, uvec3(0b0110, 0b1001, 0b1100));
    assert_eq!(a << 1u32, uvec3(0b11000, 0b10100, 0b00110));
    assert_eq!(a >> 1u32, uvec3(0b0110, 0b0101, 0b0001));

    let iv = ivec3(1, -2, 3);
    assert_eq!(
        (-iv, iv.xy(), iv.extend(4), iv.as_vec3()),
        (ivec3(-1, 2, -3), ivec2(1, -2), ivec4(1, -2, 3, 4), vec3(1.0, -2.0, 3.0))
    );
    assert_eq!(core::mem::size_of::<IVec3>(), 12);
}

#[test]
fn matrices_and_pod_byte_views() -> Result<(), &'static str> {
    // Mat2 rotation & inverse
    let r2 = Mat2::from_angle(core::f32::consts::FRAC_PI_2);
    let v2 = r2 * vec2(1.0, 0.0);
    assert!((v2 - vec2(0.0, 1.0)).length() < 1e-6);
    let inv2 = r2.inverse().ok_or("rotation is invertible")?;
    let prod2 = r2 * inv2;
    assert!((prod2.cols[0] - Mat2::IDENTITY.cols[0]).length() < 1e-6);
    assert!((prod2.cols[1] - Mat2::IDENTITY.cols[1]).length() < 1e-6);
    assert_eq!(Mat2::ZERO.inverse(), None);

    // Mat3 determinant & inverse
    let m3 = Mat3::from_cols(vec3(2.0, 1.0, 0.0), vec3(0.0, 3.0, 1.0), vec3(1.0, 0.0, 2.0));
    assert!((m3.determinant() - 13.0).abs() < 1e-5);
    let inv3 = m3.inverse().ok_or("m3 invertible")?;
    let id3 = m3 * inv3;
    for i in 0..3 {
        assert!((id3.cols[i] - Mat3::IDENTITY.cols[i]).length() < 1e-5);
    }

    // Mat4 translation * scale, look_at, perspective, inverse
    let m4 = Mat4::from_translation(vec3(3.0, -4.0, 5.0)) * Mat4::from_scale(vec3(2.0, 3.0, 4.0));
    let p = m4 * vec4(1.0, 1.0, 1.0, 1.0);
    assert_eq!(p, vec4(5.0, -1.0, 9.0, 1.0));
    let inv4 = m4.inverse().ok_or("affine matrix invertible")?;
    let back = inv4 * p;
    assert!((back - vec4(1.0, 1.0, 1.0, 1.0)).length() < 1e-5);
    assert_eq!(Mat4::ZERO.inverse(), None);

    let persp = Mat4::perspective_rh(core::f32::consts::FRAC_PI_2, 1.0, 1.0, 100.0);
    let near_pt = persp * vec4(0.0, 0.0, -1.0, 1.0);
    assert!((near_pt.z / near_pt.w).abs() < 1e-5, "near plane maps to z=0");
    let far_pt = persp * vec4(0.0, 0.0, -100.0, 1.0);
    assert!((far_pt.z / far_pt.w - 1.0).abs() < 1e-5, "far plane maps to z=1");

    let view = Mat4::look_at_rh(vec3(0.0, 0.0, 5.0), vec3(0.0, 0.0, 0.0), vec3(0.0, 1.0, 0.0));
    let origin_view = view * vec4(0.0, 0.0, 0.0, 1.0);
    assert!((origin_view - vec4(0.0, 0.0, -5.0, 1.0)).length() < 1e-5);

    // Pod::as_bytes, from_bytes (checked size & align), from_bytes_copy
    use crate::Pod as _;
    assert_eq!(core::mem::size_of::<Mat2>(), 16);
    assert_eq!(core::mem::size_of::<Mat3>(), 36);
    assert_eq!(core::mem::size_of::<Mat4>(), 64);
    let g = Globals { view: vec4(1.0, 2.0, 3.0, 4.0), tint: vec4(0.5, 0.25, 0.75, 1.0) };
    let bytes = g.as_bytes();
    assert_eq!(bytes.len(), 32);
    let borrowed = Globals::from_bytes(bytes).ok_or("aligned slice of exact size")?;
    assert_eq!(borrowed.view, g.view);
    assert_eq!(borrowed.tint, g.tint);
    assert!(Globals::from_bytes(&bytes[..31]).is_none());

    // Deliberately misaligned buffer (offset +1 from 16-byte alignment): from_bytes returns None, from_bytes_copy succeeds!
    #[repr(align(16))]
    struct AlignedBuf([u8; 36]);
    let mut unaligned = AlignedBuf([0u8; 36]);
    unaligned.0[1..33].copy_from_slice(bytes);
    assert!(Globals::from_bytes(&unaligned.0[1..33]).is_none());
    let copied = Globals::from_bytes_copy(&unaligned.0[1..33]).ok_or("unaligned copy succeeds")?;
    assert_eq!(copied.view, g.view);
    assert_eq!(copied.tint, g.tint);
    Ok(())
}

#[test]
fn cpu_compute_dispatch_runs_gpu_kernel_and_checks_launches() -> Result<(), crate::LaunchError> {
    // 1. Run an actual `#[gpu::kernel]` function on CPU with Grid::cover!
    let mut buf = [0u32; 25];
    let grid = Grid::cover(to_u32(buf.len()), 16);
    let raw = RawOut::from_slice(&mut buf);
    crate::cpu::dispatch_compute(grid, |t| tuple_1d_cs(t, raw))?;
    for (i, &val) in buf.iter().enumerate() {
        assert_eq!(val, to_u32(i) * 3 + 1);
    }

    // 2. Run 3D kernel on CPU.
    let mut buf3d = [UVec3::default(); 32];
    let grid3d = Grid::new(uvec3(1, 1, 1), uvec3(4, 4, 2));
    let proof = crate::check_launch(&tuple_3d_cs::ENTRY, grid3d, buf3d.len())?;
    assert_eq!(proof.output_len(), 32);
    let raw3d = RawOut::from_slice(&mut buf3d);
    crate::cpu::dispatch_compute(grid3d, |t| tuple_3d_cs(t, raw3d))?;
    assert_eq!(buf3d[0], uvec3(0, 0, 0));
    assert_eq!(buf3d[31], uvec3(3, 3, 1));

    // 3. check_launch error cases
    assert_eq!(
        crate::check_launch(&quad_vs::ENTRY, grid3d, 32),
        Err(crate::LaunchError::NotComputeStage)
    );
    assert_eq!(
        crate::check_launch(&tuple_3d_cs::ENTRY, Grid::new(uvec3(1, 1, 1), uvec3(8, 1, 1)), 32),
        Err(crate::LaunchError::WorkgroupMismatch { expected: [4, 4, 2], got: [8, 1, 1] })
    );
    assert_eq!(
        crate::check_launch(&tuple_3d_cs::ENTRY, grid3d, 10),
        Err(crate::LaunchError::OutputTooSmall { required: 32, actual: 10 })
    );
    assert_eq!(
        crate::check_launch_grid(Grid::new(uvec3(1, 1, 1), uvec3(32, 33, 1)), 2000),
        Err(crate::LaunchError::TooManyThreadsPerGroup { got: 1056, max: crate::MAX_THREADS })
    );

    // 4. Chunks<4> and Tiles<2, 2> safe disjoint views
    let mut chunk_buf = [0u32; 16];
    let chunks = Chunks::<4>::new();
    let cgrid = Grid::new(uvec3(1, 1, 1), uvec3(4, 1, 1));
    assert_eq!(chunks.required_len(cgrid), Some(16));
    {
        let out = crate::compute::Out::from_slice(&mut chunk_buf);
        crate::cpu::dispatch_compute(cgrid, |t| {
            for k in 0..4 {
                out.write_chunk(&t, chunks, k, t.global().x * 10 + to_u32(k));
            }
        })?;
    }
    assert_eq!(chunk_buf, [0, 1, 2, 3, 10, 11, 12, 13, 20, 21, 22, 23, 30, 31, 32, 33]);

    let mut tile_buf = [0u32; 16];
    let tiles = Tiles::<2, 2>::new();
    let tgrid = Grid::cover_2d(2, 2, uvec2(2, 2)); // 2x2 threads, each owning a 2x2 tile -> 4x4 image
    {
        let out = crate::compute::Out::from_slice(&mut tile_buf);
        crate::cpu::dispatch_compute(tgrid, |t| {
            let tid = t.global().y * 2 + t.global().x + 1;
            for ly in 0..2 {
                for lx in 0..2 {
                    assert!(out.write_tile(&t, tiles, lx, ly, 4, 4, tid));
                }
            }
        })?;
    }
    assert_eq!(tile_buf, [1, 1, 2, 2, 1, 1, 2, 2, 3, 3, 4, 4, 3, 3, 4, 4]);
    Ok(())
}

#[test]
fn phased_shared_memory_runs_workgroup_barrier_deterministically() -> Result<(), crate::LaunchError> {
    let input = [1u32, 2, 3, 4, 5, 6, 7, 8];
    let mut output = [0u32; 8];
    let shared = SharedMem::<u32, 8>::new(0);
    let grid = Grid::new(uvec3(1, 1, 1), uvec3(8, 1, 1));
    {
        let out = crate::compute::Out::from_slice(&mut output);
        crate::cpu::dispatch_workgroup_2phase(
            grid,
            &shared,
            |t, w| {
                // Phase 1 (SharedWrite): each thread writes only its own slot.
                w.write_own(t, input[crate::usize_from_u32(t.global().x)]);
            },
            |t, r| {
                // Phase 2 (SharedRead): after barrier, every thread safely reads its neighbor!
                let lx = crate::usize_from_u32(t.local().x);
                let left = if lx > 0 { r.read(lx - 1) } else { Some(0) };
                let right = r.try_read(lx + 1).unwrap_or(0);
                let sum = left.zip(r.read(lx)).map(|(left, own)| left + own + right);
                assert!(sum.is_some_and(|value| out.write(t, value)), "missing lane at {lx}");
            },
        )?;
    }
    assert_eq!(output, [3, 6, 9, 12, 15, 18, 21, 15]);

    // Multi-pass cycle: SharedWrite -> barrier -> SharedRead -> barrier -> SharedWrite -> barrier -> SharedRead
    let t0 = Thread::new_for_tests(uvec3(0, 0, 0), uvec3(0, 0, 0), uvec3(0, 0, 0));
    let w1 = shared.begin_write();
    w1.write_own(&t0, 42);
    let r1 = w1.barrier();
    assert_eq!(r1.read(0), Some(42));
    let w2 = r1.barrier();
    w2.write_own(&t0, 99);
    let r2 = w2.barrier();
    assert_eq!(r2.read(0), Some(99));
    Ok(())
}

#[test]
fn cpu_texture2d_and_sampler_filtering_and_mips() -> Result<(), &'static str> {
    // 2x2 mip 0 + 1x1 mip 1 = 5 texels total.
    let red = vec4(1.0, 0.0, 0.0, 1.0);
    let green = vec4(0.0, 1.0, 0.0, 1.0);
    let blue = vec4(0.0, 0.0, 1.0, 1.0);
    let white = vec4(1.0, 1.0, 1.0, 1.0);
    let mip1 = vec4(0.5, 0.5, 0.5, 1.0);
    let texels = [red, green, blue, white, mip1];
    assert_eq!(crate::mip_chain_texels(2, 2, 2), Some(5));
    let tex = Texture2d::from_rgba32f_mips(2, 2, 2, &texels)?;

    // Unfiltered load + out-of-bounds zero
    assert_eq!(tex.load(ivec2(0, 0), 0), red);
    assert_eq!(tex.load(ivec2(1, 0), 0), green);
    assert_eq!(tex.load(ivec2(0, 1), 0), blue);
    assert_eq!(tex.load(ivec2(1, 1), 0), white);
    assert_eq!(tex.load(ivec2(0, 0), 1), mip1);
    assert_eq!(tex.load(ivec2(-1, 0), 0), Vec4::splat(0.0));
    assert_eq!(tex.load(ivec2(2, 0), 0), Vec4::splat(0.0));

    // Linear bilinear sampling: exact at texel center (0.25, 0.25), exact average at (0.5, 0.5).
    let smp_lin = Sampler::new(Filter::Linear, AddressMode::ClampToEdge);
    assert!((tex.sample(&smp_lin, vec2(0.25, 0.25)) - red).length() < 1e-6);
    let center = tex.sample(&smp_lin, vec2(0.5, 0.5));
    let avg = (red + green + blue + white) * 0.25;
    assert!((center - avg).length() < 1e-6, "bilinear center {center:?} vs {avg:?}");

    // Trilinear mip sampling at level 0.5 blends mip 0 and mip 1 halfway.
    let tri = tex.sample_level(&smp_lin, vec2(0.5, 0.5), 0.5);
    let expect_tri = lerp(avg, mip1, 0.5);
    assert!((tri - expect_tri).length() < 1e-6);

    // Repeat & MirroredRepeat addressing
    let smp_rep = Sampler::new(Filter::Nearest, AddressMode::Repeat);
    assert_eq!(tex.sample(&smp_rep, vec2(1.25, 0.25)), red);
    let smp_mir = Sampler::new(Filter::Nearest, AddressMode::MirroredRepeat);
    assert_eq!(tex.sample(&smp_mir, vec2(1.25, 0.25)), green); // 1.25 mirrors to 0.75 -> x=1

    // Calling a #[gpu::fragment] shader directly on CPU with HostTexture2d!
    let v = V {
        uv: vec2(0.5, 0.5),
        pos: Position::default(),
        id: Flat(0),
        edge: Linear(vec2(0.0, 0.0)),
    };
    let frag = sampled_fs(v, &tex, &smp_lin);
    assert!((frag - avg).length() < 1e-6);
    Ok(())
}

#[test]
fn cpu_tlas_and_inline_ray_query_triangles_culling_and_procedural() -> Result<(), &'static str> {
    // Two parallel triangles at z = -2 (front-facing CCW from +Z) and z = -4.
    let near_tri =
        Triangle::new(vec3(-1.0, -1.0, -2.0), vec3(1.0, -1.0, -2.0), vec3(0.0, 1.0, -2.0))
            .with_instance(1, 100)
            .with_geometry(0, 7)
            .with_mask(0x01)
            .with_opaque(false);
    let far_tri =
        Triangle::new(vec3(-2.0, -2.0, -4.0), vec3(2.0, -2.0, -4.0), vec3(0.0, 2.0, -4.0))
            .with_instance(2, 200)
            .with_geometry(1, 9)
            .with_mask(0x02)
            .with_opaque(true);
    let sphere_box = ProceduralAabb::new(vec3(-1.0, -1.0, -6.0), vec3(1.0, 1.0, -4.5))
        .with_instance(3, 300)
        .with_geometry(2, 42)
        .with_mask(0x04);

    let tris = [near_tri, far_tri];
    let aabbs = [sphere_box];
    let tlas = Tlas::from_geometry(&tris, &aabbs);

    let ray =
        Ray { origin: vec3(0.0, 0.0, 0.0), dir: vec3(0.0, 0.0, -1.0), tmin: 0.01, tmax: 100.0 };

    // 1. Opaque trace finds closest triangle (near_tri at t = 2.0).
    let hit = tlas.trace(ray, 0xFF).ok_or("hits near_tri")?;
    assert!((hit.t - 2.0).abs() < 1e-5);
    assert_eq!(
        (hit.instance_index, hit.instance_custom_index, hit.geometry_index, hit.primitive_index),
        (1, 100, 0, 7)
    );
    assert!(hit.front_face);
    // Check barycentrics reconstruct the hit point (0, 0, -2).
    let w0 = 1.0 - hit.barycentrics.x - hit.barycentrics.y;
    let pt = near_tri.v0 * w0 + near_tri.v1 * hit.barycentrics.x + near_tri.v2 * hit.barycentrics.y;
    assert!((pt - vec3(0.0, 0.0, -2.0)).length() < 1e-5);

    // 2. Mask filtering selects only far_tri.
    let hit_far = tlas.trace(ray, 0x02).ok_or("hits far_tri")?;
    assert!((hit_far.t - 4.0).abs() < 1e-5);
    assert_eq!(hit_far.instance_custom_index, 200);
    assert!(tlas.occluded(ray, 0x02));
    assert!(tlas.trace(Ray { tmin: f32::NAN, ..ray }, 0x02).is_none());
    assert!(tlas.trace(Ray { tmax: f32::NAN, ..ray }, 0x02).is_none());
    assert!(!tlas.occluded(Ray { origin: vec3(10.0, 10.0, 0.0), ..ray }, 0xFF));

    // 3. Face culling: ray from behind hits back face; CULL_BACK_FACING skips it.
    let back_ray =
        Ray { origin: vec3(0.0, 0.0, -10.0), dir: vec3(0.0, 0.0, 1.0), tmin: 0.01, tmax: 100.0 };
    let mut q_cull =
        RayQuery::new(&tlas, back_ray, RayFlags::FORCE_OPAQUE | RayFlags::CULL_BACK_FACING);
    while q_cull.proceed().is_some() {}
    assert!(q_cull.committed().is_none(), "back-facing triangles culled");

    let mut q_keep =
        RayQuery::new(&tlas, back_ray, RayFlags::FORCE_OPAQUE | RayFlags::CULL_FRONT_FACING);
    while q_keep.proceed().is_some() {}
    let back_hit = q_keep.committed().ok_or("back-facing triangle kept")?;
    assert!(!back_hit.front_face);

    // 4. Non-opaque candidate alpha test: reject near_tri, auto-commit far_tri!
    let mut q_alpha = RayQuery::new(&tlas, ray, RayFlags::NONE);
    let mut saw_near = false;
    while let Some(cand) = q_alpha.proceed() {
        if let Candidate::Triangle(h) = cand {
            assert_eq!(h.instance_custom_index, 100);
            saw_near = true;
            // Reject candidate (do not call `commit()`).
        }
    }
    assert!(saw_near);
    let mut accepted = RayQuery::with_mask(&tlas, ray, RayFlags::NONE, 0x01);
    assert!(matches!(accepted.proceed(), Some(Candidate::Triangle(_))));
    accepted.commit();
    assert_eq!(accepted.committed().ok_or("accepted near triangle")?.instance_custom_index, 100);
    let committed = q_alpha.committed().ok_or("fell through to opaque far_tri")?;
    assert_eq!(committed.instance_custom_index, 200);
    assert!((committed.t - 4.0).abs() < 1e-5);

    // 5. Procedural AABB candidate with `commit_at(t)`.
    let mut q_proc = RayQuery::with_mask(&tlas, ray, RayFlags::NONE, 0x04);
    let mut saw_proc = false;
    while let Some(cand) = q_proc.proceed() {
        if let Candidate::Procedural {
            instance_custom_index, primitive_index, tmin, tmax, ..
        } = cand
        {
            saw_proc = true;
            assert_eq!((instance_custom_index, primitive_index), (300, 42));
            assert!((tmin - 4.5).abs() < 1e-5 && (tmax - 6.0).abs() < 1e-5);
            q_proc.commit_at(4.0);
            assert!(q_proc.committed().is_none());
            q_proc.commit_at(f32::NAN);
            assert!(q_proc.committed().is_none());
            q_proc.commit_at(5.25);
            q_proc.commit_at(5.5);
        }
    }
    assert!(saw_proc);
    let proc_hit = q_proc.committed().ok_or("committed procedural hit")?;
    assert!((proc_hit.t - 5.25).abs() < 1e-5);
    assert_eq!(proc_hit.primitive_index, 42);
    Ok(())
}

#[test]
fn cpu_quad_derivatives_discard_and_software_rasterizer() {
    // 1. Direct 2x2 quad evaluation: linear field f(x, y) = 3x + 5y has dpdx=3, dpdy=5, fwidth=8.
    let lanes = [
        vec2(0.0, 0.0), // TL (0,0)
        vec2(1.0, 0.0), // TR (1,0)
        vec2(0.0, 1.0), // BL (0,1)
        vec2(1.0, 1.0), // BR (1,1)
    ];
    let out = crate::cpu::eval_quad_2x2(&lanes, |ctx| {
        if ctx.lane() == 2 {
            return crate::cpu::FragOutcome::Discard;
        }
        let dx = ctx.dpdx(|p| 3.0 * p.x + 5.0 * p.y);
        let dy = ctx.dpdy(|p| 3.0 * p.x + 5.0 * p.y);
        let fw = ctx.fwidth(|p| 3.0 * p.x + 5.0 * p.y);
        crate::cpu::FragOutcome::Keep(vec4(dx, dy, fw, 1.0))
    });
    assert_eq!(out[0], Some(vec4(3.0, 5.0, 8.0, 1.0)));
    assert_eq!(out[1], Some(vec4(3.0, 5.0, 8.0, 1.0)));
    assert_eq!(out[2], None);
    assert_eq!(out[3], Some(vec4(3.0, 5.0, 8.0, 1.0)));

    // 2. Software triangle rasterizer into stack framebuffer (8x8) with depth buffer & discard.
    let mut fb = [Vec4::splat(0.0); 64];
    let mut zb = [1.0f32; 64];
    // Triangle 0: full-screen red at depth 0.8. Triangle 1: center-ish green at depth 0.3 (closer).
    let verts: [(Vec4, Vec4); 6] = [
        (vec4(-1.0, -1.0, 0.8, 1.0), vec4(1.0, 0.0, 0.0, 1.0)),
        (vec4(3.0, -1.0, 0.8, 1.0), vec4(1.0, 0.0, 0.0, 1.0)),
        (vec4(-1.0, 3.0, 0.8, 1.0), vec4(1.0, 0.0, 0.0, 1.0)),
        (vec4(-0.5, -0.5, 0.3, 1.0), vec4(0.0, 1.0, 0.0, 1.0)),
        (vec4(0.5, -0.5, 0.3, 1.0), vec4(0.0, 1.0, 0.0, 1.0)),
        (vec4(0.0, 0.5, 0.3, 1.0), vec4(0.0, 1.0, 0.0, 1.0)),
    ];
    crate::cpu::rasterize_triangles(
        8,
        8,
        2,
        1,
        &mut fb,
        Some(&mut zb),
        |vid, _iid| {
            let (p, c) = verts[crate::usize_from_u32(vid.get())];
            (Position(p), c)
        },
        |a, b, c, bary| *a * bary.x + *b * bary.y + *c * bary.z,
        |frag_pos, ctx| {
            // Discard pixel (0, 0) to verify discard leaves framebuffer untouched.
            if frag_pos.x < 1.0 && frag_pos.y < 1.0 {
                return crate::cpu::FragOutcome::Discard;
            }
            crate::cpu::FragOutcome::Keep(*ctx.value())
        },
    );
    assert_eq!(fb[0], Vec4::splat(0.0), "pixel (0, 0) was discarded");
    assert_eq!(fb[1], vec4(1.0, 0.0, 0.0, 1.0), "background pixel is red");
    assert_eq!(fb[4 * 8 + 4], vec4(0.0, 1.0, 0.0, 1.0), "closer green triangle wins depth test");
    assert!((zb[4 * 8 + 4] - 0.3).abs() < 1e-5);
}

#[test]
fn structured_ir_emits_valid_msl24_and_wgsl_matching_entry_desc() -> core::fmt::Result {
    use crate::emit::{
        IrBinOp, IrEntry, IrExpr, IrField, IrStmt, IrStruct, IrTy, ShaderModule, StackWriter,
        emit_msl, emit_wgsl,
    };

    const GLOBALS_FIELDS: [IrField; 2] =
        [IrField { name: "view", ty: IrTy::Vec4 }, IrField { name: "tint", ty: IrTy::Vec4 }];
    const INST_FIELDS: [IrField; 2] =
        [IrField { name: "rect", ty: IrTy::Vec4 }, IrField { name: "info", ty: IrTy::UVec4 }];
    const STRUCTS: [IrStruct; 2] = [
        IrStruct { name: "Globals", fields: &GLOBALS_FIELDS },
        IrStruct { name: "Inst", fields: &INST_FIELDS },
    ];

    // Fragment shader body sampling `tex` with `smp` and tinting by `g.tint`.
    let v_var = IrExpr::Var("v");
    let v_uv = IrExpr::Field(&v_var, "uv");
    let g_var = IrExpr::Var("g");
    let g_tint = IrExpr::Field(&g_var, "tint");
    let sampled = IrExpr::Sample2d { tex: "tex", smp: "smp", uv: &v_uv, level: None };
    let tinted = IrExpr::Binary(IrBinOp::Mul, &sampled, &g_tint);
    let fs_body = [IrStmt::Return(Some(tinted))];

    let fs_entry = IrEntry {
        desc: &quad_fs::ENTRY,
        param_types: &[
            IrTy::Void,              // v: V
            IrTy::Struct("Inst"),    // insts: &[Inst]
            IrTy::Struct("Globals"), // g: &Globals
            IrTy::Void,              // tex: &Texture2d
            IrTy::Void,              // smp: &Sampler
            IrTy::Void,              // mask: &Texture2d
        ],
        body: &fs_body,
    };

    // Compute + raytracing kernel body using `light_cs::ENTRY`.
    let tid = IrExpr::ThreadGlobal("t");
    let idx = IrExpr::Field(&tid, "x");
    let acc_len = IrExpr::BufferLen("acc");
    let in_bounds = IrExpr::Binary(IrBinOp::Lt, &idx, &acc_len);
    let acc_var = IrExpr::Var("acc");
    let acc_slot = IrExpr::Index(&acc_var, &idx);
    let val_expr = IrExpr::Construct(IrTy::UVec2, &[idx, IrExpr::LitU32(1)]);
    let write_stmt = [IrStmt::Assign { target: acc_slot, value: val_expr }];
    let cs_body = [
        IrStmt::WorkgroupBarrier,
        IrStmt::If { cond: in_bounds, then_body: &write_stmt, else_body: &[] },
    ];

    let cs_entry = IrEntry {
        desc: &light_cs::ENTRY,
        param_types: &[
            IrTy::Void,              // t: Thread
            IrTy::Struct("Globals"), // view: &Globals
            IrTy::Void,              // scene: &Tlas
            IrTy::Struct("Inst"),    // lamps: &[Lamp]
            IrTy::UVec2,             // cells: &[UVec2]
            IrTy::UVec2,             // acc: &RawOut<UVec2>
        ],
        body: &cs_body,
    };

    let module = ShaderModule { structs: &STRUCTS, helpers: &[], entries: &[fs_entry, cs_entry] };

    // Emit MSL 2.4 directly into a zero-heap stack buffer!
    let mut msl = StackWriter::<8192>::new();
    emit_msl(&module, &mut msl)?;
    let msl_src = msl.as_str();
    assert!(msl_src.contains("#include <metal_stdlib>"));
    assert!(msl_src.contains("#include <metal_raytracing>"));
    assert!(msl_src.contains("float4 pos [[position]];"));
    assert!(msl_src.contains("uint id [[user(loc1), flat]];"));
    assert!(msl_src.contains("float2 edge [[user(loc2), center_no_perspective]];"));
    assert!(msl_src.contains("const device Inst* insts [[buffer(0)]]"));
    assert!(msl_src.contains("constant Globals& g [[buffer(1)]]"));
    assert!(msl_src.contains("texture2d<float> tex [[texture(0)]]"));
    assert!(msl_src.contains("sampler smp [[sampler(0)]]"));
    assert!(msl_src.contains("texture2d<float> mask [[texture(1)]]"));
    assert!(msl_src.contains("constant uint* _gpu_sizes [[buffer(2)]]"));
    assert!(msl_src.contains("tex.sample(smp, v.uv)"));
    assert!(
        msl_src.contains("metal::raytracing::instance_acceleration_structure scene [[buffer(1)]]")
    );
    assert!(msl_src.contains("device uint2* acc [[buffer(4)]]"));
    assert!(msl_src.contains("constant uint* _gpu_sizes [[buffer(5)]]"));
    assert!(msl_src.contains("threadgroup_barrier(mem_flags::mem_threadgroup | mem_flags::mem_device);"));
    assert!(msl_src.contains("(_gpu_sizes[2] / 8u)"));

    // Emit WGSL directly into a zero-heap stack buffer!
    let mut wgsl = StackWriter::<8192>::new();
    emit_wgsl(&module, &mut wgsl)?;
    let wgsl_src = wgsl.as_str();
    assert!(wgsl_src.contains("@builtin(position) pos: vec4<f32>,"));
    assert!(wgsl_src.contains("@location(1) @interpolate(flat) id: u32,"));
    assert!(wgsl_src.contains("@location(2) @interpolate(linear) edge: vec2<f32>,"));
    assert!(wgsl_src.contains("@group(0) @binding(0) var<storage, read> insts: array<Inst>;"));
    assert!(wgsl_src.contains("@group(0) @binding(1) var<uniform> g: Globals;"));
    assert!(wgsl_src.contains("@group(0) @binding(2) var tex: texture_2d<f32>;"));
    assert!(wgsl_src.contains("@group(0) @binding(3) var smp: sampler;"));
    assert!(wgsl_src.contains("@group(0) @binding(4) var mask: texture_2d<f32>;"));
    assert!(
        !wgsl_src.contains("_gpu_sizes"),
        "WGSL lowers BufferLen to arrayLength(&buf) and omits unused _gpu_sizes"
    );
    assert!(wgsl_src.contains("textureSample(tex, smp, v.uv)"));
    assert!(wgsl_src.contains("@compute @workgroup_size(8, 8, 1)"));
    assert!(wgsl_src.contains("@group(0) @binding(1) var scene: acceleration_structure;"));
    assert!(wgsl_src.contains("workgroupBarrier();"));
    assert!(wgsl_src.contains("storageBarrier();"));
    assert!(wgsl_src.contains("arrayLength(&acc)"));
    Ok(())
}

#[derive(Copy, Clone, crate::Varyings)]
struct PipeV {
    pos: Position,
    uv: Vec2,
    clip_id: Flat<u32>,
}

#[crate::vertex]
fn pipe_vs(vi: VertexIndex, vp: &Vec4, insts: &[Vec4]) -> PipeV {
    let _ = (vi, vp, insts);
    PipeV { pos: Position(Vec4::splat(0.0)), uv: Vec2::splat(0.0), clip_id: Flat(0) }
}

#[crate::fragment]
fn pipe_fs(v: PipeV, vp: &Vec4, clips: &[Vec4], smp: &Sampler, tex: &Texture2d) -> Vec4 {
    let _ = (v, vp, clips, smp, tex);
    Vec4::splat(1.0)
}

#[test]
fn emit_wgsl_pipeline_deduplicates_and_numbers_shared_vertex_fragment_bindings() -> core::fmt::Result {
    use crate::emit::{
        IrEntry, IrExpr, IrField, IrStmt, IrStruct, IrTy, ShaderModule, StackWriter, emit_msl,
        emit_wgsl_pipeline,
    };

    const VP_FIELDS: [IrField; 1] = [IrField { name: "size", ty: IrTy::Vec4 }];
    const STRUCTS: [IrStruct; 1] = [IrStruct { name: "Vp", fields: &VP_FIELDS }];

    let vs_ret = IrExpr::Construct(
        IrTy::Struct("pipe_vs_out"),
        &[
            IrExpr::Construct(
                IrTy::Vec4,
                &[
                    IrExpr::LitF32(0.0),
                    IrExpr::LitF32(0.0),
                    IrExpr::LitF32(0.0),
                    IrExpr::LitF32(1.0),
                ],
            ),
            IrExpr::Construct(IrTy::Vec2, &[IrExpr::LitF32(0.0), IrExpr::LitF32(0.0)]),
            IrExpr::LitU32(0),
        ],
    );
    let vs_body = [IrStmt::Return(Some(vs_ret))];

    let v_var = IrExpr::Var("v");
    let v_uv = IrExpr::Field(&v_var, "uv");
    let sampled = IrExpr::Sample2d { tex: "tex", smp: "smp", uv: &v_uv, level: None };
    let fs_body = [IrStmt::Return(Some(sampled))];

    let entries = [
        IrEntry {
            desc: &pipe_vs::ENTRY,
            param_types: &[IrTy::Void, IrTy::Struct("Vp"), IrTy::Vec4],
            body: &vs_body,
        },
        IrEntry {
            desc: &pipe_fs::ENTRY,
            param_types: &[IrTy::Void, IrTy::Struct("Vp"), IrTy::Vec4, IrTy::Void, IrTy::Void],
            body: &fs_body,
        },
    ];
    let module = ShaderModule { structs: &STRUCTS, helpers: &[], entries: &entries };

    let mut wgsl = StackWriter::<4096>::new();
    emit_wgsl_pipeline(&module, &mut wgsl)?;
    let src = wgsl.as_str();
    assert!(src.contains("@group(0) @binding(0) var<uniform> vp: Vp;"));
    assert!(src.contains("@group(0) @binding(1) var<storage, read> insts: array<vec4<f32>>;"));
    assert!(src.contains("@group(0) @binding(2) var<storage, read> clips: array<vec4<f32>>;"));
    assert!(src.contains("@group(0) @binding(3) var smp: sampler;"));
    assert!(src.contains("@group(0) @binding(4) var tex: texture_2d<f32>;"));
    assert_eq!(src.matches("var<uniform> vp").count(), 1, "shared `vp` must only be declared once");
    assert!(!src.contains("_gpu_sizes"), "unused `_gpu_sizes` omitted for clean WebGPU bind group");

    let mut msl = StackWriter::<4096>::new();
    emit_msl(&module, &mut msl)?;
    assert!(msl.as_str().contains("vertex pipe_vs_out pipe_vs("));
    assert!(msl.as_str().contains("fragment float4 pipe_fs("));
    Ok(())
}

#[test]
fn integer_vector_bitwise_not_works() {
    assert_eq!(!uvec2(0, u32::MAX), uvec2(u32::MAX, 0));
    assert_eq!(!uvec3(0x0F0F_0F0F, 0xAAAA_5555, 1), uvec3(0xF0F0_F0F0, 0x5555_AAAA, !1u32));
    assert_eq!(!uvec4(0, 1, 0xFF00_00FF, u32::MAX), uvec4(u32::MAX, !1u32, 0x00FF_FF00, 0));
    assert_eq!(!ivec2(0, -1), ivec2(-1, 0));
    assert_eq!(!ivec3(0, -1, 42), ivec3(-1, 0, !42i32));
    assert_eq!(!ivec4(i32::MIN, i32::MAX, 0, -1), ivec4(i32::MAX, i32::MIN, -1, 0));

    let u = uvec4(12, 34, 56, 78);
    assert_eq!(!!u, u);
    let s = ivec4(-12, 34, -56, 78);
    assert_eq!(!!s, s);
}

#[test]
fn emit_f32_lit_handles_small_subnormal_and_extreme_floats() -> core::fmt::Result {
    use crate::emit::{
        IrEntry, IrExpr, IrStmt, IrTy, ShaderModule, StackWriter, emit_msl, emit_wgsl,
    };

    let cases: [f32; 10] = [
        1e-31_f32,
        -1e-31_f32,
        f32::MIN_POSITIVE,
        -f32::MIN_POSITIVE,
        f32::from_bits(1),
        -f32::from_bits(1),
        f32::MAX,
        -f32::MAX,
        0.0_f32,
        0.000015258789_f32,
    ];

    for val in cases {
        let body = [IrStmt::Let {
            name: "x",
            ty: Some(IrTy::F32),
            mutable: false,
            init: IrExpr::LitF32(val),
        }];
        let entry =
            IrEntry { desc: &flat_cs::ENTRY, param_types: &[IrTy::Void, IrTy::U32], body: &body };
        let module = ShaderModule { structs: &[], helpers: &[], entries: &[entry] };

        let mut msl = StackWriter::<1024>::new();
        emit_msl(&module, &mut msl)?;
        let msl_lit = msl
            .as_str()
            .split("const float x = ")
            .nth(1)
            .and_then(|s| s.split(';').next())
            .ok_or(core::fmt::Error)?;
        assert!(
            msl_lit.contains('.') || msl_lit.contains('e') || msl_lit.contains('E'),
            "MSL float literal `{msl_lit}` for {val:e} must parse as float"
        );
        assert_eq!(
            msl_lit.parse::<f32>(),
            Ok(val),
            "MSL literal round-trip for {val:e}"
        );

        let mut wgsl = StackWriter::<1024>::new();
        emit_wgsl(&module, &mut wgsl)?;
        let wgsl_lit = wgsl
            .as_str()
            .split("let x: f32 = ")
            .nth(1)
            .and_then(|s| s.split(';').next())
            .ok_or(core::fmt::Error)?;
        assert!(
            wgsl_lit.contains('.') || wgsl_lit.contains('e') || wgsl_lit.contains('E'),
            "WGSL float literal `{wgsl_lit}` for {val:e} must parse as float"
        );
        assert_eq!(
            wgsl_lit.parse::<f32>(),
            Ok(val),
            "WGSL literal round-trip for {val:e}"
        );
    }
    Ok(())
}

#[test]
fn check_launch_covered_supports_tail_guarded_non_multiple_lengths() -> Result<(), crate::LaunchError> {
    // Non-workgroup-multiple length (25 with wg=64 -> grid has 64 threads, output has 25 elements).
    let mut buf = [0u32; 25];
    let grid = Grid::cover(to_u32(buf.len()), 64);
    assert_eq!(grid.thread_count(), 64);

    // Unpadded output fails strict `check_launch_grid`, succeeds with `check_launch_covered`.
    assert_eq!(
        crate::check_launch_grid(grid, buf.len()),
        Err(crate::LaunchError::OutputTooSmall { required: 64, actual: 25 })
    );
    let proof = crate::check_launch_covered(grid, buf.len(), buf.len())?;
    assert_eq!(proof.grid(), grid);
    assert_eq!(proof.item_count(), 25);
    assert_eq!(proof.output_len(), 25);
    assert!(proof.is_tail_guarded());

    // Entry-checked covered launch also validates compute stage & workgroup size.
    let entry_proof =
        crate::check_launch_entry_covered(&flat_cs::ENTRY, grid, buf.len(), buf.len())?;
    assert_eq!(entry_proof, proof);

    // Execute kernel using `try_write_proven` (tail threads 25..64 cleanly skip).
    let mut written = 0usize;
    let mut skipped = 0usize;
    {
        let out = crate::compute::Out::from_slice(&mut buf);
        crate::cpu::dispatch_compute(proof.grid(), |t| {
            if out.try_write_proven(&t, &proof, t.global().x * 2 + 7) {
                written += 1;
            } else {
                skipped += 1;
            }
        })?;
    }
    assert_eq!(written, 25);
    assert_eq!(skipped, 39);
    for (i, &v) in buf.iter().enumerate() {
        assert_eq!(v, to_u32(i) * 2 + 7);
    }

    // Exact multiple & empty launches.
    let exact = crate::check_launch_covered(Grid::cover(64, 64), 64, 64)?;
    assert!(!exact.is_tail_guarded());
    let empty = crate::check_launch_covered(Grid::cover(0, 64), 0, 0)?;
    assert_eq!(empty.item_count(), 0);
    assert!(!empty.is_tail_guarded());

    // Error cases.
    assert_eq!(
        crate::check_launch_covered(Grid::cover(25, 64), 65, 65),
        Err(crate::LaunchError::GridTooSmall { required: 65, actual: 64 })
    );
    assert_eq!(
        crate::check_launch_covered(Grid::cover(25, 64), 25, 24),
        Err(crate::LaunchError::OutputTooSmall { required: 25, actual: 24 })
    );
    assert_eq!(
        crate::check_launch_covered(Grid::new(uvec3(1, 1, 1), uvec3(0, 1, 1)), 0, 0),
        Err(crate::LaunchError::ZeroWorkgroupAxis)
    );
    assert_eq!(
        crate::check_launch_covered(Grid::new(uvec3(1, 1, 1), uvec3(32, 33, 1)), 10, 10),
        Err(crate::LaunchError::TooManyThreadsPerGroup { got: 1056, max: crate::MAX_THREADS })
    );
    assert_eq!(
        crate::check_launch_entry_covered(&quad_vs::ENTRY, grid, 25, 25),
        Err(crate::LaunchError::NotComputeStage)
    );
    assert_eq!(
        crate::check_launch_entry_covered(&light_cs::ENTRY, grid, 25, 25),
        Err(crate::LaunchError::WorkgroupMismatch { expected: [8, 8, 1], got: [64, 1, 1] })
    );
    Ok(())
}

// gpu-macros lowers these two operations to the corresponding shader casts.
fn to_u32(value: usize) -> u32 {
    let [a, b, c, d, ..] = crate::u64_from_usize(value).to_le_bytes();
    u32::from_le_bytes([a, b, c, d])
}

fn to_i32(value: u32) -> i32 {
    i32::from_ne_bytes(value.to_ne_bytes())
}

#[crate::kernel(threads = 64, ir)]
fn scale_ir_cs(t: Thread, src: &[f32], out: &RawOut<f32>) {
    let idx: u32 = t.global().x;
    if idx < to_u32(out.len()) {
        let v: f32 = at(src, idx) * 2.0 + 1.0;
        // SAFETY: The test launches a 1D grid, so each in-bounds global x is unique.
        unsafe {
            out.write(crate::usize_from_u32(idx), v);
        }
    }
}

#[crate::kernel(ir, threads = (8, 8))]
fn barrier_ir_cs(t: Thread, group_out: &RawOut<u32>) {
    let idx: u32 = t.global().x * 8u32 + t.local().y;
    crate::workgroup_barrier();
    if idx < to_u32(group_out.len()) {
        // SAFETY: The test launches one 8×8 group. Each x owns eight consecutive
        // elements, one per local y, with the bounds check above.
        unsafe {
            group_out.write(crate::usize_from_u32(idx), t.group().x);
        }
    }
}

#[test]
fn kernel_ir_attribute_emits_compute_ir_body_for_msl_and_wgsl() -> Result<(), crate::LaunchError> {
    use crate::emit::{IrEntry, IrTy, ShaderModule, StackWriter, emit_msl, emit_wgsl};

    // 1. Verify the Rust compute kernel executes identically on CPU.
    let src = [1.0f32, 2.5, -3.0, 4.0, 5.0];
    let mut dst = [0.0f32; 5];
    let grid = Grid::cover(to_u32(dst.len()), 64);
    let raw = RawOut::from_slice(&mut dst);
    crate::cpu::dispatch_compute(grid, |t| scale_ir_cs(t, &src, raw))?;
    assert_eq!(dst, [3.0, 6.0, -5.0, 9.0, 11.0]);
    let mut groups = [u32::MAX; 64];
    let raw_groups = RawOut::from_slice(&mut groups);
    crate::cpu::dispatch_compute(Grid::cover_2d(8, 8, uvec2(8, 8)), |t| barrier_ir_cs(t, raw_groups))?;
    assert_eq!(groups, [0; 64]);

    // 2. Verify `IR_BODY` was auto-generated for both `(threads = 64, ir)` and `(ir, threads = (8, 8))`.
    assert!(!scale_ir_cs::IR_BODY.is_empty());
    assert!(!barrier_ir_cs::IR_BODY.is_empty());
    assert_eq!(scale_ir_cs::ENTRY.threads(), Some([64, 1, 1]));
    assert_eq!(barrier_ir_cs::ENTRY.threads(), Some([8, 8, 1]));

    let module = ShaderModule {
        structs: &[],
        helpers: &[],
        entries: &[
            IrEntry {
                desc: &scale_ir_cs::ENTRY,
                param_types: &[IrTy::Void, IrTy::F32, IrTy::F32],
                body: scale_ir_cs::IR_BODY,
            },
            IrEntry {
                desc: &barrier_ir_cs::ENTRY,
                param_types: &[IrTy::Void, IrTy::U32],
                body: barrier_ir_cs::IR_BODY,
            },
        ],
    };

    let mut msl = StackWriter::<4096>::new();
    assert_eq!(emit_msl(&module, &mut msl), Ok(()), "MSL fits");
    let msl_s = msl.as_str();
    assert!(msl_s.contains("kernel void scale_ir_cs("));
    assert!(msl_s.contains("const uint idx = t_global.x;"));
    assert!(msl_s.contains("(_gpu_sizes[1] / 4u)"));
    assert!(msl_s.contains("out[idx] = v;"));
    assert!(msl_s.contains("kernel void barrier_ir_cs("));
    assert!(msl_s.contains("threadgroup_barrier(mem_flags::mem_threadgroup | mem_flags::mem_device);"));
    assert!(msl_s.contains("t_local.y"));
    assert!(msl_s.contains("group_out[idx] = t_group.x;"));

    let mut wgsl = StackWriter::<4096>::new();
    assert_eq!(emit_wgsl(&module, &mut wgsl), Ok(()), "WGSL fits");
    let wgsl_s = wgsl.as_str();
    assert!(wgsl_s.contains("@compute @workgroup_size(64, 1, 1)"));
    assert!(wgsl_s.contains("fn scale_ir_cs("));
    assert!(wgsl_s.contains("let idx: u32 = t_global.x;"));
    assert!(wgsl_s.contains("arrayLength(&out)"));
    assert!(wgsl_s.contains("out[idx] = v;"));
    assert!(wgsl_s.contains("@compute @workgroup_size(8, 8, 1)"));
    assert!(wgsl_s.contains("workgroupBarrier();"));
    assert!(wgsl_s.contains("storageBarrier();"));
    assert!(wgsl_s.contains("group_out[idx] = t_group.x;"));
    assert!(!wgsl_s.contains("_gpu_sizes"), "unused _gpu_sizes omitted in WGSL");
    Ok(())
}

const FIXED_ARR_LEN: usize = 3;

#[repr(C)]
#[derive(Copy, Clone, crate::Pod, crate::ShaderStruct)]
struct ArrayUniform {
    count: u32,
    pad: [u32; 3],
    weights: [Vec4; 16],
    nested: [[f32; 2]; FIXED_ARR_LEN],
}

#[test]
fn shader_struct_derive_handles_fixed_arrays() -> core::fmt::Result {
    use crate::emit::{IrField, IrTy, ShaderModule, StackWriter, emit_msl, emit_wgsl};

    assert_eq!(ArrayUniform::IR.name, "ArrayUniform");
    assert_eq!(
        ArrayUniform::IR.fields,
        &[
            IrField { name: "count", ty: IrTy::U32 },
            IrField { name: "pad", ty: IrTy::Array(&IrTy::U32, 3) },
            IrField { name: "weights", ty: IrTy::Array(&IrTy::Vec4, 16) },
            IrField { name: "nested", ty: IrTy::Array(&IrTy::Array(&IrTy::F32, 2), 3) },
        ]
    );

    let module = ShaderModule { structs: &[ArrayUniform::IR], helpers: &[], entries: &[] };

    let mut msl = StackWriter::<1024>::new();
    emit_msl(&module, &mut msl)?;
    assert!(msl.as_str().contains("array<uint, 3> pad;"));
    assert!(msl.as_str().contains("array<float4, 16> weights;"));
    assert!(msl.as_str().contains("array<array<float, 2>, 3> nested;"));

    let mut wgsl = StackWriter::<1024>::new();
    emit_wgsl(&module, &mut wgsl)?;
    assert!(wgsl.as_str().contains("pad: array<u32, 3>,"));
    assert!(wgsl.as_str().contains("weights: array<vec4<f32>, 16>,"));
    assert!(wgsl.as_str().contains("nested: array<array<f32, 2>, 3>,"));
    Ok(())
}

#[test]
fn emit_wgsl_omits_unused_gpu_sizes_and_emits_when_referenced() -> core::fmt::Result {
    use crate::emit::{
        IrEntry, IrExpr, IrStmt, IrTy, ShaderModule, StackWriter, emit_wgsl, emit_wgsl_pipeline,
    };

    // 1. Storage buffer + `BufferLen` lowers to `arrayLength(&out)` -> `_gpu_sizes` omitted in both `emit_wgsl` and `emit_wgsl_pipeline`.
    let body_len = [IrStmt::Let {
        name: "n",
        ty: Some(IrTy::U32),
        mutable: false,
        init: IrExpr::BufferLen("out"),
    }];
    let mod_len = ShaderModule {
        structs: &[],
        helpers: &[],
        entries: &[IrEntry {
            desc: &flat_cs::ENTRY,
            param_types: &[IrTy::Void, IrTy::U32],
            body: &body_len,
        }],
    };
    let mut w1 = StackWriter::<1024>::new();
    emit_wgsl(&mod_len, &mut w1)?;
    assert!(w1.as_str().contains("arrayLength(&out)"));
    assert!(!w1.as_str().contains("_gpu_sizes"));

    let mut w1p = StackWriter::<1024>::new();
    emit_wgsl_pipeline(&mod_len, &mut w1p)?;
    assert!(w1p.as_str().contains("arrayLength(&out)"));
    assert!(!w1p.as_str().contains("_gpu_sizes"));

    // 2. Explicit reference to `_gpu_sizes` emits the `@group(0) @binding(1)` declaration.
    let sizes_var = IrExpr::Var("_gpu_sizes");
    let zero = IrExpr::LitU32(0);
    let body_ref = [IrStmt::Let {
        name: "raw_bytes",
        ty: Some(IrTy::U32),
        mutable: false,
        init: IrExpr::Index(&sizes_var, &zero),
    }];
    let mod_ref = ShaderModule {
        structs: &[],
        helpers: &[],
        entries: &[IrEntry {
            desc: &flat_cs::ENTRY,
            param_types: &[IrTy::Void, IrTy::U32],
            body: &body_ref,
        }],
    };
    let mut w2 = StackWriter::<1024>::new();
    emit_wgsl(&mod_ref, &mut w2)?;
    assert!(
        w2.as_str().contains("@group(0) @binding(1) var<storage, read> _gpu_sizes: array<u32>;")
    );

    let mut w2p = StackWriter::<1024>::new();
    emit_wgsl_pipeline(&mod_ref, &mut w2p)?;
    assert!(
        w2p.as_str().contains("@group(0) @binding(1) var<storage, read> _gpu_sizes: array<u32>;")
    );
    Ok(())
}

// ---------------------------------------------------------------------------
// Unified Compute Tests: Layout/Swizzle/BankProof/AsyncDMA, Multi-Vendor
// Schedule Verification, Monoid Tree Reduction, Worklist, and FlashAttention
// ---------------------------------------------------------------------------

#[test]
fn layout_swizzle_bank_conflicts_and_async_dma_round_trip() -> Result<(), String> {
    // 1. Sealed address-space markers.
    assert_eq!(Global::KIND, SpaceKind::Global);
    assert_eq!(Shared::KIND, SpaceKind::Shared);
    assert_eq!(TensorMem::KIND, SpaceKind::TensorMem);
    assert_eq!(Reg::KIND, SpaceKind::Reg);
    assert_eq!(
        (Global::NAME, Shared::NAME, TensorMem::NAME, Reg::NAME),
        ("global", "shared", "tmem", "reg")
    );

    // 2. Row-major vs col-major, transpose, and bounds checks.
    let rm = CuteLayout::row_major(4, 8);
    assert_eq!(rm.span_elems(), 32);
    assert_eq!(rm.offset(2, 5), Some(21));
    assert_eq!(rm.offset(4, 0), None);
    assert_eq!(rm.offset(0, 8), None);

    let cm = CuteLayout::col_major(4, 8);
    assert_eq!(cm.span_elems(), 32);
    assert_eq!(cm.offset(2, 5), Some(22));

    let rm_t = rm.transpose_2d().map_err(|err| format!("2D transpose: {err:?}"))?;
    assert_eq!((rm_t.rows(), rm_t.cols()), (8, 4));
    for r in 0..4 {
        for c in 0..8 {
            assert_eq!(rm_t.offset(c, r), rm.offset(r, c));
        }
    }

    // 3. Naive 32x32 row-major tile: 1-way on rows (1x32), 32-way bank conflict on columns.
    assert!(CuteLayout::row_major(1, 32).check_bank_conflicts(4, BankConfig::NVIDIA_32).is_ok());
    let naive32 = CuteLayout::row_major(32, 32);
    assert_eq!(
        naive32.check_bank_conflicts(4, BankConfig::NVIDIA_32),
        Err(crate::BankConflict { access_axis: AccessAxis::Col, worst_way: 32, bank: 0 })
    );
    assert_eq!(
        naive32.check_bank_conflicts(4, BankConfig::AMD_32),
        Err(crate::BankConflict { access_axis: AccessAxis::Col, worst_way: 32, bank: 0 })
    );
    assert_eq!(
        naive32.check_bank_conflicts(4, BankConfig::APPLE_32),
        Err(crate::BankConflict { access_axis: AccessAxis::Col, worst_way: 32, bank: 0 })
    );

    // 4. XOR swizzle (5, 0, 5) proves BOTH row and column accesses 1-way conflict-free at compile time!
    const SWIZZLED32: CuteLayout =
        CuteLayout::row_major(32, 32).with_swizzle(Swizzle::xor(5, 0, 5));
    const NVIDIA_PROOF: crate::ConflictFreeProof =
        match SWIZZLED32.check_bank_conflicts(4, BankConfig::NVIDIA_32) {
            Ok(proof) => proof,
            Err(_) => panic!("swizzled 32x32 must be conflict-free on NVIDIA"),
        };
    const APPLE_PROOF: crate::ConflictFreeProof =
        match SWIZZLED32.check_bank_conflicts(4, BankConfig::APPLE_32) {
            Ok(proof) => proof,
            Err(_) => panic!("swizzled 32x32 must be conflict-free on Apple"),
        };
    assert_eq!(NVIDIA_PROOF, APPLE_PROOF);
    assert!(SWIZZLED32.check_bank_conflicts(4, BankConfig::AMD_32).is_ok());

    // Swizzle is a strict bijection on 0..1024.
    assert_eq!(SWIZZLED32.span_elems(), 1024);
    let mut seen = [false; 1024];
    for r in 0..32 {
        for c in 0..32 {
            let off = SWIZZLED32.offset(r, c).ok_or("in bounds")?;
            assert!(!seen[off], "swizzle collision at ({r}, {c}) -> {off}");
            seen[off] = true;
        }
    }

    // 5. Typed TileView and linear AsyncCopyToken::wait() round-trip into Shared space.
    let mut src = [0u32; 1024];
    for r in 0..32u32 {
        for c in 0..32u32 {
            src[crate::usize_from_u32(r * 32 + c)] = r * 100 + c;
        }
    }
    let g_view = TileView::<u32, Global>::new(&src, naive32).ok_or("global tile view")?;
    assert_eq!(g_view.space(), SpaceKind::Global);
    assert_eq!(g_view.get(7, 13), Some(&713));
    assert_eq!(g_view.transpose().ok_or("2D tile transpose")?.get(13, 7), Some(&713));

    let mut smem = [0u32; 1024];
    let tok = crate::start_async_copy(&src, &mut smem, SWIZZLED32, 2).ok_or("async copy starts")?;
    assert_eq!(tok.stage(), 2);
    assert_eq!(tok.layout(), SWIZZLED32);
    let s_view: TileView<'_, u32, Shared> = tok.wait();
    assert_eq!(s_view.space(), SpaceKind::Shared);
    assert_eq!((s_view.rows(), s_view.cols()), (32, 32));
    for r in 0..32u32 {
        for c in 0..32u32 {
            assert_eq!(s_view.get(r, c), Some(&(r * 100 + c)));
        }
    }
    // Verify backing shared buffer actually holds the XOR-swizzled element: (1, 0) -> 32 ^ 1 = 33.
    assert_eq!(s_view.as_slice()[33], 100);

    // Undersized buffers fail cleanly with None.
    let mut tiny = [0u32; 16];
    assert!(crate::start_async_copy(&src, &mut tiny, SWIZZLED32, 0).is_none());
    assert!(TileView::<u32, Shared>::new(&tiny, SWIZZLED32).is_none());
    Ok(())
}

#[test]
fn schedule_verification_accepts_all_targets_and_rejects_invalid_configs() -> Result<(), crate::ScheduleError> {
    // 1. NVIDIA SM90 (Hopper): FP16 128x128x64, 3-stage TMA + warp specialization + 128B swizzle.
    let sm90_sched = Schedule {
        tile_m: 128,
        tile_n: 128,
        tile_k: 64,
        elem_bytes: 2,
        pipeline_stages: 3,
        async_copy: true,
        producer_warpgroups: 1,
        consumer_warpgroups: 2,
        vector_width: 8,
        swizzle: Swizzle::xor(5, 1, 5),
        goal: OptGoal::MaxThroughput,
    };
    let v_sm90 = crate::verify_schedule(sm90_sched, &TargetModel::NVIDIA_SM90)?;
    assert_eq!(v_sm90.target(), "nvidia-sm90");
    assert_eq!(v_sm90.shared_bytes_used(), 98_304);
    assert_eq!(v_sm90.total_threads(), 384);
    assert_eq!(v_sm90.schedule(), sm90_sched);

    // 2. NVIDIA SM100 (Blackwell): FP16 256x128x64, 3-stage TMA + warp specialization.
    let sm100_sched = Schedule { tile_m: 256, ..sm90_sched };
    let v_sm100 = crate::verify_schedule(sm100_sched, &TargetModel::NVIDIA_SM100)?;
    assert_eq!(v_sm100.target(), "nvidia-sm100");
    assert_eq!(v_sm100.shared_bytes_used(), 147_456);
    assert_eq!(v_sm100.total_threads(), 384);
    assert_eq!(TargetModel::NVIDIA_SM100.tensor_mem_bytes, 256 * 1024);

    // 3. AMD CDNA3 (MI300X): Wave64, FP32 64x64x32, 2-stage LDS async copy, no warp specialization.
    let cdna3_sched = Schedule {
        tile_m: 64,
        tile_n: 64,
        tile_k: 32,
        elem_bytes: 4,
        pipeline_stages: 2,
        async_copy: true,
        producer_warpgroups: 0,
        consumer_warpgroups: 2,
        vector_width: 4,
        swizzle: Swizzle::xor(5, 0, 5),
        goal: OptGoal::MaxThroughput,
    };
    let v_cdna3 = crate::verify_schedule(cdna3_sched, &TargetModel::AMD_CDNA3)?;
    assert_eq!(v_cdna3.target(), "amd-cdna3");
    assert_eq!(v_cdna3.shared_bytes_used(), 32_768);
    assert_eq!(v_cdna3.total_threads(), 512);

    // 4. Apple M4: FP32 32x32x32, 2-stage threadgroup SRAM (16 KiB <= 32 KiB), swizzled.
    let apple_sched = Schedule {
        tile_m: 32,
        tile_n: 32,
        tile_k: 32,
        elem_bytes: 4,
        pipeline_stages: 2,
        async_copy: false,
        producer_warpgroups: 0,
        consumer_warpgroups: 2,
        vector_width: 4,
        swizzle: Swizzle::xor(5, 0, 5),
        goal: OptGoal::MinEnergy,
    };
    let v_apple = crate::verify_schedule(apple_sched, &TargetModel::APPLE_M4)?;
    assert_eq!(v_apple.target(), "apple-m4");
    assert_eq!(v_apple.shared_bytes_used(), 16_384);
    assert_eq!(v_apple.total_threads(), 256);

    // 5. CPU NEON + SME: FP32 32x32x16, L1 working set without SRAM banks.
    let cpu_sched = Schedule {
        tile_m: 32,
        tile_n: 32,
        tile_k: 16,
        elem_bytes: 4,
        pipeline_stages: 2,
        async_copy: false,
        producer_warpgroups: 0,
        consumer_warpgroups: 2,
        vector_width: 4,
        swizzle: Swizzle::NONE,
        goal: OptGoal::MinLatency,
    };
    let v_cpu = crate::verify_schedule(cpu_sched, &TargetModel::CPU_NEON_SME)?;
    assert_eq!(v_cpu.target(), "cpu-neon-sme");
    assert_eq!(v_cpu.shared_bytes_used(), 8_192);
    assert_eq!(v_cpu.total_threads(), 128);
    assert_eq!(TargetModel::CPU_NEON_SME.vendor, Vendor::Cpu);

    // 6. Typed error rejections.
    assert_eq!(
        crate::verify_schedule(Schedule { tile_m: 0, ..apple_sched }, &TargetModel::APPLE_M4),
        Err(crate::ScheduleError::ZeroTileDim)
    );
    assert_eq!(
        crate::verify_schedule(
            Schedule { pipeline_stages: 0, ..apple_sched },
            &TargetModel::APPLE_M4
        ),
        Err(crate::ScheduleError::InvalidPipelineStages)
    );
    assert_eq!(
        crate::verify_schedule(
            Schedule { async_copy: true, ..apple_sched },
            &TargetModel::APPLE_M4
        ),
        Err(crate::ScheduleError::AsyncCopyUnsupported)
    );
    assert_eq!(
        crate::verify_schedule(
            Schedule { producer_warpgroups: 1, ..apple_sched },
            &TargetModel::APPLE_M4
        ),
        Err(crate::ScheduleError::WarpSpecializationUnsupported)
    );
    assert_eq!(
        crate::verify_schedule(
            Schedule { producer_warpgroups: 1, ..cpu_sched },
            &TargetModel::CPU_NEON_SME
        ),
        Err(crate::ScheduleError::WarpSpecializationUnsupported)
    );
    assert_eq!(
        crate::verify_schedule(
            Schedule { consumer_warpgroups: 9, ..apple_sched },
            &TargetModel::APPLE_M4
        ),
        Err(crate::ScheduleError::ExceedsMaxThreads { requested: 1152, max: 1024 })
    );
    assert_eq!(
        crate::verify_schedule(
            Schedule { tile_m: 30, tile_n: 30, ..apple_sched },
            &TargetModel::APPLE_M4
        ),
        Err(crate::ScheduleError::UnalignedToWarp)
    );
    assert_eq!(
        crate::verify_schedule(
            Schedule { consumer_warpgroups: 0, ..apple_sched },
            &TargetModel::APPLE_M4
        ),
        Err(crate::ScheduleError::UnalignedToWarp)
    );
    assert_eq!(
        crate::verify_schedule(
            Schedule { pipeline_stages: 6, ..apple_sched },
            &TargetModel::APPLE_M4
        ),
        Err(crate::ScheduleError::SharedMemExceeded { required: 49_152, available: 32_768 })
    );
    assert_eq!(
        crate::verify_schedule(
            Schedule { swizzle: Swizzle::NONE, ..apple_sched },
            &TargetModel::APPLE_M4
        ),
        Err(crate::ScheduleError::BankConflict(crate::BankConflict {
            access_axis: AccessAxis::Col,
            worst_way: 32,
            bank: 0,
        }))
    );
    Ok(())
}

#[test]
fn worklist_monoid_reduction_and_ray_bounce_simulation() {
    // 1. Monoid identities & reduce_tree vs reduce_seq across multiple lengths.
    assert_eq!(crate::reduce_tree::<AddF32>(&[]), AddF32(0.0));
    assert_eq!(crate::reduce_tree::<MinF32>(&[]), MinF32(f32::INFINITY));
    assert_eq!(crate::reduce_tree::<MaxF32>(&[]), MaxF32(f32::NEG_INFINITY));
    assert_eq!(crate::reduce_tree::<AddU32>(&[]), AddU32(0));

    let mut u_vals = [AddU32(0); 65];
    let mut f_vals = [AddF32(0.0); 65];
    let mut min_vals = [MinF32(0.0); 65];
    let mut max_vals = [MaxF32(0.0); 65];
    for i in 0..65usize {
        let v = (to_u32(i).wrapping_mul(37).wrapping_add(11)) % 100;
        let fv = to_f32(v) * 0.25 - 10.0;
        u_vals[i] = AddU32(v);
        f_vals[i] = AddF32(fv);
        min_vals[i] = MinF32(fv);
        max_vals[i] = MaxF32(fv);
    }

    for len in [1usize, 2, 3, 4, 5, 7, 8, 13, 32, 65] {
        assert_eq!(crate::reduce_tree(&u_vals[..len]), crate::reduce_seq(&u_vals[..len]));
        assert_eq!(crate::reduce_tree(&min_vals[..len]), crate::reduce_seq(&min_vals[..len]));
        assert_eq!(crate::reduce_tree(&max_vals[..len]), crate::reduce_seq(&max_vals[..len]));
        let t_sum = crate::reduce_tree(&f_vals[..len]).0;
        let s_sum = crate::reduce_seq(&f_vals[..len]).0;
        assert!((t_sum - s_sum).abs() < 1e-5, "len={len}: tree={t_sum} vs seq={s_sum}");
    }

    // Non-commutative monoid (2x2 matrix product) proves reduce_tree preserves operand order!
    #[derive(Copy, Clone, Debug)]
    struct Mat2Mul(Mat2);
    impl Monoid for Mat2Mul {
        fn identity() -> Self {
            Self(Mat2::IDENTITY)
        }
        fn combine(a: Self, b: Self) -> Self {
            Self(a.0 * b.0)
        }
    }
    let mats = [
        Mat2Mul(Mat2::from_cols(vec2(1.0, 2.0), vec2(3.0, 4.0))),
        Mat2Mul(Mat2::from_cols(vec2(0.5, -1.0), vec2(2.0, 1.5))),
        Mat2Mul(Mat2::from_cols(vec2(2.0, 0.0), vec2(-0.5, 1.0))),
        Mat2Mul(Mat2::from_cols(vec2(1.0, -0.5), vec2(0.25, 2.0))),
        Mat2Mul(Mat2::from_cols(vec2(-1.0, 1.0), vec2(1.0, 0.5))),
    ];
    let mt = crate::reduce_tree(&mats).0;
    let ms = crate::reduce_seq(&mats).0;
    assert!((mt.cols[0] - ms.cols[0]).length() < 1e-5);
    assert!((mt.cols[1] - ms.cols[1]).length() < 1e-5);

    // 2. Bounded Worklist push/pop/compact_in_place.
    let mut wl = Worklist::<u32, 4>::new();
    assert!(wl.is_empty());
    assert_eq!(wl.remaining(), 4);
    for x in 1..=4u32 {
        assert_eq!(wl.push(x), Ok(()));
    }
    assert_eq!(wl.push(5), Err(crate::WorklistFull));
    assert_eq!(wl.compact_in_place(|x| x % 2 == 0), 2);
    assert_eq!(wl.len(), 2);
    assert_eq!(wl.remaining(), 2);
    assert_eq!(wl.pop(), Some(4));
    assert_eq!(wl.pop(), Some(2));
    assert_eq!(wl.pop(), None);

    // 3. Multi-wave ray-bounce wavefront simulation with exact wave stats & cap handling.
    #[derive(Copy, Clone)]
    struct BounceRay {
        depth: u8,
        energy: f32,
    }
    let primary = [BounceRay { depth: 0, energy: 1.0 }; 4];

    // Uncapped (CAP=32): wave 1 processes 4 (spawns 8), wave 2 processes 8 (spawns 16), wave 3 processes 16.
    let mut total_energy = 0.0f32;
    let stats = crate::run_worklist::<BounceRay, 32, _>(&primary, 8, |ray, spawn| {
        total_energy += ray.energy;
        if ray.depth < 2 {
            let child = BounceRay { depth: ray.depth + 1, energy: ray.energy * 0.5 };
            assert!(spawn(child));
            assert!(spawn(child));
        }
    });
    assert_eq!(stats, WorklistStats { processed: 28, spawned: 24, waves: 3, dropped_on_cap: 0 });
    assert!((total_energy - 12.0).abs() < 1e-6);

    // Capped (CAP=6): wave 1 spawns 6/8 (drops 2), wave 2 spawns 6/12 (drops 6), wave 3 processes 6.
    let mut rejected = 0u32;
    let capped = crate::run_worklist::<BounceRay, 6, _>(&primary, 8, |ray, spawn| {
        if ray.depth < 2 {
            let child = BounceRay { depth: ray.depth + 1, energy: ray.energy * 0.5 };
            for _ in 0..2 {
                if !spawn(child) {
                    rejected += 1;
                }
            }
        }
    });
    assert_eq!(capped, WorklistStats { processed: 16, spawned: 12, waves: 3, dropped_on_cap: 8 });
    assert_eq!(rejected, capped.dropped_on_cap);

    // Wave limit (max_waves=2) bounds execution cleanly without unbounded recursion.
    let bounded = crate::run_worklist::<BounceRay, 32, _>(&primary, 2, |ray, spawn| {
        if ray.depth < 2 {
            let child = BounceRay { depth: ray.depth + 1, energy: ray.energy * 0.5 };
            assert!(spawn(child));
            assert!(spawn(child));
        }
    });
    assert_eq!(bounded, WorklistStats { processed: 12, spawned: 24, waves: 2, dropped_on_cap: 0 });
}

#[test]
fn flash_attention_matches_naive_attention_across_tile_sizes_and_causal_modes() -> Result<(), crate::AttentionError> {
    // Deterministic pseudo-random filler in [-2.0, 2.0] (zero heap allocation).
    fn fill_deterministic(buf: &mut [f32], mut seed: u32) {
        for slot in buf.iter_mut() {
            seed = seed.wrapping_mul(1_664_525).wrapping_add(1_013_904_223);
            let unit = to_f32(seed >> 8) / to_f32(1u32 << 24);
            *slot = unit * 4.0 - 2.0;
        }
    }

    // Case 1: Square self-attention (seq_q=16, seq_kv=16, head_dim=8), causal & non-causal,
    // across exact, non-dividing, and oversized tile sizes `bc`.
    let (seq_q, seq_kv, head_dim) = (16usize, 16usize, 8usize);
    let mut q = [0.0f32; 16 * 8];
    let mut k = [0.0f32; 16 * 8];
    let mut v = [0.0f32; 16 * 8];
    fill_deterministic(&mut q, 0x1234_5678);
    fill_deterministic(&mut k, 0x9abc_def0);
    fill_deterministic(&mut v, 0x0fed_cba9);
    let scale = 1.0 / sqrt(to_f32(to_u32(head_dim)));

    for causal in [false, true] {
        let mut naive_out = [0.0f32; 16 * 8];
        crate::naive_attention_f32(
            &q,
            &k,
            &v,
            &mut naive_out,
            seq_q,
            seq_kv,
            head_dim,
            scale,
            causal,
        )?;

        for bc in [1usize, 2, 3, 4, 5, 7, 8, 16, 32] {
            let mut flash_out = [0.0f32; 16 * 8];
            crate::flash_attention_f32(
                &q,
                &k,
                &v,
                &mut flash_out,
                seq_q,
                seq_kv,
                head_dim,
                scale,
                causal,
                bc,
            )?;

            for (idx, (&got, &want)) in flash_out.iter().zip(naive_out.iter()).enumerate() {
                assert!(
                    (got - want).abs() < 1e-5,
                    "self-attn mismatch causal={causal} bc={bc} idx={idx}: flash={got} naive={want}"
                );
            }
        }
    }

    // Case 2: Rectangular cross-attention (seq_q=11, seq_kv=19, head_dim=6).
    let (rq, rkv, rd) = (11usize, 19usize, 6usize);
    let mut qr = [0.0f32; 11 * 6];
    let mut kr = [0.0f32; 19 * 6];
    let mut vr = [0.0f32; 19 * 6];
    fill_deterministic(&mut qr, 0x55aa_1122);
    fill_deterministic(&mut kr, 0x3344_7788);
    fill_deterministic(&mut vr, 0xdead_beef);
    let rscale = 1.0 / sqrt(to_f32(to_u32(rd)));

    for causal in [false, true] {
        let mut naive_r = [0.0f32; 11 * 6];
        crate::naive_attention_f32(&qr, &kr, &vr, &mut naive_r, rq, rkv, rd, rscale, causal)?;

        for bc in [1usize, 3, 4, 7, 19] {
            let mut flash_r = [0.0f32; 11 * 6];
            crate::flash_attention_f32(
                &qr,
                &kr,
                &vr,
                &mut flash_r,
                rq,
                rkv,
                rd,
                rscale,
                causal,
                bc,
            )?;
            for (idx, (&got, &want)) in flash_r.iter().zip(naive_r.iter()).enumerate() {
                assert!(
                    (got - want).abs() < 1e-5,
                    "cross-attn mismatch causal={causal} bc={bc} idx={idx}: flash={got} naive={want}"
                );
            }
        }
    }

    // Case 3: Large logits (scale = 5.0) stress online-softmax rescaling without NaN/Inf.
    let mut naive_hi = [0.0f32; 16 * 8];
    let mut flash_hi = [0.0f32; 16 * 8];
    crate::naive_attention_f32(&q, &k, &v, &mut naive_hi, seq_q, seq_kv, head_dim, 5.0, false)?;
    crate::flash_attention_f32(&q, &k, &v, &mut flash_hi, seq_q, seq_kv, head_dim, 5.0, false, 3)?;
    for (&got, &want) in flash_hi.iter().zip(naive_hi.iter()) {
        assert!(
            got.is_finite() && (got - want).abs() < 1e-5,
            "high-logit flash={got} naive={want}"
        );
    }

    // Case 4: Typed validation errors.
    let mut dummy = [0.0f32; 4];
    assert_eq!(
        crate::flash_attention_f32(
            &q,
            &k,
            &v,
            &mut flash_hi,
            seq_q,
            seq_kv,
            head_dim,
            scale,
            false,
            0
        ),
        Err(crate::AttentionError::ZeroTileSize)
    );
    assert_eq!(
        crate::flash_attention_f32(
            &q, &k, &v, &mut dummy, seq_q, seq_kv, head_dim, scale, false, 4
        ),
        Err(crate::AttentionError::BufferTooSmall { name: "out", required: 128, actual: 4 })
    );
    Ok(())
}

#[crate::kernel(threads = (8, 8), ir)]
fn rt_tex_ir_cs(t: Thread, scene: &Tlas, out_tex: &Texture2dWrite) {
    let gid: UVec3 = t.global();
    let hit: RtHit =
        scene.trace_closest(vec3(0.0, 0.0, 5.0), vec3(0.0, 0.0, -1.0), 0.001, 50.0, 0xFFu32);
    if hit.hit != 0u32 {
        let shadowed: bool =
            scene.trace_occluded(vec3(0.0, 0.0, 0.0), vec3(0.0, 1.0, 0.0), 0.001, 10.0, 0xFFu32);
        if shadowed {
            out_tex.store(uvec2(gid.x, gid.y), vec4(0.2, 0.2, 0.2, 1.0));
        } else {
            out_tex.store(uvec2(gid.x, gid.y), vec4(1.0, 0.8, 0.4, 1.0));
        }
    } else {
        out_tex.store(uvec2(gid.x, gid.y), vec4(0.0, 0.0, 0.0, 1.0));
    }
}

#[test]
fn pure_rust_hardware_rt_and_texture_write_kernel_cpu_and_msl() -> Result<(), &'static str> {
    use crate::emit::{IrEntry, IrTy, ShaderModule, StackWriter, emit_msl, emit_wgsl};

    // 1. Verify exact compile-time Metal slots for `&Tlas` (buffer 0) and `&Texture2dWrite` (texture 0).
    assert_eq!(rt_tex_ir_cs::scene, Slot { table: Table::Buffer, index: 0 });
    assert_eq!(rt_tex_ir_cs::out_tex, Slot { table: Table::Texture, index: 0 });
    assert!(!rt_tex_ir_cs::IR_BODY.is_empty());

    // 2. Execute the exact same `#[gpu::kernel]` function directly on CPU over `HostTlas` + `HostTexture2dWrite`.
    let tris = [Triangle::new(vec3(-2.0, -2.0, 0.0), vec3(2.0, -2.0, 0.0), vec3(0.0, 2.0, 0.0))];
    let tlas = Tlas::from_triangles(&tris);
    let mut pixels = [Vec4::splat(0.0); 4];
    let tex = Texture2dWrite::from_rgba32f_mut(2, 2, &mut pixels)?;
    let t = Thread::new_for_tests(uvec3(1, 0, 0), uvec3(1, 0, 0), uvec3(0, 0, 0));
    rt_tex_ir_cs(t, &tlas, tex.as_ref());
    drop(tex);
    assert_eq!(pixels[1], vec4(1.0, 0.8, 0.4, 1.0));

    // 3. Emit Metal 3.2 MSL directly from the Rust kernel IR — zero handwritten MSL!
    let module = ShaderModule {
        structs: &[],
        helpers: &[],
        entries: &[IrEntry {
            desc: &rt_tex_ir_cs::ENTRY,
            param_types: &[IrTy::Void, IrTy::Void, IrTy::Void],
            body: rt_tex_ir_cs::IR_BODY,
        }],
    };
    let mut msl = StackWriter::<4096>::new();
    assert_eq!(emit_msl(&module, &mut msl), Ok(()), "MSL fits");
    let src = msl.as_str();
    assert!(src.contains("#include <metal_raytracing>"), "missing metal_raytracing include: {src}");
    assert!(src.contains("struct RtHit"), "missing RtHit struct: {src}");
    assert!(
        src.contains("_gpu_trace_closest(scene,"),
        "missing hardware trace_closest call: {src}"
    );
    assert!(
        src.contains("_gpu_trace_occluded(scene,"),
        "missing hardware trace_occluded call: {src}"
    );
    assert!(
        src.contains("texture2d<float, access::write> out_tex [[texture(0)]]"),
        "missing write-access swapchain texture binding: {src}"
    );
    assert!(src.contains("out_tex.write("), "missing texture write call: {src}");

    // 4. Emit WGSL as well without panicking.
    let mut wgsl = StackWriter::<4096>::new();
    assert_eq!(emit_wgsl(&module, &mut wgsl), Ok(()), "WGSL fits");
    assert!(wgsl.as_str().contains("texture_storage_2d<rgba8unorm, write>"));
    assert!(wgsl.as_str().contains("textureStore(out_tex,"));
    Ok(())
}

// ---------------------------------------------------------------------------
// Wave 1 Lane C Tests: atan2, select, lossless splat, threadgroup SRAM FFT128,
// and Single-Source-of-Truth Vessel CAD/Physics Blueprint
// ---------------------------------------------------------------------------

#[crate::helper]
fn atan2_select_splat_helper(y: f32, x: f32, flag: bool) -> Vec3 {
    let ang: f32 = atan2(y, x);
    let chosen: f32 = select(flag, ang + 1.0, ang - 2.0);
    let big: Vec3 = Vec3::splat((chosen * 0.5 + sin(ang) * cos(ang)) / (1.0 + abs(x) + abs(y)));
    big
}

#[test]
fn atan2_and_select_cpu_msl_and_wgsl_argument_order() -> core::fmt::Result {
    use crate::emit::{ShaderModule, StackWriter, emit_msl, emit_wgsl};

    // 1. CPU `atan2` across all 4 quadrants.
    assert!((atan2(1.0, 1.0) - core::f32::consts::FRAC_PI_4).abs() < 1e-6);
    assert!((atan2(1.0, -1.0) - 3.0 * core::f32::consts::FRAC_PI_4).abs() < 1e-6);
    assert!((atan2(-1.0, -1.0) + 3.0 * core::f32::consts::FRAC_PI_4).abs() < 1e-6);
    assert!((atan2(-1.0, 1.0) + core::f32::consts::FRAC_PI_4).abs() < 1e-6);

    // 2. CPU `select(cond, when_true, when_false)` for f32, Vec2, Vec3, Vec4, u32, i32.
    assert_eq!(select(true, 10.0_f32, -5.0_f32), 10.0);
    assert_eq!(select(false, 10.0_f32, -5.0_f32), -5.0);
    assert_eq!(select(true, vec2(1.0, 2.0), vec2(3.0, 4.0)), vec2(1.0, 2.0));
    assert_eq!(select(false, vec2(1.0, 2.0), vec2(3.0, 4.0)), vec2(3.0, 4.0));
    assert_eq!(select(true, vec3(1.0, 2.0, 3.0), vec3(4.0, 5.0, 6.0)), vec3(1.0, 2.0, 3.0));
    assert_eq!(select(false, vec3(1.0, 2.0, 3.0), vec3(4.0, 5.0, 6.0)), vec3(4.0, 5.0, 6.0));
    assert_eq!(select(true, vec4(1.0, 2.0, 3.0, 4.0), Vec4::splat(9.0)), vec4(1.0, 2.0, 3.0, 4.0));
    assert_eq!(select(false, vec4(1.0, 2.0, 3.0, 4.0), Vec4::splat(9.0)), Vec4::splat(9.0));
    assert_eq!(select(true, 42u32, 99u32), 42u32);
    assert_eq!(select(false, 42u32, 99u32), 99u32);
    assert_eq!(select(true, -7i32, 13i32), -7i32);
    assert_eq!(select(false, -7i32, 13i32), 13i32);

    // 3. CPU execution of the `#[gpu::helper]` matches direct computation.
    let v_true = atan2_select_splat_helper(1.0, 1.0, true);
    let v_false = atan2_select_splat_helper(1.0, 1.0, false);
    assert!(v_true.x > v_false.x);
    assert_eq!(v_true.x, v_true.y);
    assert_eq!(v_true.y, v_true.z);

    // 4. Emit MSL & WGSL and verify exact `atan2(y, x)`, exact `select` operand order,
    //    and non-truncated `Vec3::splat` of a complex expression!
    let module =
        ShaderModule { structs: &[], helpers: &[atan2_select_splat_helper::IR], entries: &[] };

    let mut msl = StackWriter::<4096>::new();
    emit_msl(&module, &mut msl)?;
    let msl_src = msl.as_str();
    assert!(msl_src.contains("atan2(y, x)"), "MSL missing atan2(y, x): {msl_src}");
    assert!(
        msl_src.contains("((flag) ? ((ang + 1.0)) : ((ang - 2.0)))"),
        "MSL select branch order wrong: {msl_src}"
    );
    assert_eq!(
        msl_src.matches("abs(y)").count(),
        3,
        "MSL Vec3::splat(complex_expr) truncated: {msl_src}"
    );

    let mut wgsl = StackWriter::<4096>::new();
    emit_wgsl(&module, &mut wgsl)?;
    let wgsl_src = wgsl.as_str();
    assert!(wgsl_src.contains("atan2(y, x)"), "WGSL missing atan2(y, x): {wgsl_src}");
    // WGSL `select(false_val, true_val, cond)` MUST place `(ang - 2.0)` first and `(ang + 1.0)` second!
    assert!(
        wgsl_src.contains("select((ang - 2.0), (ang + 1.0), flag)"),
        "WGSL select(false, true, cond) operand order wrong: {wgsl_src}"
    );
    assert_eq!(
        wgsl_src.matches("abs(y)").count(),
        3,
        "WGSL Vec3::splat(complex_expr) truncated: {wgsl_src}"
    );
    Ok(())
}

#[crate::kernel(threads = (128, 1), ir)]
fn fft128_sram_ir_cs(
    t: Thread,
    src_re: &[f32],
    src_im: &[f32],
    dst_re: &RawOut<f32>,
    dst_im: &RawOut<f32>,
) {
    let mut s_re: [f32; 128] = workgroup_shared();
    let mut s_im: [f32; 128] = workgroup_shared();
    let tid: u32 = t.local().x;
    let rev: u32 = crate::fft::bit_reverse_7(tid);
    s_re[crate::usize_from_u32(tid)] = at(src_re, rev);
    s_im[crate::usize_from_u32(tid)] = at(src_im, rev);
    workgroup_barrier();

    for stage in 0u32..7u32 {
        let half: u32 = 1u32 << stage;
        let is_upper: bool = (tid & half) == 0u32;
        let partner: u32 = tid ^ half;
        let even_idx: u32 = select(is_upper, tid, partner);
        let odd_idx: u32 = select(is_upper, partner, tid);
        let j: u32 = tid & (half - 1u32);
        let ang: f32 = 3.14159265 * (to_f32(j) / to_f32(half));
        let c: f32 = cos(ang);
        let s: f32 = sin(ang);
        let u_re: f32 = s_re[crate::usize_from_u32(even_idx)];
        let u_im: f32 = s_im[crate::usize_from_u32(even_idx)];
        let v_re: f32 = s_re[crate::usize_from_u32(odd_idx)];
        let v_im: f32 = s_im[crate::usize_from_u32(odd_idx)];
        let t_re: f32 = v_re * c - v_im * s;
        let t_im: f32 = v_re * s + v_im * c;
        let out_re: f32 = select(is_upper, u_re + t_re, u_re - t_re);
        let out_im: f32 = select(is_upper, u_im + t_im, u_im - t_im);
        workgroup_barrier();
        s_re[crate::usize_from_u32(tid)] = out_re;
        s_im[crate::usize_from_u32(tid)] = out_im;
        workgroup_barrier();
    }

    // SAFETY: This single-group FFT fixture assigns each of the 128 lanes
    // its own local x in both destinations. RawOut checks both bounds.
    unsafe {
        dst_re.write(crate::usize_from_u32(tid), s_re[crate::usize_from_u32(tid)]);
        dst_im.write(crate::usize_from_u32(tid), s_im[crate::usize_from_u32(tid)]);
    }
}

#[crate::kernel(threads = (32, 1), ir)]
fn turbofish_shared_ir_cs(t: Thread, out: &RawOut<Vec4>) {
    let mut tile = workgroup_shared::<Vec4, 32>();
    let tid: u32 = t.local().x;
    tile[crate::usize_from_u32(tid)] = vec4(to_f32(tid), 1.0, 2.0, 3.0);
    workgroup_barrier();
    let v: Vec4 = tile[crate::usize_from_u32(tid ^ 1u32)];
    // SAFETY: This fixture uses one 32-lane group. Each lane owns its
    // local x in the output, with bounds checked by RawOut.
    unsafe {
        out.write(crate::usize_from_u32(tid), v);
    }
}

#[test]
fn threadgroup_shared_memory_and_radix2_fft128_cpu_and_gpu_ir() -> core::fmt::Result {
    use crate::emit::{IrEntry, IrTy, ShaderModule, StackWriter, emit_msl, emit_wgsl};
    use crate::fft::{bit_reverse_7, dft128_reference_cpu, fft128_radix2_cpu};

    // 1. Verify `bit_reverse_7` is an exact involution & bijection on 0..128.
    assert_eq!(bit_reverse_7(0), 0);
    assert_eq!(bit_reverse_7(1), 64);
    assert_eq!(bit_reverse_7(64), 1);
    assert_eq!(bit_reverse_7(3), 96);
    assert_eq!(bit_reverse_7(127), 127);
    let mut seen = [false; 128];
    for i in 0u32..128u32 {
        let r = bit_reverse_7(i);
        assert!(r < 128);
        assert_eq!(bit_reverse_7(r), i, "bit_reverse_7 must be an involution at {i}");
        assert!(!seen[crate::usize_from_u32(r)], "bit_reverse_7 collision at {i} -> {r}");
        seen[crate::usize_from_u32(r)] = true;
    }

    // 2. Verify `fft128_radix2_cpu` matches `dft128_reference_cpu` to `< 1e-4` for BOTH
    //    forward (`inverse = false`) and inverse (`inverse = true`), plus exact round-trip!
    let mut in_re = [0.0f32; 128];
    let mut in_im = [0.0f32; 128];
    for i in 0..128usize {
        let x = to_f32(to_u32(i));
        in_re[i] =
            sin(x * 0.37) * 1.2 + cos(x * 1.13) * 0.65 + to_f32(to_u32((i * 19 + 7) % 11)) * 0.08 - 0.4;
        in_im[i] =
            cos(x * 0.53) * 0.9 - sin(x * 1.71) * 0.45 + to_f32(to_u32((i * 23 + 3) % 9)) * 0.06 - 0.25;
    }

    for inverse in [false, true] {
        let (ref_re, ref_im) = dft128_reference_cpu(&in_re, &in_im, inverse);
        let mut fft_re = in_re;
        let mut fft_im = in_im;
        fft128_radix2_cpu(&mut fft_re, &mut fft_im, inverse);
        for k in 0..128usize {
            let err_re = (fft_re[k] - ref_re[k]).abs();
            let err_im = (fft_im[k] - ref_im[k]).abs();
            assert!(
                err_re < 1e-4 && err_im < 1e-4,
                "FFT128 vs DFT128 mismatch (inverse={inverse}, k={k}): \
                 got ({}, {}), want ({}, {}), err=({err_re}, {err_im})",
                fft_re[k],
                fft_im[k],
                ref_re[k],
                ref_im[k]
            );
        }
    }

    // Round-trip: IFFT(FFT(x)) / 128.0 == x.
    let mut rt_re = in_re;
    let mut rt_im = in_im;
    fft128_radix2_cpu(&mut rt_re, &mut rt_im, false);
    fft128_radix2_cpu(&mut rt_re, &mut rt_im, true);
    for k in 0..128usize {
        assert!((rt_re[k] / 128.0 - in_re[k]).abs() < 1e-4, "roundtrip re mismatch at {k}");
        assert!((rt_im[k] / 128.0 - in_im[k]).abs() < 1e-4, "roundtrip im mismatch at {k}");
    }

    // 3. Emit Metal 3.2 MSL & WGSL for the live 128-point on-chip `threadgroup` SRAM FFT kernel
    //    AND the turbofish `workgroup_shared::<Vec4, 32>()` kernel!
    let module = ShaderModule {
        structs: &[],
        helpers: &[bit_reverse_7::IR],
        entries: &[
            IrEntry {
                desc: &fft128_sram_ir_cs::ENTRY,
                param_types: &[IrTy::Void, IrTy::F32, IrTy::F32, IrTy::F32, IrTy::F32],
                body: fft128_sram_ir_cs::IR_BODY,
            },
            IrEntry {
                desc: &turbofish_shared_ir_cs::ENTRY,
                param_types: &[IrTy::Void, IrTy::Vec4],
                body: turbofish_shared_ir_cs::IR_BODY,
            },
        ],
    };

    let mut msl = StackWriter::<8192>::new();
    emit_msl(&module, &mut msl)?;
    let msl_src = msl.as_str();
    assert!(msl_src.contains("uint bit_reverse_7(uint x)"), "MSL missing bit_reverse_7: {msl_src}");
    assert!(
        msl_src.contains("threadgroup float s_re[128];"),
        "MSL missing threadgroup s_re: {msl_src}"
    );
    assert!(
        msl_src.contains("threadgroup float s_im[128];"),
        "MSL missing threadgroup s_im: {msl_src}"
    );
    assert!(
        msl_src.contains("threadgroup float4 tile[32];"),
        "MSL missing threadgroup tile: {msl_src}"
    );
    assert!(
        msl_src.contains("threadgroup_barrier(mem_flags::mem_threadgroup | mem_flags::mem_device);"),
        "MSL missing threadgroup_barrier: {msl_src}"
    );
    assert!(
        msl_src.contains("((is_upper) ? ((u_re + t_re)) : ((u_re - t_re)))"),
        "MSL missing select: {msl_src}"
    );

    let mut wgsl = StackWriter::<8192>::new();
    emit_wgsl(&module, &mut wgsl)?;
    let wgsl_src = wgsl.as_str();
    assert!(
        wgsl_src.contains("var<workgroup> s_re: array<f32, 128>;"),
        "WGSL missing s_re: {wgsl_src}"
    );
    assert!(
        wgsl_src.contains("var<workgroup> s_im: array<f32, 128>;"),
        "WGSL missing s_im: {wgsl_src}"
    );
    assert!(
        wgsl_src.contains("var<workgroup> tile: array<vec4<f32>, 32>;"),
        "WGSL missing tile: {wgsl_src}"
    );
    assert!(wgsl_src.contains("workgroupBarrier();"), "WGSL missing workgroupBarrier: {wgsl_src}");
    assert!(
        wgsl_src.contains("@compute @workgroup_size(128, 1, 1)"),
        "WGSL missing workgroup_size: {wgsl_src}"
    );
    assert!(
        wgsl_src.contains("select((u_re - t_re), (u_re + t_re), is_upper)"),
        "WGSL missing select(false, true, cond): {wgsl_src}"
    );
    // Verify `var<workgroup>` is hoisted to module scope (before `fn fft128_sram_ir_cs`).
    let wg_pos = wgsl_src.find("var<workgroup> s_re");
    let fn_pos = wgsl_src.find("fn fft128_sram_ir_cs");
    assert!(
        matches!((wg_pos, fn_pos), (Some(decl), Some(entry)) if decl < entry),
        "WGSL var<workgroup> must be hoisted to module scope"
    );
    Ok(())
}

#[test]
fn vessel_blueprint_invariants_cpu_and_shader_ir() -> core::fmt::Result {
    use crate::emit::{ShaderModule, StackWriter, emit_msl, emit_wgsl};
    use crate::vessel_blueprint::{
        LOWER_DECK_CEILING_Y, VESSEL_BLUEPRINT_IR, bridge_stair_y, bulwark_top_y,
        companionway_stair_y, hull_half_beam, hull_waterline_sdf, is_deck_swe_obstacle,
        is_in_porthole_pocket, is_inside_rain_shelter, is_inside_watertight_hull, main_deck_y,
        weather_deck_y,
    };

    // 1. Hull half-beam matches North Atlantic Brigantine max beam (4.04 m half-beam at midship)
    //    and tapers to 0 at the bow stem (-10.6 m).
    assert!((hull_half_beam(0.0) - 4.04).abs() < 1e-5);
    assert_eq!(hull_half_beam(-10.6), 0.0);
    assert!(hull_half_beam(8.8) > 3.0 && hull_half_beam(8.8) < 4.04);

    // 2. Porthole pockets open at |x| = 2.84 for both forward (-1.60) and aft (4.20) portholes
    //    so exterior ocean presses right up against the glass.
    for side in [-1.0_f32, 1.0] {
        for pz in [-1.60_f32, 4.20] {
            let px = side * 2.84;
            assert!(
                is_in_porthole_pocket(px, -0.05, pz),
                "porthole pocket must open at ({px}, -0.05, {pz})"
            );
            assert!(
                !is_inside_watertight_hull(px, -0.05, pz),
                "watertight hull must carve porthole pocket at ({px}, -0.05, {pz})"
            );
        }
    }

    // 3. Interior Lower-Deck cabin (|x| < 2.60) is strictly watertight AND rain-sheltered!
    for &(x, y, z) in &[
        (0.0_f32, -0.50_f32, 0.0_f32),
        (2.50, -0.05, -1.60),
        (-2.50, -0.05, 4.20),
        (0.0, -1.20, 6.0),
    ] {
        assert!(
            !is_in_porthole_pocket(x, y, z),
            "interior ({x}, {y}, {z}) must not be in porthole pocket"
        );
        assert!(is_inside_watertight_hull(x, y, z), "interior ({x}, {y}, {z}) must be watertight");
        assert!(is_inside_rain_shelter(x, y, z), "interior ({x}, {y}, {z}) must be rain-sheltered");
    }
    // Wheelhouse Bridge interior is also watertight & rain-sheltered, while open deck is exposed to rain.
    assert!(is_inside_watertight_hull(0.0, 2.8, 5.5));
    assert!(is_inside_rain_shelter(0.0, 2.8, 5.5));
    assert!(!is_inside_rain_shelter(1.6, 1.5, -2.0));
    assert!(!is_inside_watertight_hull(6.0, 0.0, 0.0));

    // 4. Weather deck sits strictly above cabin ceiling (0.58 m) and strictly below bulwark rail!
    for step in 0u8..=40 {
        let z = -10.2 + f32::from(step) * (18.8 / 40.0);
        let deck_center = weather_deck_y(0.0, z);
        let deck_edge = weather_deck_y(hull_half_beam(z) - 0.2, z);
        let rail = bulwark_top_y(z);
        assert!(deck_center >= main_deck_y(z), "deck crown >= base deck at z={z}");
        assert!(deck_center > LOWER_DECK_CEILING_Y, "weather deck above cabin ceiling at z={z}");
        assert!(deck_edge > LOWER_DECK_CEILING_Y, "weather deck edge above cabin ceiling at z={z}");
        assert!(deck_center < rail, "weather deck below bulwark top at z={z}");
    }

    // 5. Staircase endpoints match Floor 0 (-1.55), Floor 1 (0.72), Floor 2 (1.85).
    assert!((companionway_stair_y(-1.00) - 0.72).abs() < 1e-5);
    assert!((companionway_stair_y(2.00) - (-1.55)).abs() < 1e-5);
    assert!(companionway_stair_y(0.50) < 0.72 && companionway_stair_y(0.50) > -1.55);
    assert!((bridge_stair_y(1.40) - 0.72).abs() < 1e-5);
    assert!((bridge_stair_y(3.45) - 1.85).abs() < 1e-5);

    // 6. Companionway hatch coaming blocks deck SWE while open starboard walkway flows freely!
    assert!(is_deck_swe_obstacle(-0.60, 0.50), "companionway coaming must block deck SWE");
    assert!(is_deck_swe_obstacle(0.0, 3.40), "wheelhouse bulkhead must block deck SWE");
    assert!(!is_deck_swe_obstacle(1.80, 0.0), "open starboard deck walkway must allow SWE flow");
    assert!(!is_deck_swe_obstacle(-1.20, -5.0), "open foredeck must allow SWE flow");

    // 7. Hull waterline SDF is negative inside hull, positive outside hull.
    assert!(hull_waterline_sdf(0.0, 0.0) < -4.0);
    assert!(hull_waterline_sdf(6.0, 0.0) > 1.5);

    // 8. All 11 single-source-of-truth IR helpers emit clean MSL and WGSL.
    assert_eq!(VESSEL_BLUEPRINT_IR.len(), 11);
    let module = ShaderModule { structs: &[], helpers: VESSEL_BLUEPRINT_IR, entries: &[] };
    let mut msl = StackWriter::<16384>::new();
    emit_msl(&module, &mut msl)?;
    let msl_src = msl.as_str();
    for sym in [
        "float hull_half_beam(float z)",
        "float main_deck_y(float z)",
        "float weather_deck_y(float x, float z)",
        "float bulwark_top_y(float z)",
        "float companionway_stair_y(float z)",
        "float bridge_stair_y(float z)",
        "bool is_in_porthole_pocket(float x, float y, float z)",
        "bool is_inside_watertight_hull(float x, float y, float z)",
        "bool is_inside_rain_shelter(float x, float y, float z)",
        "bool is_deck_swe_obstacle(float x, float z)",
        "float hull_waterline_sdf(float x, float z)",
    ] {
        assert!(msl_src.contains(sym), "vessel blueprint MSL missing `{sym}`");
    }

    let mut wgsl = StackWriter::<16384>::new();
    emit_wgsl(&module, &mut wgsl)?;
    let wgsl_src = wgsl.as_str();
    for sym in [
        "fn hull_half_beam(z: f32) -> f32",
        "fn weather_deck_y(x: f32, z: f32) -> f32",
        "fn is_in_porthole_pocket(x: f32, y: f32, z: f32) -> bool",
        "fn is_inside_watertight_hull(x: f32, y: f32, z: f32) -> bool",
        "fn is_inside_rain_shelter(x: f32, y: f32, z: f32) -> bool",
        "fn is_deck_swe_obstacle(x: f32, z: f32) -> bool",
        "fn hull_waterline_sdf(x: f32, z: f32) -> f32",
    ] {
        assert!(wgsl_src.contains(sym), "vessel blueprint WGSL missing `{sym}`");
    }
    Ok(())
}

#[test]
fn dex_index_set_dps_out_and_dispatch_indexed_e2e() -> Result<(), &'static str> {
    use crate::compute::{DpsOut, IndexSet, IxSlice, ProdIx, RangeIx, TiledIx};
    use crate::cpu::{dispatch_indexed, dispatch_indexed_ix};

    // 1. Bijective ordinal round-trip for RangeIx, ProdIx, and TiledIx.
    type Outer = RangeIx<4>;
    type Inner = ProdIx<RangeIx<2>, RangeIx<3>>;
    type Space = TiledIx<Outer, Inner>;
    assert_eq!(Outer::LEN, 4);
    assert_eq!(Inner::LEN, 6);
    assert_eq!(Space::LEN, 24);
    assert_eq!(Outer::new(4), None);
    assert_eq!(Space::from_ordinal(24), None);

    for ord in 0..Space::LEN {
        let ix = Space::from_ordinal(ord).ok_or("in-bounds ordinal")?;
        assert_eq!(ix.to_ordinal(), ord);
        assert_eq!(ix.flat_ordinal(), ord);
    }

    // 2. Undersized slice refused once at construction for both IxSlice and DpsOut.
    let mut short = [0u32; 23];
    assert!(IxSlice::<Space, u32>::new(&short).is_none());
    assert!(DpsOut::<Space, u32>::new(&mut short).is_none());

    // 3. `dispatch_indexed` fills write-once DpsOut and returns sealed read-only slice.
    let mut backing = [0u32; 24];
    let dps = DpsOut::<Space, u32>::new(&mut backing).ok_or("DpsOut fits")?;
    let sealed = dispatch_indexed(dps, |ix| {
        to_u32(ix.outer.get()) * 100
            + to_u32(ix.inner.first().get()) * 10
            + to_u32(ix.inner.second().get())
    });
    assert_eq!(sealed.len(), 24);
    let view = IxSlice::<Space, u32>::new(sealed).ok_or("IxSlice wraps sealed DPS")?;
    let probe = TiledIx::new(
        RangeIx::<4>::new(2).ok_or("outer index")?,
        ProdIx::new(
            RangeIx::<2>::new(1).ok_or("first inner index")?,
            RangeIx::<3>::new(2).ok_or("second inner index")?,
        ),
    );
    assert_eq!(view.get(probe), Some(&212));
    assert_eq!(view.get_copy(probe), Some(212));

    // 4. `dispatch_indexed_ix` chains directly into a typed IxSlice.
    let mut doubled = [None; Space::LEN];
    let dps2 = DpsOut::<Space, Option<u32>>::new(&mut doubled).ok_or("DpsOut 2 fits")?;
    let doubled_view = dispatch_indexed_ix(dps2, |ix| view.get_copy(ix).map(|value| value * 2));
    assert_eq!(doubled_view.get_copy(probe), Some(Some(424)));
    assert!(doubled.iter().all(Option::is_some));
    Ok(())
}

#[test]
fn exo_rewrites_helion_bind_config_and_scheduled_gemm_bit_exact_e2e() -> Result<(), String> {
    use crate::cpu::execute_scheduled_gemm;
    use crate::layout::{CuteLayout, SpaceKind, Swizzle};
    use crate::schedule::{
        AxisBinding, ConfigSpace, LateConfig, LoopCursor, LoopNest, OptGoal, RewriteError,
        Schedule, TargetModel, bind_config, verify_schedule,
    };
    use blaze_hw_probe::{
        HardwareProfile, MatrixUnit, MemKind, MemLevel, ProblemSpec, SynthGoal, synthesize_schedule,
    };

    // 1. Exo 2 LoopNest rewrites: split, valid reorder, loop-carried reorder refusal, fuse,
    //    vectorize, bind, and bank-conflict / SRAM-checked stage_mem.
    let mut nest = LoopNest::matmul_canonical(64, 64, 32)
        .map_err(|err| format!("canonical GEMM nest: {err:?}"))?;
    assert_eq!(nest.num_loops, 3);
    let m_cur = nest.cursor_by_name("m").ok_or("m")?;
    let n_cur = nest.cursor_by_name("n").ok_or("n")?;
    let k_cur = nest.cursor_by_name("k").ok_or("k")?;

    // Non-divisible split refused loudly.
    assert_eq!(
        nest.split(m_cur, 12, "m_o", "m_i"),
        Err(RewriteError::NonDivisibleSplit { extent: 64, factor: 12 })
    );

    // Loop-carried dependency swaps across `k` refused loudly!
    assert_eq!(
        nest.reorder(n_cur, k_cur),
        Err(RewriteError::LoopCarriedDependency { outer: n_cur, inner: k_cur })
    );
    assert_eq!(
        nest.vectorize(k_cur, 4),
        Err(RewriteError::LoopCarriedDependency { outer: k_cur, inner: k_cur })
    );
    assert_eq!(
        nest.bind(k_cur, AxisBinding::BlockX),
        Err(RewriteError::LoopCarriedDependency { outer: k_cur, inner: k_cur })
    );

    // Swapping independent parallel axes `m` and `n` succeeds cleanly.
    nest.reorder(m_cur, n_cur)
        .map_err(|err| format!("independent m/n reorder succeeds: {err:?}"))?;
    assert_eq!(nest.get(LoopCursor(0)).map(|axis| axis.name), Some("n"));
    assert_eq!(nest.get(LoopCursor(1)).map(|axis| axis.name), Some("m"));
    nest.reorder(LoopCursor(0), LoopCursor(1))
        .map_err(|err| format!("restore m/n order: {err:?}"))?;

    // Split `m` -> (`m_blk`, `m_thr`), bind hardware axes, vectorize inner axis, and fuse/unfuse.
    let (m_blk, m_thr) = nest.split(LoopCursor(0), 32, "m_blk", "m_thr")
        .map_err(|err| format!("split m: {err:?}"))?;
    nest.bind(m_blk, AxisBinding::GridX).map_err(|err| format!("bind GridX: {err:?}"))?;
    nest.bind(m_thr, AxisBinding::BlockX).map_err(|err| format!("bind BlockX: {err:?}"))?;
    assert_eq!(
        nest.bind(LoopCursor(2), AxisBinding::GridX),
        Err(RewriteError::DuplicateAxisBinding(AxisBinding::GridX))
    );
    nest.vectorize(m_thr, 4).map_err(|err| format!("vectorize m_thr by 4: {err:?}"))?;

    let n_idx = nest.cursor_by_name("n").ok_or("n after split")?;
    let (n_blk, n_thr) = nest.split(n_idx, 32, "n_blk", "n_thr")
        .map_err(|err| format!("split n: {err:?}"))?;
    assert_eq!(
        nest.fuse(m_blk, n_thr, "bad_non_adj"),
        Err(RewriteError::NonAdjacentFuse { first: m_blk, second: n_thr })
    );
    let n_refused = nest.fuse(n_blk, n_thr, "n_fused")
        .map_err(|err| format!("fuse adjacent n_blk/n_thr: {err:?}"))?;
    assert_eq!(nest.get(n_refused).map(|axis| axis.extent), Some(64));

    // stage_mem refuses bank-conflicting naive 32x32 shared tile and accepts XOR-swizzled tile.
    let naive_a = CuteLayout::row_major(32, 32);
    assert!(matches!(
        nest.stage_mem("bad_a", SpaceKind::Shared, naive_a, 4, 1, &TargetModel::APPLE_M4),
        Err(RewriteError::BankConflict(_))
    ));
    let swizzled_a = CuteLayout::row_major(32, 32).with_swizzle(Swizzle::xor(5, 0, 5));
    nest.stage_mem("tile_a", SpaceKind::Shared, swizzled_a, 4, 2, &TargetModel::APPLE_M4)
        .map_err(|err| format!("swizzled tile_a fits M4 SRAM without bank conflicts: {err:?}"))?;
    assert!(matches!(
        nest.stage_mem("too_big", SpaceKind::Shared, swizzled_a, 4, 10, &TargetModel::APPLE_M4),
        Err(RewriteError::SharedMemExceeded { .. })
    ));

    // 2. VerifiedSchedule CuTe + TvLayout + TileLang layout graph integration.
    let sched = Schedule {
        tile_m: 32,
        tile_n: 32,
        tile_k: 32,
        elem_bytes: 4,
        pipeline_stages: 2,
        async_copy: false,
        producer_warpgroups: 0,
        consumer_warpgroups: 2,
        vector_width: 4,
        swizzle: Swizzle::xor(5, 0, 5),
        goal: OptGoal::MaxThroughput,
    };
    let verified = verify_schedule(sched, &TargetModel::APPLE_M4)
        .map_err(|err| format!("verify_schedule M4: {err:?}"))?;
    assert_eq!(verified.tile_a_layout(), swizzled_a);
    let tv = verified.tv_layout().map_err(|err| format!("tv_layout: {err:?}"))?;
    assert_eq!(tv.num_threads() * tv.vals_per_thread(), 32 * 32);
    let sol = verified.infer_tile_graph(&TargetModel::APPLE_M4)
        .map_err(|err| format!("infer_tile_graph: {err:?}"))?;
    assert_eq!(sol.layout(0), Some(swizzled_a));

    // 3. Helion ConfigSpace::enumerate_valid + LateConfig::from_synthesized + bind_config.
    let space =
        ConfigSpace::enumerate_valid(64, 64, 32, 4, OptGoal::MaxThroughput, &TargetModel::APPLE_M4);
    assert!(!space.is_empty(), "M4 config space must contain valid schedules");
    let best_cfg = space.best().ok_or("best config")?;
    let bound = bind_config(&nest, best_cfg, &TargetModel::APPLE_M4)
        .map_err(|err| format!("bind_config M4: {err:?}"))?;

    // Verify `LateConfig::from_synthesized` directly bridges `blaze_hw_probe::synthesize_schedule`.
    let mut prof = HardwareProfile {
        levels: [None; blaze_hw_probe::MAX_MEM_LEVELS],
        level_count: 0,
        warp_lanes: 32,
        max_threads_per_group: 1024,
        max_regs_per_thread: 128,
        has_async_dma: false,
        has_warp_spec: false,
        unified_memory: true,
        launch_overhead_ns: 4_000,
        matrix_unit: Some(MatrixUnit { tile_m: 8, tile_n: 8, tile_k: 8, peak_tflops: 16 }),
        scalar_peak_gflops: 10_000,
    };
    prof.push_level(MemLevel {
        kind: MemKind::SharedSram,
        capacity_bytes: 32 * 1024,
        bandwidth_gb_s: 2000,
        latency_ns: 12,
        bank_count: 32,
        word_bytes: 4,
        coalescing_bytes: 16,
    })
    .map_err(|err| format!("{err:?}"))?;
    prof.push_level(MemLevel {
        kind: MemKind::UnifiedDram,
        capacity_bytes: 16 * 1024 * 1024 * 1024,
        bandwidth_gb_s: 400,
        latency_ns: 110,
        bank_count: 0,
        word_bytes: 4,
        coalescing_bytes: 128,
    })
    .map_err(|err| format!("{err:?}"))?;
    let synth = synthesize_schedule(
        ProblemSpec { m: 128, n: 128, k: 64, elem_bytes: 4, goal: SynthGoal::MaxThroughput },
        &prof,
    )
    .map_err(|err| format!("synthesize_schedule on synthetic M4 profile: {err:?}"))?;
    let late_from_synth = LateConfig::from_synthesized(&synth, 4, OptGoal::MaxThroughput);
    let bound_synth = bind_config(&nest, late_from_synth, &TargetModel::APPLE_M4)
        .map_err(|err| format!("bind_config accepts LateConfig::from_synthesized: {err:?}"))?;

    // 4. `execute_scheduled_gemm` matches reference `(i, j, k)` matmul BIT-FOR-BIT across both
    //    tile-aligned (32x32x32) and odd non-multiple (19x23x37) dimensions!
    for &(m, n, k, kernel_ref) in &[(32usize, 32usize, 32usize, &bound), (19, 23, 37, &bound_synth)]
    {
        let mut a = Vec::with_capacity(m * k);
        let mut b = Vec::with_capacity(k * n);
        for idx in 0..(m * k) {
            a.push(to_f32(to_u32((idx * 17 + 3) % 29)) * 0.125 - 1.5);
        }
        for idx in 0..(k * n) {
            b.push(to_f32(to_u32((idx * 13 + 7) % 23)) * 0.25 - 2.0);
        }
        let mut c_ref = vec![0.0_f32; m * n];
        for i in 0..m {
            for j in 0..n {
                let mut acc = 0.0_f32;
                for kk in 0..k {
                    acc += a[i * k + kk] * b[kk * n + j];
                }
                c_ref[i * n + j] = acc;
            }
        }
        let mut c_sched = vec![0.0_f32; m * n];
        execute_scheduled_gemm(kernel_ref, &a, &b, &mut c_sched, m, n, k)
            .map_err(|err| format!("execute_scheduled_gemm succeeds: {err:?}"))?;
        for idx in 0..(m * n) {
            assert_eq!(
                c_sched[idx].to_bits(),
                c_ref[idx].to_bits(),
                "bit-exact GEMM mismatch at ({m}x{n}x{k}) idx={idx}: got {} vs ref {}",
                c_sched[idx],
                c_ref[idx]
            );
        }
    }
    Ok(())
}

#[test]
fn futhark_incremental_flattening_selection_and_oracle_parity_e2e() -> Result<(), crate::ScheduleError> {
    use crate::cpu::execute_flattened_reduce;
    use crate::schedule::{FlattenVersion, FlattenedKernelSet, ScheduleError, TargetModel};
    use crate::worklist::{AddF32, AddU32, MaxF32, MinF32};

    let set = FlattenedKernelSet::build(4096, 8192, 4, &TargetModel::APPLE_M4)?;

    // 1. Verify all 3 distinct Futhark flattening versions are selected for their exact regimes.
    assert_eq!(
        set.select_version(16, 256, &TargetModel::APPLE_M4),
        Ok(FlattenVersion::IntraGroupShared)
    );
    assert_eq!(
        set.select_version(2048, 16, &TargetModel::APPLE_M4),
        Ok(FlattenVersion::SequentialInner)
    );
    assert_eq!(
        set.select_version(8, 4096, &TargetModel::APPLE_M4),
        Ok(FlattenVersion::FlatSegmented)
    );
    assert_eq!(set.select_version(0, 64, &TargetModel::APPLE_M4), Err(ScheduleError::ZeroTileDim));

    // 2. Verify `execute_flattened_reduce` produces bit-exact identical results across all 3
    //    versions for AddU32, MaxF32, MinF32, and exact integer-valued AddF32.
    let (outer, inner) = (11usize, 37usize);
    let mut in_u32 = Vec::with_capacity(outer * inner);
    let mut in_max = Vec::with_capacity(outer * inner);
    let mut in_min = Vec::with_capacity(outer * inner);
    let mut in_f32 = Vec::with_capacity(outer * inner);
    for o in 0..outer {
        for i in 0..inner {
            let v = to_u32((o * 31 + i * 17 + 5) % 97);
            in_u32.push(AddU32(v));
            let fv = to_f32(v) - 48.0;
            in_max.push(MaxF32(fv));
            in_min.push(MinF32(fv));
            in_f32.push(AddF32(fv));
        }
    }

    let versions = [
        FlattenVersion::IntraGroupShared,
        FlattenVersion::SequentialInner,
        FlattenVersion::FlatSegmented,
    ];
    let mut out_u32 = [vec![AddU32(0); outer], vec![AddU32(0); outer], vec![AddU32(0); outer]];
    let mut out_max =
        [vec![MaxF32(0.0); outer], vec![MaxF32(0.0); outer], vec![MaxF32(0.0); outer]];
    let mut out_min =
        [vec![MinF32(0.0); outer], vec![MinF32(0.0); outer], vec![MinF32(0.0); outer]];
    let mut out_f32 =
        [vec![AddF32(0.0); outer], vec![AddF32(0.0); outer], vec![AddF32(0.0); outer]];

    for (vi, &ver) in versions.iter().enumerate() {
        execute_flattened_reduce(ver, outer, inner, &in_u32, &mut out_u32[vi])?;
        execute_flattened_reduce(ver, outer, inner, &in_max, &mut out_max[vi])?;
        execute_flattened_reduce(ver, outer, inner, &in_min, &mut out_min[vi])?;
        execute_flattened_reduce(ver, outer, inner, &in_f32, &mut out_f32[vi])?;
    }

    for vi in 1..3 {
        assert_eq!(out_u32[vi], out_u32[0], "AddU32 mismatch for {:?}", versions[vi]);
        assert_eq!(out_max[vi], out_max[0], "MaxF32 mismatch for {:?}", versions[vi]);
        assert_eq!(out_min[vi], out_min[0], "MinF32 mismatch for {:?}", versions[vi]);
        assert_eq!(out_f32[vi], out_f32[0], "AddF32 mismatch for {:?}", versions[vi]);
    }
    Ok(())
}

#[test]
fn emit_lir_bound_kernel_verified_gpu_air_e2e() -> Result<(), String> {
    use crate::emit_lir::{
        GpuBackendTarget, compile_bound_kernel_verified, lower_bound_kernel_to_gpu_air,
    };
    use crate::layout::{CuteLayout, SpaceKind, Swizzle};
    use crate::schedule::{
        AxisBinding, LateConfig, LoopNest, OptGoal, Schedule, TargetModel, bind_config,
    };
    use blaze_gpu_emit::gpu::{CuteLayoutAnnotation, CuteSwizzleAnnotation};
    use blaze_gpu_emit::AirGpuSafetyCert;
    use blaze_own::{Erased, Inline};

    let swizzle = Swizzle::xor(5, 0, 5);
    let sched = Schedule {
        tile_m: 32,
        tile_n: 32,
        tile_k: 32,
        elem_bytes: 4,
        pipeline_stages: 2,
        async_copy: false,
        producer_warpgroups: 0,
        consumer_warpgroups: 1,
        vector_width: 4,
        swizzle,
        goal: OptGoal::MaxThroughput,
    };

    let mut nest = LoopNest::matmul_canonical(64, 64, 32)
        .map_err(|err| format!("matmul nest: {err:?}"))?;
    let m_cur = nest.cursor_by_name("m").ok_or("missing m loop")?;
    let (m_blk, m_thr) = nest.split(m_cur, 32, "m_blk", "m_thr")
        .map_err(|err| format!("{err:?}"))?;
    nest.bind(m_blk, AxisBinding::GridX).map_err(|err| format!("{err:?}"))?;
    nest.bind(m_thr, AxisBinding::BlockX).map_err(|err| format!("{err:?}"))?;
    let tile_a = CuteLayout::row_major(32, 32).with_swizzle(swizzle);
    nest.stage_mem("tile_a", SpaceKind::Shared, tile_a, 4, 2, &TargetModel::APPLE_M4)
        .map_err(|err| format!("{err:?}"))?;
    let bound = bind_config(&nest, LateConfig::from_schedule(sched), &TargetModel::APPLE_M4)
        .map_err(|err| format!("bind_config: {err:?}"))?;

    // Keep the verified CuTe layout and swizzle in AIR, then compile through the unified emitter.
    let inline1 = Inline::<262_144>::new();
    let erased1 = Erased::new(&inline1);
    let cert1: AirGpuSafetyCert = with alloc = erased1.handle() {
        let module = lower_bound_kernel_to_gpu_air(&bound, "blaze_tiled_gemm")
            .map_err(|err| format!("BoundKernel lowers to GPU AIR: {err:?}"))?;
        let func = &module.funcs.as_slice()[0];
        let params = module.region_params(func.root_region);
        assert_eq!(module.shared_tiles.len(), 2);
        for &param in &params[4..6] {
            let Some(tile) = module.shared_tile(param) else {
                module.free();
                return Err("missing shared operand tile annotation".into());
            };
            assert_eq!(tile.layout, CuteLayoutAnnotation::row_major(32, 32));
            assert_eq!(tile.swizzle, Some(CuteSwizzleAnnotation::new(5, 0, 5)));
            assert_eq!(tile.shared_bytes, 4096);
        }
        module.free();
        let compiled = compile_bound_kernel_verified(
            &bound,
            "blaze_tiled_gemm",
            GpuBackendTarget::All,
        )
        .map_err(|err| format!("shared operand tiles emit on all backends: {err:?}"))?;

        let cert = compiled.safety_cert;
        assert_eq!(cert.uniform_barriers, 2, "both workgroup barriers verified uniform");
        assert_eq!(cert.statically_bounded_loops, 1, "K-loop statically proven finite");
        assert_eq!(cert.fuel_instrumented_loops, 0, "0% loop-fuel overhead");
        assert_eq!(cert.loop_fuel, None, "static K-loop needs no fuel instrumentation");
        assert_eq!(cert.shared_memory_bytes, 8192, "both shared tiles accounted in cert");
        assert_ne!(cert.digest, [0u8; 32], "BLAKE3 safety cert digest must be non-zero");

        let Some(msl) = compiled.msl_str() else {
            compiled.free();
            return Err("missing MSL output".into());
        };
        assert!(msl.contains("kernel void blaze_tiled_gemm("), "MSL missing entry:\n{msl}");
        assert!(msl.contains("threadgroup_barrier("), "MSL missing workgroup barrier:\n{msl}");
        assert_eq!(compiled.spirv_stats.map(|stats| stats.loop_merges), Some(1));
        assert!(compiled.ptx_str().is_some_and(|ptx| ptx.contains("bar.sync 0;")));

        compiled.free();
        cert
    };

    let inline2 = Inline::<262_144>::new();
    let erased2 = Erased::new(&inline2);
    let cert2: AirGpuSafetyCert = with alloc = erased2.handle() {
        let compiled = compile_bound_kernel_verified(
            &bound,
            "blaze_tiled_gemm",
            GpuBackendTarget::Wgsl,
        )
        .map_err(|err| format!("second compile succeeds: {err:?}"))?;
        let Some(wgsl) = compiled.wgsl_str() else {
            compiled.free();
            return Err("missing WGSL output".into());
        };
        assert!(
            wgsl.contains("@compute @workgroup_size(128, 1, 1)"),
            "WGSL missing wg size:\n{wgsl}"
        );
        assert!(wgsl.contains("fn blaze_tiled_gemm("), "WGSL missing entry:\n{wgsl}");
        assert!(wgsl.contains("workgroupBarrier();"), "WGSL missing barrier:\n{wgsl}");
        let cert = compiled.safety_cert;
        compiled.free();
        cert
    };

    assert_eq!(cert1, cert2, "AirGpuSafetyCert must be deterministic across runs and backends");
    Ok(())
}

#[test]
fn wgsl_discovers_resources_after_many_sibling_branches_and_operands() -> core::fmt::Result {
    use crate::emit::{IrEntry, IrExpr, IrStmt, IrTy, ShaderModule, StackWriter, emit_wgsl};

    let mut args = [IrExpr::LitU32(0); 65];
    args[64] = IrExpr::Index(&IrExpr::Var("_gpu_sizes"), &IrExpr::LitU32(0));
    let nested = [
        IrStmt::SharedArray { name: "tile", elem_ty: IrTy::U32, len: 32 },
        IrStmt::Let {
            name: "values",
            ty: None,
            mutable: false,
            init: IrExpr::Construct(IrTy::Array(&IrTy::U32, 65), &args),
        },
    ];
    let mut body = [IrStmt::If { cond: IrExpr::LitBool(true), then_body: &[], else_body: &[] }; 17];
    body[16] = IrStmt::If { cond: IrExpr::LitBool(true), then_body: &nested, else_body: &[] };
    let entry = IrEntry { desc: &flat_cs::ENTRY, param_types: &[IrTy::Void, IrTy::U32], body: &body };
    let module = ShaderModule { structs: &[], helpers: &[], entries: &[entry] };
    let mut out = StackWriter::<4096>::new();
    emit_wgsl(&module, &mut out)?;
    assert!(out.as_str().contains("@binding(1) var<storage, read> _gpu_sizes: array<u32>;"));
    assert!(out.as_str().contains("var<workgroup> tile: array<u32, 32>;"));
    Ok(())
}

#[test]
fn wgsl_rejects_incompatible_declarations_with_the_same_name() {
    use crate::emit::{IrEntry, IrStmt, IrTy, ShaderModule, StackWriter, emit_wgsl_pipeline};

    let first = IrEntry {
        desc: &flat_cs::ENTRY,
        param_types: &[IrTy::Void, IrTy::U32],
        body: &[IrStmt::SharedArray { name: "tile", elem_ty: IrTy::U32, len: 16 }],
    };
    let second = crate::entry::EntryDesc { name: "other", ..flat_cs::ENTRY };
    for other in [
        IrEntry { desc: &second, param_types: &[IrTy::Void, IrTy::F32], body: &[] },
        IrEntry {
            desc: &second,
            param_types: first.param_types,
            body: &[IrStmt::SharedArray { name: "tile", elem_ty: IrTy::U32, len: 32 }],
        },
    ] {
        let module = ShaderModule { structs: &[], helpers: &[], entries: &[first, other] };
        assert!(emit_wgsl_pipeline(&module, &mut StackWriter::<4096>::new()).is_err());
    }
}

#[test]
fn wgsl_cannot_emit_untracked_workgroup_declarations() {
    use crate::emit::{IrEntry, IrStmt, IrTy, ShaderModule, StackWriter, emit_wgsl};
    use core::fmt::Write;

    let names: [_; 65] = core::array::from_fn(|i| {
        let mut name = StackWriter::<8>::new();
        assert_eq!(write!(name, "tile{i}"), Ok(()), "name fits");
        name
    });
    let body: [_; 65] = core::array::from_fn(|i| IrStmt::SharedArray {
        name: names[i].as_str(),
        elem_ty: IrTy::U32,
        len: 1,
    });
    let entry = IrEntry { desc: &flat_cs::ENTRY, param_types: &[IrTy::Void, IrTy::U32], body: &body };
    let module = ShaderModule { structs: &[], helpers: &[], entries: &[entry] };
    let mut out = StackWriter::<8192>::new();
    assert!(emit_wgsl(&module, &mut out).is_err());
    assert_eq!(out.as_str().matches("var<workgroup>").count(), 64);
}

#[crate::helper]
fn compound_signed_splat(seed: u32) -> IVec3 {
    let mut x: u32 = seed;
    x %= 7u32;
    x <<= 2u32;
    x >>= 1u32;
    crate::vec::IVec3::splat(to_i32(x))
}

#[test]
fn compound_operators_and_qualified_signed_splat_reach_both_shaders() -> core::fmt::Result {
    use crate::emit::{ShaderModule, StackWriter, emit_msl, emit_wgsl};

    assert_eq!(compound_signed_splat(12), ivec3(10, 10, 10));
    let module = ShaderModule { structs: &[], helpers: &[compound_signed_splat::IR], entries: &[] };
    let mut msl = StackWriter::<1024>::new();
    let mut wgsl = StackWriter::<1024>::new();
    emit_msl(&module, &mut msl)?;
    emit_wgsl(&module, &mut wgsl)?;
    for src in [msl.as_str(), wgsl.as_str()] {
        assert!(src.contains("x = (x % 7u);"), "{src}");
        assert!(src.contains("x = (x << 2u);"), "{src}");
        assert!(src.contains("x = (x >> 1u);"), "{src}");
    }
    assert!(msl.as_str().contains("return int3(int(x), int(x), int(x));"));
    assert!(wgsl.as_str().contains("return vec3<i32>(i32(x), i32(x), i32(x));"));
    Ok(())
}

#[test]
fn shader_writer_appends_whole_utf8_strings_only() -> core::fmt::Result {
    use core::fmt::Write;
    let mut out = crate::emit::StackWriter::<3>::new();
    out.write_str("é")?;
    assert!(out.write_str("é").is_err());
    assert_eq!(out.as_str(), "é");
    out.clear();
    out.write_str("水")?;
    assert_eq!(out.as_str(), "水");
    Ok(())
}

#[test]
fn unified_root_requires_a_real_record_and_matching_stage_fields() {
    use crate::emit::StackWriter;
    use crate::{RootField, RootFieldTy, UnifiedKernelDesc, UnifiedKernelKind, emit_unified_msl, emit_unified_wgsl};
    let field = RootField { name: "value", ty: RootFieldTy::F32 };
    let root = UnifiedKernelDesc {
        name: "kernel_main",
        kind: UnifiedKernelKind::Compute { workgroup: [1, 1, 1] },
        root_struct_name: "Root",
        root_fields: &[field],
        raster: None,
        body: "",
    };
    for invalid in [
        UnifiedKernelDesc { root_fields: &[], ..root },
        UnifiedKernelDesc { root_fields: &[field, field], ..root },
        UnifiedKernelDesc { root_fields: &[RootField { name: "", ..field }], ..root },
        UnifiedKernelDesc { kind: UnifiedKernelKind::ProgrammableVertex { vertex_ptr_field: "value" }, ..root },
        UnifiedKernelDesc { kind: UnifiedKernelKind::BindlessFragment { tex_base_field: "missing" }, ..root },
    ] {
        let mut out = StackWriter::<2048>::new();
        assert!(emit_unified_msl(&invalid, &mut out).is_err());
        assert!(emit_unified_wgsl(&invalid, &mut out).is_err());
        assert!(out.is_empty());
    }
}

#[test]
fn symbolic_shader_preserves_workgroup_storage_visibility() -> Result<(), crate::DiffError> {
    use crate::emit::{IrExpr, IrFn, IrFnParam, IrStmt, IrTy, StackWriter};
    let f = IrFn {
        name: "identity",
        params: &[IrFnParam { name: "x", ty: IrTy::F32 }],
        ret: IrTy::F32,
        body: &[IrStmt::WorkgroupBarrier, IrStmt::Return(Some(IrExpr::Var("x")))],
    };
    let mut out = StackWriter::<1024>::new();
    crate::emit_msl_symbolic_grad(&f, "x", &mut out)?;
    assert!(out.as_str().contains("threadgroup_barrier(mem_flags::mem_threadgroup | mem_flags::mem_device);"));
    out.clear();
    crate::emit_wgsl_symbolic_grad(&f, "x", &mut out)?;
    assert!(out.as_str().contains("workgroupBarrier();\n    storageBarrier();"));
    Ok(())
}

#[test]
fn symbolic_primals_keep_ieee_operations_and_special_literal_bits() -> Result<(), crate::DiffError> {
    use crate::emit::{IrBinOp, IrExpr, IrTy, StackWriter};
    use crate::{DiffArena, DiffLang};
    use core::fmt::Write;
    let mut arena = DiffArena::new();
    let zero = arena.lit_f32(0.0)?;
    let splat = arena.construct(IrTy::Vec2, &[zero])?;
    assert!(arena.field(splat, "z").is_err());
    let neg = arena.neg(zero)?;
    let pair = arena.construct(IrTy::Vec2, &[zero, neg])?;
    let y = arena.field(pair, "y")?;
    assert_eq!(arena.eval(y, &[])?.as_f32().map(f32::to_bits), Some((-0.0f32).to_bits()));
    let dot = IrExpr::Call("dot", &[
        IrExpr::Construct(IrTy::Vec2, &[IrExpr::LitF32(0.0), IrExpr::LitF32(0.0)]),
        IrExpr::Construct(IrTy::Vec2, &[IrExpr::LitF32(f32::INFINITY), IrExpr::LitF32(1.0)]),
    ]);
    let product = arena.lower_expr(&dot, &crate::diff::TypeEnv::new())?;
    assert!(arena.eval(product, &[])?.as_f32().is_some_and(f32::is_nan));
    let inf = arena.lit_f32(f32::INFINITY)?;
    for (op, a, b) in [(IrBinOp::Mul, zero, inf), (IrBinOp::Sub, inf, inf), (IrBinOp::Div, zero, zero)] {
        let id = arena.binary(op, a, b)?;
        assert!(arena.eval(id, &[])?.as_f32().is_some_and(f32::is_nan));
    }
    let sum = arena.binary(IrBinOp::Add, neg, zero)?;
    assert_eq!(arena.eval(sum, &[])?.as_f32().map(f32::to_bits), Some(0));
    let nan = arena.lit_f32(f32::from_bits(0xffc0_1234))?;
    let min = arena.lit_i32(i32::MIN)?;
    let n = arena.lit_i32(-2)?;
    let neg_n = arena.neg(n)?;
    for (lang, cast, minimum, negated) in [
        (DiffLang::Msl, "as_type<float>", "(-2147483647 - 1)", "(- -2)"),
        (DiffLang::Wgsl, "bitcast<f32>", "(-2147483647i - 1i)", "(- -2i)"),
    ] {
        let mut out = StackWriter::<64>::new();
        for (id, bits) in [(neg, 0x8000_0000u32), (inf, 0x7f80_0000), (nan, 0xffc0_1234)] {
            out.clear();
            arena.emit_expr(lang, id, &mut out)?;
            let mut expected = StackWriter::<64>::new();
            write!(&mut expected, "{cast}({bits}u)")?;
            assert_eq!(out.as_str(), expected.as_str());
        }
        out.clear();
        arena.emit_expr(lang, min, &mut out)?;
        assert_eq!(out.as_str(), minimum);
        out.clear();
        arena.emit_expr(lang, neg_n, &mut out)?;
        assert_eq!(out.as_str(), negated);
    }
    Ok(())
}

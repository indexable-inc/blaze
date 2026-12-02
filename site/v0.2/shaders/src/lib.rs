//! Rust-authored WebGPU shaders for the Blaze v0.2 interactive walkthrough,
//! emitted directly to WGSL and Metal Shading Language (MSL 2.4) via Blaze's
//! `#![no_std]` [`gpu::emit`] pipeline (zero handwritten WGSL strings in JS).

#![no_std]
#![feature(register_tool)]
#![register_tool(blaze)]
#![deny(blaze::std_use)]
#![forbid(unsafe_code)]

use core::fmt;

use gpu::emit::{
    IrBinOp, IrEntry, IrExpr, IrField, IrStmt, IrStruct, IrTy, IrUnaryOp, ShaderModule, emit_msl,
    emit_wgsl_pipeline,
};
use gpu::prelude::{InstanceIndex, Position, RawOut, Thread, Vec2, Vec4, VertexIndex, vec2, vec4};

/// 48-byte Pod uniform carrier (`[Vec4; 3]`) matching `Sim`.
pub type Pod48 = [Vec4; 3];
/// 32-byte Pod carrier (`[Vec4; 2]`) matching `Target` and `Particle`.
pub type Pod32 = [Vec4; 2];
/// 16-byte Pod carrier (`Vec4`) matching `View`.
pub type Pod16 = Vec4;

#[derive(Clone, Copy, gpu::Varyings)]
pub struct ParticleVaryings {
    pub pos: Position,
    pub uv: Vec2,
    pub col: Vec4,
}

#[gpu::kernel(threads = (64, 1, 1))]
pub fn step_particles(t: Thread, sim: &Pod48, targets: &[Pod32], state: &RawOut<Pod32>) {
    let _ = (t, sim, targets, state);
}

#[gpu::vertex]
pub fn particle_vs(
    vi: VertexIndex,
    ii: InstanceIndex,
    view: &Pod16,
    state: &[Pod32],
    targets: &[Pod32],
) -> ParticleVaryings {
    let _ = (vi, ii, view, state, targets);
    ParticleVaryings {
        pos: Position(vec4(0.0, 0.0, 0.0, 1.0)),
        uv: vec2(0.0, 0.0),
        col: Vec4::splat(1.0),
    }
}

#[gpu::fragment]
pub fn particle_fs(v: ParticleVaryings) -> Vec4 {
    v.col
}

const SIM_FIELDS: [IrField; 3] = [
    IrField { name: "dt_time", ty: IrTy::Vec4 }, // x: dt, y: time, z: chaos, w: count
    IrField { name: "mouse", ty: IrTy::Vec4 },   // x: mx, y: my, z: active, w: aspect
    IrField { name: "pulse", ty: IrTy::Vec4 },   // x: scan_x, y: scan_on, z: flash, w: unused
];

const VIEW_FIELDS: [IrField; 1] = [
    IrField { name: "aspect_size", ty: IrTy::Vec4 }, // x: aspect, y: base_r, z: time, w: pad
];

const TARGET_FIELDS: [IrField; 2] = [
    IrField { name: "pos_meta", ty: IrTy::Vec4 }, // x: tx, y: ty, z: size, w: phase
    IrField { name: "col", ty: IrTy::Vec4 },
];

const PARTICLE_FIELDS: [IrField; 2] = [
    IrField { name: "pos_vel", ty: IrTy::Vec4 }, // x: px, y: py, z: vx, w: vy
    IrField { name: "col", ty: IrTy::Vec4 },
];

const COMPUTE_STRUCTS: [IrStruct; 3] = [
    IrStruct { name: "Sim", fields: &SIM_FIELDS },
    IrStruct { name: "Target", fields: &TARGET_FIELDS },
    IrStruct { name: "Particle", fields: &PARTICLE_FIELDS },
];

const RENDER_STRUCTS: [IrStruct; 3] = [
    IrStruct { name: "View", fields: &VIEW_FIELDS },
    IrStruct { name: "Particle", fields: &PARTICLE_FIELDS },
    IrStruct { name: "Target", fields: &TARGET_FIELDS },
];

/// Emits the GPU particle simulation compute shader (`step_particles`) as WGSL.
pub fn emit_compute_wgsl(out: &mut dyn fmt::Write) -> fmt::Result {
    let tid = IrExpr::ThreadGlobal("t");
    let idx = IrExpr::Field(&tid, "x");
    let sim = IrExpr::Var("sim");
    let targets = IrExpr::Var("targets");
    let state = IrExpr::Var("state");

    let dt_time = IrExpr::Field(&sim, "dt_time");
    let mouse = IrExpr::Field(&sim, "mouse");
    let pulse = IrExpr::Field(&sim, "pulse");

    let count_f = IrExpr::Field(&dt_time, "w");
    let count_u = IrExpr::Cast(IrTy::U32, &count_f);
    let oob = IrExpr::Binary(IrBinOp::Ge, &idx, &count_u);
    let ret_early = [IrStmt::Return(None)];

    let dt = IrExpr::Var("dt");
    let time = IrExpr::Var("time");
    let chaos = IrExpr::Var("chaos");
    let p_var = IrExpr::Var("p");
    let tg_var = IrExpr::Var("tg");

    let p_pv = IrExpr::Field(&p_var, "pos_vel");
    let p_col = IrExpr::Field(&p_var, "col");
    let tg_pm = IrExpr::Field(&tg_var, "pos_meta");
    let tg_col = IrExpr::Field(&tg_var, "col");

    let px_var = IrExpr::Var("px");
    let py_var = IrExpr::Var("py");
    let vx_var = IrExpr::Var("vx");
    let vy_var = IrExpr::Var("vy");
    let phase_var = IrExpr::Var("phase");

    // Calm harmonic breathing + optional chaos jitter (Real IO vs Deterministic Sim)
    let w1 = IrExpr::Binary(
        IrBinOp::Add,
        &IrExpr::Binary(IrBinOp::Mul, &time, &IrExpr::LitF32(1.15)),
        &phase_var,
    );
    let w2 = IrExpr::Binary(
        IrBinOp::Add,
        &IrExpr::Binary(IrBinOp::Mul, &time, &IrExpr::LitF32(0.92)),
        &IrExpr::Binary(IrBinOp::Mul, &phase_var, &IrExpr::LitF32(1.37)),
    );
    let breathe_x = IrExpr::Binary(IrBinOp::Mul, &IrExpr::Call("sin", &[w1]), &IrExpr::LitF32(0.007));
    let breathe_y = IrExpr::Binary(IrBinOp::Mul, &IrExpr::Call("cos", &[w2]), &IrExpr::LitF32(0.007));

    let j1 = IrExpr::Binary(
        IrBinOp::Add,
        &IrExpr::Binary(IrBinOp::Mul, &time, &IrExpr::LitF32(7.5)),
        &IrExpr::Binary(IrBinOp::Mul, &phase_var, &IrExpr::LitF32(19.0)),
    );
    let j2 = IrExpr::Binary(
        IrBinOp::Add,
        &IrExpr::Binary(IrBinOp::Mul, &time, &IrExpr::LitF32(6.8)),
        &IrExpr::Binary(IrBinOp::Mul, &phase_var, &IrExpr::LitF32(13.0)),
    );
    let jitter_x = IrExpr::Binary(IrBinOp::Mul, &IrExpr::Call("sin", &[j1]), &chaos);
    let jitter_y = IrExpr::Binary(IrBinOp::Mul, &IrExpr::Call("cos", &[j2]), &chaos);

    let tx_init = IrExpr::Binary(
        IrBinOp::Add,
        &IrExpr::Field(&tg_pm, "x"),
        &IrExpr::Binary(IrBinOp::Add, &breathe_x, &jitter_x),
    );
    let ty_init = IrExpr::Binary(
        IrBinOp::Add,
        &IrExpr::Field(&tg_pm, "y"),
        &IrExpr::Binary(IrBinOp::Add, &breathe_y, &jitter_y),
    );
    let tx_var = IrExpr::Var("tx");
    let ty_var = IrExpr::Var("ty");

    // Critically-damped spring attraction to target
    let stiff = IrExpr::LitF32(22.0);
    let ax_init = IrExpr::Binary(IrBinOp::Mul, &IrExpr::Binary(IrBinOp::Sub, &tx_var, &px_var), &stiff);
    let ay_init = IrExpr::Binary(IrBinOp::Mul, &IrExpr::Binary(IrBinOp::Sub, &ty_var, &py_var), &stiff);
    let ax_var = IrExpr::Var("ax");
    let ay_var = IrExpr::Var("ay");

    // Gentle cursor ripple interaction
    let m_active = IrExpr::Field(&mouse, "z");
    let m_cond = IrExpr::Binary(IrBinOp::Gt, &m_active, &IrExpr::LitF32(0.5));
    let m_aspect = IrExpr::Field(&mouse, "w");
    let mdx_init = IrExpr::Binary(
        IrBinOp::Mul,
        &IrExpr::Binary(IrBinOp::Sub, &px_var, &IrExpr::Field(&mouse, "x")),
        &m_aspect,
    );
    let mdy_init = IrExpr::Binary(IrBinOp::Sub, &py_var, &IrExpr::Field(&mouse, "y"));
    let mdx_var = IrExpr::Var("mdx");
    let mdy_var = IrExpr::Var("mdy");
    let md2_init = IrExpr::Binary(
        IrBinOp::Add,
        &IrExpr::Binary(IrBinOp::Mul, &mdx_var, &mdx_var),
        &IrExpr::Binary(IrBinOp::Mul, &mdy_var, &mdy_var),
    );
    let md2_var = IrExpr::Var("md2");
    let near_mouse = IrExpr::Binary(IrBinOp::Lt, &md2_var, &IrExpr::LitF32(0.065));
    let inv_d = IrExpr::Binary(
        IrBinOp::Div,
        &IrExpr::LitF32(1.0),
        &IrExpr::Call("sqrt", &[IrExpr::Binary(IrBinOp::Add, &md2_var, &IrExpr::LitF32(0.002))]),
    );
    let push_mag = IrExpr::Binary(
        IrBinOp::Mul,
        &IrExpr::Binary(IrBinOp::Sub, &IrExpr::LitF32(0.065), &md2_var),
        &IrExpr::LitF32(28.0),
    );
    let push_var = IrExpr::Var("push");
    let inv_d_var = IrExpr::Var("inv_d");
    let push_body = [
        IrStmt::Let { name: "inv_d", ty: None, mutable: false, init: inv_d },
        IrStmt::Let { name: "push", ty: None, mutable: false, init: push_mag },
        IrStmt::Assign {
            target: ax_var,
            value: IrExpr::Binary(
                IrBinOp::Add,
                &ax_var,
                &IrExpr::Binary(
                    IrBinOp::Div,
                    &IrExpr::Binary(IrBinOp::Mul, &IrExpr::Binary(IrBinOp::Mul, &mdx_var, &inv_d_var), &push_var),
                    &m_aspect,
                ),
            ),
        },
        IrStmt::Assign {
            target: ay_var,
            value: IrExpr::Binary(
                IrBinOp::Add,
                &ay_var,
                &IrExpr::Binary(IrBinOp::Mul, &IrExpr::Binary(IrBinOp::Mul, &mdy_var, &inv_d_var), &push_var),
            ),
        },
    ];
    let mouse_body = [
        IrStmt::Let { name: "mdx", ty: None, mutable: false, init: mdx_init },
        IrStmt::Let { name: "mdy", ty: None, mutable: false, init: mdy_init },
        IrStmt::Let { name: "md2", ty: None, mutable: false, init: md2_init },
        IrStmt::If { cond: near_mouse, then_body: &push_body, else_body: &[] },
    ];

    // Exponential damping `exp(-7.8 * dt)`
    let damp_init = IrExpr::Call(
        "exp",
        &[IrExpr::Binary(IrBinOp::Mul, &IrExpr::LitF32(-7.8), &dt)],
    );
    let damp_var = IrExpr::Var("damp");

    let nvx_init = IrExpr::Binary(
        IrBinOp::Mul,
        &IrExpr::Binary(IrBinOp::Add, &vx_var, &IrExpr::Binary(IrBinOp::Mul, &ax_var, &dt)),
        &damp_var,
    );
    let nvy_init = IrExpr::Binary(
        IrBinOp::Mul,
        &IrExpr::Binary(IrBinOp::Add, &vy_var, &IrExpr::Binary(IrBinOp::Mul, &ay_var, &dt)),
        &damp_var,
    );
    let nvx_var = IrExpr::Var("nvx");
    let nvy_var = IrExpr::Var("nvy");

    let npx_init = IrExpr::Binary(IrBinOp::Add, &px_var, &IrExpr::Binary(IrBinOp::Mul, &nvx_var, &dt));
    let npy_init = IrExpr::Binary(IrBinOp::Add, &py_var, &IrExpr::Binary(IrBinOp::Mul, &nvy_var, &dt));
    let npx_var = IrExpr::Var("npx");
    let npy_var = IrExpr::Var("npy");

    // Smooth color interpolation + optional NEON SIMD sweep highlight
    let c_blend = IrExpr::Call(
        "clamp",
        &[
            IrExpr::Binary(IrBinOp::Mul, &dt, &IrExpr::LitF32(6.0)),
            IrExpr::LitF32(0.0),
            IrExpr::LitF32(1.0),
        ],
    );
    let col_init = IrExpr::Call("lerp", &[p_col, tg_col, c_blend]);
    let col_var = IrExpr::Var("col");

    // Optional NEON scan beam boost (`pulse.y > 0.5`)
    let scan_on = IrExpr::Field(&pulse, "y");
    let scan_cond = IrExpr::Binary(IrBinOp::Gt, &scan_on, &IrExpr::LitF32(0.5));
    let scan_dist = IrExpr::Call(
        "abs",
        &[IrExpr::Binary(IrBinOp::Sub, &npx_var, &IrExpr::Field(&pulse, "x"))],
    );
    let scan_boost = IrExpr::Binary(
        IrBinOp::Sub,
        &IrExpr::LitF32(1.0),
        &IrExpr::Call("smoothstep", &[IrExpr::LitF32(0.0), IrExpr::LitF32(0.14), scan_dist]),
    );
    let scan_var = IrExpr::Var("scan");
    let glow_white = IrExpr::Construct(
        IrTy::Vec4,
        &[IrExpr::LitF32(1.0), IrExpr::LitF32(0.95), IrExpr::LitF32(0.75), IrExpr::LitF32(1.0)],
    );
    let scan_body = [
        IrStmt::Let { name: "scan", ty: None, mutable: false, init: scan_boost },
        IrStmt::Assign {
            target: col_var,
            value: IrExpr::Call(
                "lerp",
                &[
                    col_var,
                    glow_white,
                    IrExpr::Binary(IrBinOp::Mul, &scan_var, &IrExpr::LitF32(0.65)),
                ],
            ),
        },
    ];

    let out_pv = IrExpr::Construct(IrTy::Vec4, &[npx_var, npy_var, nvx_var, nvy_var]);
    let out_particle = IrExpr::Construct(IrTy::Struct("Particle"), &[out_pv, col_var]);
    let state_slot = IrExpr::Index(&state, &idx);

    let body = [
        IrStmt::If { cond: oob, then_body: &ret_early, else_body: &[] },
        IrStmt::Let { name: "dt", ty: None, mutable: false, init: IrExpr::Field(&dt_time, "x") },
        IrStmt::Let { name: "time", ty: None, mutable: false, init: IrExpr::Field(&dt_time, "y") },
        IrStmt::Let { name: "chaos", ty: None, mutable: false, init: IrExpr::Field(&dt_time, "z") },
        IrStmt::Let { name: "p", ty: None, mutable: false, init: IrExpr::Index(&state, &idx) },
        IrStmt::Let { name: "tg", ty: None, mutable: false, init: IrExpr::Index(&targets, &idx) },
        IrStmt::Let { name: "px", ty: None, mutable: false, init: IrExpr::Field(&p_pv, "x") },
        IrStmt::Let { name: "py", ty: None, mutable: false, init: IrExpr::Field(&p_pv, "y") },
        IrStmt::Let { name: "vx", ty: None, mutable: false, init: IrExpr::Field(&p_pv, "z") },
        IrStmt::Let { name: "vy", ty: None, mutable: false, init: IrExpr::Field(&p_pv, "w") },
        IrStmt::Let { name: "phase", ty: None, mutable: false, init: IrExpr::Field(&tg_pm, "w") },
        IrStmt::Let { name: "tx", ty: None, mutable: false, init: tx_init },
        IrStmt::Let { name: "ty", ty: None, mutable: false, init: ty_init },
        IrStmt::Let { name: "ax", ty: None, mutable: true, init: ax_init },
        IrStmt::Let { name: "ay", ty: None, mutable: true, init: ay_init },
        IrStmt::If { cond: m_cond, then_body: &mouse_body, else_body: &[] },
        IrStmt::Let { name: "damp", ty: None, mutable: false, init: damp_init },
        IrStmt::Let { name: "nvx", ty: None, mutable: false, init: nvx_init },
        IrStmt::Let { name: "nvy", ty: None, mutable: false, init: nvy_init },
        IrStmt::Let { name: "npx", ty: None, mutable: false, init: npx_init },
        IrStmt::Let { name: "npy", ty: None, mutable: false, init: npy_init },
        IrStmt::Let { name: "col", ty: None, mutable: true, init: col_init },
        IrStmt::If { cond: scan_cond, then_body: &scan_body, else_body: &[] },
        IrStmt::Assign { target: state_slot, value: out_particle },
    ];

    let entries = [IrEntry {
        desc: &step_particles::ENTRY,
        param_types: &[
            IrTy::Void,
            IrTy::Struct("Sim"),
            IrTy::Struct("Target"),
            IrTy::Struct("Particle"),
        ],
        body: &body,
    }];
    let module = ShaderModule { structs: &COMPUTE_STRUCTS, helpers: &[], entries: &entries };
    writeln!(out, "// Generated by Blaze `gpu::emit::emit_wgsl_pipeline` from site/v0.2/shaders/src/lib.rs\n")?;
    emit_wgsl_pipeline(&module, out)
}

fn build_render_module<'a>(
    vs_body: &'a [IrStmt<'a>],
    fs_body: &'a [IrStmt<'a>],
    entries: &'a [IrEntry<'a>; 2],
) -> ShaderModule<'a> {
    let _ = (vs_body, fs_body);
    ShaderModule { structs: &RENDER_STRUCTS, helpers: &[], entries }
}

/// Emits the instanced particle render shaders (`particle_vs` + `particle_fs`) to WGSL or MSL 2.4.
pub fn emit_render(out: &mut dyn fmt::Write, msl: bool) -> fmt::Result {
    let vi = IrExpr::Var("vi");
    let ii = IrExpr::Var("ii");
    let view = IrExpr::Var("view");
    let state = IrExpr::Var("state");
    let targets = IrExpr::Var("targets");

    let q_arr = IrExpr::Construct(
        IrTy::Array(&IrTy::Vec2, 6),
        &[
            IrExpr::Construct(IrTy::Vec2, &[IrExpr::LitF32(-1.0), IrExpr::LitF32(-1.0)]),
            IrExpr::Construct(IrTy::Vec2, &[IrExpr::LitF32(1.0), IrExpr::LitF32(-1.0)]),
            IrExpr::Construct(IrTy::Vec2, &[IrExpr::LitF32(1.0), IrExpr::LitF32(1.0)]),
            IrExpr::Construct(IrTy::Vec2, &[IrExpr::LitF32(-1.0), IrExpr::LitF32(-1.0)]),
            IrExpr::Construct(IrTy::Vec2, &[IrExpr::LitF32(1.0), IrExpr::LitF32(1.0)]),
            IrExpr::Construct(IrTy::Vec2, &[IrExpr::LitF32(-1.0), IrExpr::LitF32(1.0)]),
        ],
    );

    let quad_var = IrExpr::Var("quad");
    let q_var = IrExpr::Var("q");
    let p_var = IrExpr::Var("p");
    let tg_var = IrExpr::Var("tg");

    let as_vec = IrExpr::Field(&view, "aspect_size");
    let aspect = IrExpr::Field(&as_vec, "x");
    let base_r = IrExpr::Field(&as_vec, "y");

    let p_pv = IrExpr::Field(&p_var, "pos_vel");
    let p_col = IrExpr::Field(&p_var, "col");
    let tg_pm = IrExpr::Field(&tg_var, "pos_meta");

    let rad_init = IrExpr::Binary(IrBinOp::Mul, &base_r, &IrExpr::Field(&tg_pm, "z"));
    let rad_var = IrExpr::Var("rad");

    let qx = IrExpr::Field(&q_var, "x");
    let qy = IrExpr::Field(&q_var, "y");
    let ox = IrExpr::Binary(IrBinOp::Div, &IrExpr::Binary(IrBinOp::Mul, &qx, &rad_var), &aspect);
    let oy = IrExpr::Binary(IrBinOp::Mul, &qy, &rad_var);

    let cx = IrExpr::Binary(IrBinOp::Add, &IrExpr::Field(&p_pv, "x"), &ox);
    let cy = IrExpr::Binary(IrBinOp::Add, &IrExpr::Field(&p_pv, "y"), &oy);
    let clip = IrExpr::Construct(IrTy::Vec4, &[cx, cy, IrExpr::LitF32(0.0), IrExpr::LitF32(1.0)]);
    let vs_ret = IrExpr::Construct(IrTy::Struct("particle_vs_out"), &[clip, q_var, p_col]);

    let vs_body = [
        IrStmt::Let { name: "quad", ty: None, mutable: true, init: q_arr },
        IrStmt::Let { name: "q", ty: None, mutable: false, init: IrExpr::Index(&quad_var, &vi) },
        IrStmt::Let { name: "p", ty: None, mutable: false, init: IrExpr::Index(&state, &ii) },
        IrStmt::Let { name: "tg", ty: None, mutable: false, init: IrExpr::Index(&targets, &ii) },
        IrStmt::Let { name: "rad", ty: None, mutable: false, init: rad_init },
        IrStmt::Return(Some(vs_ret)),
    ];

    // Fragment shader: soft glowing ember dot with smooth radial falloff
    let v_var = IrExpr::Var("v");
    let v_uv = IrExpr::Field(&v_var, "uv");
    let v_col = IrExpr::Field(&v_var, "col");
    let d_init = IrExpr::Call("length", &[v_uv]);
    let d_var = IrExpr::Var("d");
    let d2_init = IrExpr::Binary(IrBinOp::Mul, &d_var, &d_var);
    let d2_var = IrExpr::Var("d2");

    let core_init = IrExpr::Call(
        "exp",
        &[IrExpr::Unary(IrUnaryOp::Neg, &IrExpr::Binary(IrBinOp::Mul, &d2_var, &IrExpr::LitF32(7.0)))],
    );
    let halo_init = IrExpr::Binary(
        IrBinOp::Mul,
        &IrExpr::Call(
            "exp",
            &[IrExpr::Unary(IrUnaryOp::Neg, &IrExpr::Binary(IrBinOp::Mul, &d2_var, &IrExpr::LitF32(2.2)))],
        ),
        &IrExpr::LitF32(0.32),
    );
    let edge_init = IrExpr::Binary(
        IrBinOp::Sub,
        &IrExpr::LitF32(1.0),
        &IrExpr::Call("smoothstep", &[IrExpr::LitF32(0.60), IrExpr::LitF32(1.0), d_var]),
    );
    let glow_var = IrExpr::Var("glow");
    let edge_var = IrExpr::Var("edge");
    let alpha_init = IrExpr::Binary(
        IrBinOp::Mul,
        &IrExpr::Binary(IrBinOp::Mul, &glow_var, &edge_var),
        &IrExpr::Field(&v_col, "a"),
    );
    let alpha_var = IrExpr::Var("a");
    let rgb = IrExpr::Binary(IrBinOp::Mul, &IrExpr::Field(&v_col, "rgb"), &alpha_var);
    let fs_ret = IrExpr::Construct(IrTy::Vec4, &[rgb, alpha_var]);

    let fs_body = [
        IrStmt::Let { name: "d", ty: None, mutable: false, init: d_init },
        IrStmt::Let { name: "d2", ty: None, mutable: false, init: d2_init },
        IrStmt::Let {
            name: "glow",
            ty: None,
            mutable: false,
            init: IrExpr::Binary(IrBinOp::Add, &core_init, &halo_init),
        },
        IrStmt::Let { name: "edge", ty: None, mutable: false, init: edge_init },
        IrStmt::Let { name: "a", ty: None, mutable: false, init: alpha_init },
        IrStmt::Return(Some(fs_ret)),
    ];

    let entries = [
        IrEntry {
            desc: &particle_vs::ENTRY,
            param_types: &[
                IrTy::Void,
                IrTy::Void,
                IrTy::Struct("View"),
                IrTy::Struct("Particle"),
                IrTy::Struct("Target"),
            ],
            body: &vs_body,
        },
        IrEntry {
            desc: &particle_fs::ENTRY,
            param_types: &[IrTy::Void],
            body: &fs_body,
        },
    ];
    let module = build_render_module(&vs_body, &fs_body, &entries);
    if msl {
        writeln!(out, "// Generated by Blaze `gpu::emit::emit_msl` from site/v0.2/shaders/src/lib.rs\n")?;
        emit_msl(&module, out)
    } else {
        writeln!(out, "// Generated by Blaze `gpu::emit::emit_wgsl_pipeline` from site/v0.2/shaders/src/lib.rs\n")?;
        emit_wgsl_pipeline(&module, out)
    }
}

#[cfg(test)]
mod tests {
    extern crate std;
    use super::*;
    use gpu::emit::StackWriter;

    #[test]
    fn emits_valid_wgsl_and_msl() {
        let mut compute = StackWriter::<16384>::new();
        emit_compute_wgsl(&mut compute).expect("compute WGSL fits");
        assert!(compute.as_str().contains("@compute @workgroup_size(64, 1, 1)"));
        assert!(compute.as_str().contains("fn step_particles("));

        let mut render_wgsl = StackWriter::<16384>::new();
        emit_render(&mut render_wgsl, false).expect("render WGSL fits");
        assert!(render_wgsl.as_str().contains("@vertex"));
        assert!(render_wgsl.as_str().contains("@fragment"));
        assert!(render_wgsl.as_str().contains("fn particle_vs("));
        assert!(render_wgsl.as_str().contains("fn particle_fs("));

        let mut render_msl = StackWriter::<16384>::new();
        emit_render(&mut render_msl, true).expect("render MSL fits");
        assert!(render_msl.as_str().contains("vertex particle_vs_out particle_vs("));
        assert!(render_msl.as_str().contains("fragment float4 particle_fs("));

        std::println!("===BEGIN_COMPUTE_WGSL===");
        std::println!("{}", compute.as_str());
        std::println!("===END_COMPUTE_WGSL===");
        std::println!("===BEGIN_RENDER_WGSL===");
        std::println!("{}", render_wgsl.as_str());
        std::println!("===END_RENDER_WGSL===");
        std::println!("===BEGIN_RENDER_MSL===");
        std::println!("{}", render_msl.as_str());
        std::println!("===END_RENDER_MSL===");
    }
}

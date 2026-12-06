//! Direct structured GPU lowering from verified RVSDG [`HlirModule`] to **MSL** and **WGSL**.
//!
//! Because `blaze-hlir` preserves nested RVSDG [`NodeKind::If`], [`NodeKind::For`],
//! [`NodeKind::While`], [`NodeKind::Switch`], and [`NodeKind::FusedPipeline`] regions natively,
//! both emitters produce clean structured shaders directly with **ZERO Relooper** and **ZERO
//! `goto`/state-machine loops**.
//!
//! Strictly `#![no_std]`, zero stored allocators, zero recursion (`UnmanagedString<'id>` output).

use core::alloc::Allocator;

use blaze_own::{BrandedAlloc, LinearGuard, UnmanagedString, UnmanagedVec};

use crate::ir::{
    AddrSpace, BinaryOp, FusedSink, FusedStage, GpuBuiltinKind, HlirModule, HlirTy, MonoidOp,
    NodeId, NodeKind, RangeU32, RegionId, ScalarTy, UnaryOp, ValId, u32_to_usize, u64_low_u8,
};
use crate::verify::{MAX_REGION_DEPTH, VerifiedHlir};

/// Target GPU shading language.
#[derive(Clone, Copy, PartialEq, Eq)]
enum GpuLang {
    Msl,
    Wgsl,
}

/// GPU kernel buffer/argument ABI convention.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Default)]
pub enum GpuAbiMode {
    /// Individual buffer / uniform bind slots (`[[buffer(0..N)]]` in MSL, `@binding(0..N)` in WGSL).
    #[default]
    BindSlots,
    /// Aaltonen single-root-pointer ABI (`constant Root& root [[buffer(0)]]` with typed `device T*`
    /// pointers in MSL, and root uniform struct in WGSL).
    RootPointer,
}

/// Options controlling direct structured MSL/WGSL/SPIR-V emission.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct GpuEmitOpts<'a> {
    /// Entry-point function name override (if `None`, uses the HLIR function's own name).
    pub entry_name: Option<&'a str>,
    /// Workgroup dimensions `[x, y, z]` for WGSL `@workgroup_size(...)` and SPIR-V `LocalSize`.
    pub workgroup_size: [u32; 3],
    /// Buffer argument ABI mode (`BindSlots` default, or `RootPointer`).
    pub abi_mode: GpuAbiMode,
    /// Optional per-thread GPU loop fuel budget (`Some(65_536)` emits `_bz_gpu_fuel` guards in loops).
    pub loop_fuel: Option<u32>,
}

impl<'a> GpuEmitOpts<'a> {
    pub const fn new() -> Self {
        Self {
            entry_name: None,
            workgroup_size: [64, 1, 1],
            abi_mode: GpuAbiMode::BindSlots,
            loop_fuel: None,
        }
    }

    pub const fn with_entry_name(mut self, name: &'a str) -> Self {
        self.entry_name = Some(name);
        self
    }

    pub const fn with_workgroup_size(mut self, x: u32, y: u32, z: u32) -> Self {
        self.workgroup_size = [x, y, z];
        self
    }

    pub const fn with_abi_mode(mut self, abi_mode: GpuAbiMode) -> Self {
        self.abi_mode = abi_mode;
        self
    }

    pub const fn with_loop_fuel(mut self, loop_fuel: Option<u32>) -> Self {
        self.loop_fuel = loop_fuel;
        self
    }
}

impl Default for GpuEmitOpts<'_> {
    fn default() -> Self {
        Self::new()
    }
}

/// Typed error returned by [`emit_msl`] and [`emit_wgsl`].
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum LowerGpuError {
    /// Function index is out of bounds.
    InvalidFuncIndex { index: usize, count: usize },
    /// An unfused stream node reached GPU emission (run [`crate::fuse::fuse_module`] first).
    UnfusedStreamNode { node: NodeId },
    /// Nesting depth exceeded [`MAX_REGION_DEPTH`].
    NestingTooDeep { limit: usize },
    /// Scalar type has no representation in the chosen shading language (e.g. `f64` in WGSL).
    UnsupportedType { ty: ScalarTy, target: &'static str },
}

impl LowerGpuError {
    /// Static human-readable description without `core::fmt`.
    #[inline]
    pub const fn describe(&self) -> &'static str {
        match *self {
            Self::InvalidFuncIndex { .. } => "HLIR->GPU: invalid function index",
            Self::UnfusedStreamNode { .. } => {
                "HLIR->GPU: unfused stream node must be fused before GPU emission"
            }
            Self::NestingTooDeep { .. } => "HLIR->GPU: region nesting exceeded limit",
            Self::UnsupportedType { .. } => "HLIR->GPU: scalar type is unsupported on target",
        }
    }
}

/// Emits clean structured Metal Shading Language (**MSL**) directly from verified RVSDG `module`.
pub fn emit_msl<'id, A: Allocator>(
    module: &HlirModule<'id>,
    verified: &VerifiedHlir,
    func_idx: usize,
    opts: GpuEmitOpts<'_>,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<UnmanagedString<'id>, LowerGpuError> {
    emit_gpu(module, verified, func_idx, opts, GpuLang::Msl, alloc)
}

/// Emits clean structured WebGPU Shading Language (**WGSL**) directly from verified RVSDG `module`.
pub fn emit_wgsl<'id, A: Allocator>(
    module: &HlirModule<'id>,
    verified: &VerifiedHlir,
    func_idx: usize,
    opts: GpuEmitOpts<'_>,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<UnmanagedString<'id>, LowerGpuError> {
    emit_gpu(module, verified, func_idx, opts, GpuLang::Wgsl, alloc)
}

/// Action executed when a region finishes emitting its statements.
#[derive(Clone, Copy)]
enum EmitFinish {
    FuncRoot,
    IfThen {
        else_region: RegionId,
        inputs: RangeU32,
        node_outputs: RangeU32,
    },
    IfElse {
        node_outputs: RangeU32,
    },
    SwitchArm {
        arms: RangeU32,
        next_arm: usize,
        default_region: RegionId,
        inputs: RangeU32,
        node_outputs: RangeU32,
    },
    SwitchDefault {
        node_outputs: RangeU32,
    },
    ForBody {
        node_outputs: RangeU32,
    },
    WhileCond {
        body_region: RegionId,
        node_outputs: RangeU32,
    },
    WhileBody {
        node_outputs: RangeU32,
    },
    TileBody,
}

#[derive(Clone, Copy)]
struct EmitFrame {
    region: RegionId,
    next_node: usize,
    indent: u32,
    finish: EmitFinish,
}

fn emit_gpu<'id, A: Allocator>(
    module: &HlirModule<'id>,
    _verified: &VerifiedHlir,
    func_idx: usize,
    opts: GpuEmitOpts<'_>,
    lang: GpuLang,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<UnmanagedString<'id>, LowerGpuError> {
    let Some(&func) = module.funcs.as_slice().get(func_idx) else {
        return Err(LowerGpuError::InvalidFuncIndex {
            index: func_idx,
            count: module.func_count(),
        });
    };

    let entry_name = opts.entry_name.unwrap_or_else(|| {
        let n = module.func_name(&func);
        if n.is_empty() { "hlir_kernel" } else { n }
    });
    let root = func.root_region;
    let root_params = module.region_params(root);
    let used_builtins = scan_used_gpu_builtins(module, root, alloc)?;

    let mut out = LinearGuard::new(UnmanagedString::new(), |s: UnmanagedString<'id>| s.free(alloc));

    // Emit module header & entry signature.
    match lang {
        GpuLang::Msl => {
            out.push_str(alloc, "// Generated directly by blaze-hlir (RVSDG -> MSL, zero Relooper)\n");
            out.push_str(alloc, "#include <metal_stdlib>\nusing namespace metal;\n\n");
            if opts.abi_mode == GpuAbiMode::RootPointer {
                out.push_str(alloc, "struct Root {\n");
                for &p in root_params {
                    match module.val_ty(p) {
                        Some(HlirTy::Ptr { elem, space }) => {
                            let ty_s = msl_scalar(elem)?;
                            let sp_s = match space {
                                AddrSpace::Workgroup => "threadgroup",
                                AddrSpace::Uniform => "constant",
                                AddrSpace::Generic | AddrSpace::Device => "device",
                            };
                            out.push_str(alloc, "    ");
                            out.push_str(alloc, sp_s);
                            out.push_str(alloc, " ");
                            out.push_str(alloc, ty_s);
                            out.push_str(alloc, "* v");
                            push_u32(&mut out, alloc, p.0);
                            out.push_str(alloc, ";\n");
                        }
                        Some(HlirTy::Scalar(s)) => {
                            let ty_s = msl_scalar(s)?;
                            out.push_str(alloc, "    ");
                            out.push_str(alloc, ty_s);
                            out.push_str(alloc, " v");
                            push_u32(&mut out, alloc, p.0);
                            out.push_str(alloc, ";\n");
                        }
                        _ => {}
                    }
                }
                out.push_str(alloc, "};\n\n");
            }
            out.push_str(alloc, "kernel void ");
            out.push_str(alloc, entry_name);
            out.push_str(alloc, "(\n");
            match opts.abi_mode {
                GpuAbiMode::BindSlots => {
                    let mut buf_slot = 0u32;
                    for &p in root_params {
                        match module.val_ty(p) {
                            Some(HlirTy::Ptr { elem, space }) => {
                                let ty_s = msl_scalar(elem)?;
                                let sp_s = match space {
                                    AddrSpace::Workgroup => "threadgroup",
                                    AddrSpace::Uniform => "constant",
                                    AddrSpace::Generic | AddrSpace::Device => "device",
                                };
                                out.push_str(alloc, "    ");
                                out.push_str(alloc, sp_s);
                                out.push_str(alloc, " ");
                                out.push_str(alloc, ty_s);
                                out.push_str(alloc, "* v");
                                push_u32(&mut out, alloc, p.0);
                                out.push_str(alloc, " [[buffer(");
                                push_u32(&mut out, alloc, buf_slot);
                                out.push_str(alloc, ")]],\n");
                                buf_slot += 1;
                            }
                            Some(HlirTy::Scalar(s)) => {
                                let ty_s = msl_scalar(s)?;
                                out.push_str(alloc, "    constant ");
                                out.push_str(alloc, ty_s);
                                out.push_str(alloc, "& v");
                                push_u32(&mut out, alloc, p.0);
                                out.push_str(alloc, " [[buffer(");
                                push_u32(&mut out, alloc, buf_slot);
                                out.push_str(alloc, ")]],\n");
                                buf_slot += 1;
                            }
                            _ => {}
                        }
                    }
                }
                GpuAbiMode::RootPointer => {
                    out.push_str(alloc, "    constant Root& root [[buffer(0)]],\n");
                }
            }
            if used_builtins.local_id {
                out.push_str(alloc, "    uint3 lid [[thread_position_in_threadgroup]],\n");
            }
            if used_builtins.workgroup_id {
                out.push_str(alloc, "    uint3 wgid [[threadgroup_position_in_grid]],\n");
            }
            if used_builtins.num_workgroups {
                out.push_str(alloc, "    uint3 nwg [[threadgroups_per_grid]],\n");
            }
            out.push_str(alloc, "    uint3 gid [[thread_position_in_grid]])\n{\n");
            if opts.abi_mode == GpuAbiMode::RootPointer {
                for &p in root_params {
                    match module.val_ty(p) {
                        Some(HlirTy::Ptr { elem, space }) => {
                            let ty_s = msl_scalar(elem)?;
                            let sp_s = match space {
                                AddrSpace::Workgroup => "threadgroup",
                                AddrSpace::Uniform => "constant",
                                AddrSpace::Generic | AddrSpace::Device => "device",
                            };
                            out.push_str(alloc, "    ");
                            out.push_str(alloc, sp_s);
                            out.push_str(alloc, " ");
                            out.push_str(alloc, ty_s);
                            out.push_str(alloc, "* v");
                            push_u32(&mut out, alloc, p.0);
                            out.push_str(alloc, " = root.v");
                            push_u32(&mut out, alloc, p.0);
                            out.push_str(alloc, ";\n");
                        }
                        Some(HlirTy::Scalar(s)) => {
                            let ty_s = msl_scalar(s)?;
                            out.push_str(alloc, "    const ");
                            out.push_str(alloc, ty_s);
                            out.push_str(alloc, " v");
                            push_u32(&mut out, alloc, p.0);
                            out.push_str(alloc, " = root.v");
                            push_u32(&mut out, alloc, p.0);
                            out.push_str(alloc, ";\n");
                        }
                        _ => {}
                    }
                }
            }
            if let Some(fuel) = opts.loop_fuel {
                out.push_str(alloc, "    uint _bz_gpu_fuel = ");
                push_u32(&mut out, alloc, fuel);
                out.push_str(alloc, "u;\n");
            }
        }
        GpuLang::Wgsl => {
            out.push_str(alloc, "// Generated directly by blaze-hlir (RVSDG -> WGSL, zero Relooper)\n");
            let mut binding = 0u32;
            let has_root_scalars = opts.abi_mode == GpuAbiMode::RootPointer
                && root_params.iter().any(|&p| matches!(module.val_ty(p), Some(HlirTy::Scalar(_))));
            if has_root_scalars {
                out.push_str(alloc, "struct Root {\n");
                for &p in root_params {
                    if let Some(HlirTy::Scalar(s)) = module.val_ty(p) {
                        let ty_s = wgsl_scalar(s)?;
                        out.push_str(alloc, "    v");
                        push_u32(&mut out, alloc, p.0);
                        out.push_str(alloc, ": ");
                        out.push_str(alloc, ty_s);
                        out.push_str(alloc, ",\n");
                    }
                }
                out.push_str(alloc, "};\n@group(0) @binding(0) var<uniform> root: Root;\n");
                binding = 1;
            }
            for &p in root_params {
                match module.val_ty(p) {
                    Some(HlirTy::Ptr { elem, .. }) => {
                        let ty_s = wgsl_scalar(elem)?;
                        out.push_str(alloc, "@group(0) @binding(");
                        push_u32(&mut out, alloc, binding);
                        out.push_str(alloc, ") var<storage, read_write> v");
                        push_u32(&mut out, alloc, p.0);
                        out.push_str(alloc, ": array<");
                        out.push_str(alloc, ty_s);
                        out.push_str(alloc, ">;\n");
                        binding += 1;
                    }
                    Some(HlirTy::Scalar(s)) if !has_root_scalars => {
                        let ty_s = wgsl_scalar(s)?;
                        out.push_str(alloc, "@group(0) @binding(");
                        push_u32(&mut out, alloc, binding);
                        out.push_str(alloc, ") var<uniform> v");
                        push_u32(&mut out, alloc, p.0);
                        out.push_str(alloc, ": ");
                        out.push_str(alloc, ty_s);
                        out.push_str(alloc, ";\n");
                        binding += 1;
                    }
                    _ => {}
                }
            }
            let wg = if func.is_gpu_kernel { func.workgroup_size } else { opts.workgroup_size };
            out.push_str(alloc, "\n@compute @workgroup_size(");
            push_u32(&mut out, alloc, wg[0].max(1));
            out.push_str(alloc, ", ");
            push_u32(&mut out, alloc, wg[1].max(1));
            out.push_str(alloc, ", ");
            push_u32(&mut out, alloc, wg[2].max(1));
            out.push_str(alloc, ")\nfn ");
            out.push_str(alloc, entry_name);
            out.push_str(alloc, "(@builtin(global_invocation_id) gid: vec3<u32>");
            if used_builtins.local_id {
                out.push_str(alloc, ", @builtin(local_invocation_id) lid: vec3<u32>");
            }
            if used_builtins.workgroup_id {
                out.push_str(alloc, ", @builtin(workgroup_id) wgid: vec3<u32>");
            }
            if used_builtins.num_workgroups {
                out.push_str(alloc, ", @builtin(num_workgroups) nwg: vec3<u32>");
            }
            out.push_str(alloc, ") {\n");
            if has_root_scalars {
                for &p in root_params {
                    if let Some(HlirTy::Scalar(s)) = module.val_ty(p) {
                        let ty_s = wgsl_scalar(s)?;
                        out.push_str(alloc, "    let v");
                        push_u32(&mut out, alloc, p.0);
                        out.push_str(alloc, ": ");
                        out.push_str(alloc, ty_s);
                        out.push_str(alloc, " = root.v");
                        push_u32(&mut out, alloc, p.0);
                        out.push_str(alloc, ";\n");
                    }
                }
            }
            if let Some(fuel) = opts.loop_fuel {
                out.push_str(alloc, "    var _bz_gpu_fuel: u32 = ");
                push_u32(&mut out, alloc, fuel);
                out.push_str(alloc, "u;\n");
            }
        }
    }

    let mut stack = LinearGuard::new(UnmanagedVec::new(), |v: UnmanagedVec<'id, EmitFrame>| v.free(alloc));
    stack.push(
        alloc,
        EmitFrame { region: root, next_node: 0, indent: 1, finish: EmitFinish::FuncRoot },
    );

    while let Some(top) = stack.as_mut_slice().last_mut() {
        let rid = top.region;
        let indent = top.indent;
        let nodes = module.region_nodes(rid);

        if let Some(&nid) = nodes.get(top.next_node) {
            top.next_node += 1;
            let Some(&kind) = module.node_kinds().get(nid.index()) else { continue };
            let outs = module.node_outputs(nid);
            let out_range =
                module.node_output_ranges().get(nid.index()).copied().unwrap_or(RangeU32::EMPTY);

            match kind {
                NodeKind::If { cond, inputs, then_region, else_region } => {
                    // Declare mutable outputs before the `if`.
                    emit_output_decls(module, &mut out, outs, indent, lang, alloc)?;
                    push_indent(&mut out, alloc, indent);
                    out.push_str(alloc, "if (");
                    push_val(&mut out, alloc, cond);
                    out.push_str(alloc, ") {\n");
                    emit_region_param_bindings(
                        module,
                        &mut out,
                        then_region,
                        inputs,
                        indent + 1,
                        lang,
                        alloc,
                    )?;
                    if stack.len() >= MAX_REGION_DEPTH {
                        return Err(LowerGpuError::NestingTooDeep { limit: MAX_REGION_DEPTH });
                    }
                    stack.push(
                        alloc,
                        EmitFrame {
                            region: then_region,
                            next_node: 0,
                            indent: indent + 1,
                            finish: EmitFinish::IfThen {
                                else_region,
                                inputs,
                                node_outputs: out_range,
                            },
                        },
                    );
                }

                NodeKind::Switch { scrutinee, inputs, arms, default_region } => {
                    emit_output_decls(module, &mut out, outs, indent, lang, alloc)?;
                    push_indent(&mut out, alloc, indent);
                    out.push_str(alloc, "switch (");
                    push_val(&mut out, alloc, scrutinee);
                    out.push_str(alloc, ") {\n");

                    let arm_slice = module.switch_arm_slice(arms);
                    if stack.len() >= MAX_REGION_DEPTH {
                        return Err(LowerGpuError::NestingTooDeep { limit: MAX_REGION_DEPTH });
                    }
                    if let Some(&first_arm) = arm_slice.first() {
                        push_indent(&mut out, alloc, indent + 1);
                        out.push_str(alloc, "case ");
                        push_u64(&mut out, alloc, first_arm.value);
                        out.push_str(alloc, lang_case_open(lang));
                        emit_region_param_bindings(
                            module,
                            &mut out,
                            first_arm.region,
                            inputs,
                            indent + 2,
                            lang,
                            alloc,
                        )?;
                        stack.push(
                            alloc,
                            EmitFrame {
                                region: first_arm.region,
                                next_node: 0,
                                indent: indent + 2,
                                finish: EmitFinish::SwitchArm {
                                    arms,
                                    next_arm: 1,
                                    default_region,
                                    inputs,
                                    node_outputs: out_range,
                                },
                            },
                        );
                    } else {
                        push_indent(&mut out, alloc, indent + 1);
                        out.push_str(alloc, lang_default_open(lang));
                        emit_region_param_bindings(
                            module,
                            &mut out,
                            default_region,
                            inputs,
                            indent + 2,
                            lang,
                            alloc,
                        )?;
                        stack.push(
                            alloc,
                            EmitFrame {
                                region: default_region,
                                next_node: 0,
                                indent: indent + 2,
                                finish: EmitFinish::SwitchDefault { node_outputs: out_range },
                            },
                        );
                    }
                }

                NodeKind::For { start, end, step, init_vals, body_region, .. } => {
                    // Initialize carried loop variables into the `For` node's output variables.
                    let inits = module.val_slice(init_vals);
                    for (&ov, &iv) in outs.iter().zip(inits.iter()) {
                        if let Some(s) = module.val_ty(ov).and_then(HlirTy::scalar) {
                            emit_var_init(&mut out, alloc, indent, lang, s, ov, iv)?;
                        }
                    }

                    let bp = module.region_params(body_region);
                    let iv_val = bp[0];
                    let iv_scalar =
                        module.val_ty(iv_val).and_then(HlirTy::scalar).unwrap_or(ScalarTy::U32);
                    let iv_ty_s = lang_scalar(lang, iv_scalar)?;

                    push_indent(&mut out, alloc, indent);
                    match lang {
                        GpuLang::Msl => {
                            out.push_str(alloc, "for (");
                            out.push_str(alloc, iv_ty_s);
                            out.push_str(alloc, " ");
                            push_val(&mut out, alloc, iv_val);
                            out.push_str(alloc, " = ");
                            push_val(&mut out, alloc, start);
                            out.push_str(alloc, "; ");
                            push_val(&mut out, alloc, iv_val);
                            out.push_str(alloc, " < ");
                            push_val(&mut out, alloc, end);
                            out.push_str(alloc, "; ");
                            push_val(&mut out, alloc, iv_val);
                            out.push_str(alloc, " += ");
                            push_val(&mut out, alloc, step);
                            out.push_str(alloc, ") {\n");
                        }
                        GpuLang::Wgsl => {
                            out.push_str(alloc, "for (var ");
                            push_val(&mut out, alloc, iv_val);
                            out.push_str(alloc, ": ");
                            out.push_str(alloc, iv_ty_s);
                            out.push_str(alloc, " = ");
                            push_val(&mut out, alloc, start);
                            out.push_str(alloc, "; ");
                            push_val(&mut out, alloc, iv_val);
                            out.push_str(alloc, " < ");
                            push_val(&mut out, alloc, end);
                            out.push_str(alloc, "; ");
                            push_val(&mut out, alloc, iv_val);
                            out.push_str(alloc, " = ");
                            push_val(&mut out, alloc, iv_val);
                            out.push_str(alloc, " + ");
                            push_val(&mut out, alloc, step);
                            out.push_str(alloc, ") {\n");
                        }
                    }

                    if opts.loop_fuel.is_some() {
                        emit_fuel_check(&mut out, alloc, indent + 1, lang);
                    }

                    // Bind body's carried params to the loop output variables.
                    for (&p, &ov) in bp[1..].iter().zip(outs.iter()) {
                        if let Some(s) = module.val_ty(p).and_then(HlirTy::scalar) {
                            emit_const_alias(&mut out, alloc, indent + 1, lang, s, p, ov)?;
                        }
                    }

                    if stack.len() >= MAX_REGION_DEPTH {
                        return Err(LowerGpuError::NestingTooDeep { limit: MAX_REGION_DEPTH });
                    }
                    stack.push(
                        alloc,
                        EmitFrame {
                            region: body_region,
                            next_node: 0,
                            indent: indent + 1,
                            finish: EmitFinish::ForBody { node_outputs: out_range },
                        },
                    );
                }

                NodeKind::While { init_vals, cond_region, body_region } => {
                    let inits = module.val_slice(init_vals);
                    for (&ov, &iv) in outs.iter().zip(inits.iter()) {
                        if let Some(s) = module.val_ty(ov).and_then(HlirTy::scalar) {
                            emit_var_init(&mut out, alloc, indent, lang, s, ov, iv)?;
                        }
                    }
                    push_indent(&mut out, alloc, indent);
                    match lang {
                        GpuLang::Msl => out.push_str(alloc, "while (true) {\n"),
                        GpuLang::Wgsl => out.push_str(alloc, "loop {\n"),
                    }
                    if opts.loop_fuel.is_some() {
                        emit_fuel_check(&mut out, alloc, indent + 1, lang);
                    }
                    for (&p, &ov) in module.region_params(cond_region).iter().zip(outs.iter()) {
                        if let Some(s) = module.val_ty(p).and_then(HlirTy::scalar) {
                            emit_const_alias(&mut out, alloc, indent + 1, lang, s, p, ov)?;
                        }
                    }
                    if stack.len() >= MAX_REGION_DEPTH {
                        return Err(LowerGpuError::NestingTooDeep { limit: MAX_REGION_DEPTH });
                    }
                    stack.push(
                        alloc,
                        EmitFrame {
                            region: cond_region,
                            next_node: 0,
                            indent: indent + 1,
                            finish: EmitFinish::WhileCond {
                                body_region,
                                node_outputs: out_range,
                            },
                        },
                    );
                }

                NodeKind::Tile { body_region, .. } => {
                    if stack.len() >= MAX_REGION_DEPTH {
                        return Err(LowerGpuError::NestingTooDeep { limit: MAX_REGION_DEPTH });
                    }
                    stack.push(
                        alloc,
                        EmitFrame {
                            region: body_region,
                            next_node: 0,
                            indent,
                            finish: EmitFinish::TileBody,
                        },
                    );
                }

                NodeKind::FusedPipeline {
                    source_buf,
                    rhs_buf,
                    len,
                    elem,
                    stages,
                    sink,
                    ..
                } => {
                    emit_fused_pipeline(
                        module, &mut out, nid, source_buf, rhs_buf, len, elem, stages, sink, outs,
                        indent, lang, alloc,
                    )?;
                }

                NodeKind::Source { .. }
                | NodeKind::Map { .. }
                | NodeKind::Filter { .. }
                | NodeKind::Zip { .. }
                | NodeKind::Reduce { .. }
                | NodeKind::Scan { .. } => {
                    return Err(LowerGpuError::UnfusedStreamNode { node: nid });
                }

                _ => {
                    emit_simple_stmt(module, &mut out, kind, outs, indent, lang, alloc)?;
                }
            }
        } else {
            let Some(frame) = stack.pop() else {
                break;
            };
            let results = module.region_results(frame.region);
            match frame.finish {
                EmitFinish::FuncRoot => {
                    out.push_str(alloc, "}\n");
                }

                EmitFinish::IfThen { else_region, inputs, node_outputs } => {
                    emit_assign_results(
                        module,
                        &mut out,
                        module.val_slice(node_outputs),
                        results,
                        frame.indent,
                        alloc,
                    );
                    push_indent(&mut out, alloc, frame.indent - 1);
                    out.push_str(alloc, "} else {\n");
                    emit_region_param_bindings(
                        module,
                        &mut out,
                        else_region,
                        inputs,
                        frame.indent,
                        lang,
                        alloc,
                    )?;
                    stack.push(
                        alloc,
                        EmitFrame {
                            region: else_region,
                            next_node: 0,
                            indent: frame.indent,
                            finish: EmitFinish::IfElse { node_outputs },
                        },
                    );
                }

                EmitFinish::IfElse { node_outputs } => {
                    emit_assign_results(
                        module,
                        &mut out,
                        module.val_slice(node_outputs),
                        results,
                        frame.indent,
                        alloc,
                    );
                    push_indent(&mut out, alloc, frame.indent - 1);
                    out.push_str(alloc, "}\n");
                }

                EmitFinish::SwitchArm {
                    arms,
                    next_arm,
                    default_region,
                    inputs,
                    node_outputs,
                } => {
                    emit_assign_results(
                        module,
                        &mut out,
                        module.val_slice(node_outputs),
                        results,
                        frame.indent,
                        alloc,
                    );
                    if lang == GpuLang::Msl {
                        push_indent(&mut out, alloc, frame.indent);
                        out.push_str(alloc, "break;\n");
                    }
                    push_indent(&mut out, alloc, frame.indent - 1);
                    out.push_str(alloc, "}\n");

                    let arm_slice = module.switch_arm_slice(arms);
                    if let Some(&arm) = arm_slice.get(next_arm) {
                        push_indent(&mut out, alloc, frame.indent - 1);
                        out.push_str(alloc, "case ");
                        push_u64(&mut out, alloc, arm.value);
                        out.push_str(alloc, lang_case_open(lang));
                        emit_region_param_bindings(
                            module,
                            &mut out,
                            arm.region,
                            inputs,
                            frame.indent,
                            lang,
                            alloc,
                        )?;
                        stack.push(
                            alloc,
                            EmitFrame {
                                region: arm.region,
                                next_node: 0,
                                indent: frame.indent,
                                finish: EmitFinish::SwitchArm {
                                    arms,
                                    next_arm: next_arm + 1,
                                    default_region,
                                    inputs,
                                    node_outputs,
                                },
                            },
                        );
                    } else {
                        push_indent(&mut out, alloc, frame.indent - 1);
                        out.push_str(alloc, lang_default_open(lang));
                        emit_region_param_bindings(
                            module,
                            &mut out,
                            default_region,
                            inputs,
                            frame.indent,
                            lang,
                            alloc,
                        )?;
                        stack.push(
                            alloc,
                            EmitFrame {
                                region: default_region,
                                next_node: 0,
                                indent: frame.indent,
                                finish: EmitFinish::SwitchDefault { node_outputs },
                            },
                        );
                    }
                }

                EmitFinish::SwitchDefault { node_outputs } => {
                    emit_assign_results(
                        module,
                        &mut out,
                        module.val_slice(node_outputs),
                        results,
                        frame.indent,
                        alloc,
                    );
                    if lang == GpuLang::Msl {
                        push_indent(&mut out, alloc, frame.indent);
                        out.push_str(alloc, "break;\n");
                    }
                    push_indent(&mut out, alloc, frame.indent - 1);
                    out.push_str(alloc, "}\n");
                    push_indent(&mut out, alloc, frame.indent - 2);
                    out.push_str(alloc, "}\n");
                }

                EmitFinish::ForBody { node_outputs } | EmitFinish::WhileBody { node_outputs } => {
                    emit_assign_results(
                        module,
                        &mut out,
                        module.val_slice(node_outputs),
                        results,
                        frame.indent,
                        alloc,
                    );
                    push_indent(&mut out, alloc, frame.indent - 1);
                    out.push_str(alloc, "}\n");
                }

                EmitFinish::WhileCond { body_region, node_outputs } => {
                    push_indent(&mut out, alloc, frame.indent);
                    out.push_str(alloc, "if (!(");
                    push_val(&mut out, alloc, results[0]);
                    out.push_str(alloc, ")) { break; }\n");
                    let outs = module.val_slice(node_outputs);
                    for (&p, &ov) in module.region_params(body_region).iter().zip(outs.iter()) {
                        if let Some(s) = module.val_ty(p).and_then(HlirTy::scalar) {
                            emit_const_alias(&mut out, alloc, frame.indent, lang, s, p, ov)?;
                        }
                    }
                    stack.push(
                        alloc,
                        EmitFrame {
                            region: body_region,
                            next_node: 0,
                            indent: frame.indent,
                            finish: EmitFinish::WhileBody { node_outputs },
                        },
                    );
                }

                EmitFinish::TileBody => {}
            }
        }
    }

    Ok(LinearGuard::dismiss(out))
}

fn emit_fused_pipeline<'id, A: Allocator>(
    module: &HlirModule<'id>,
    out: &mut UnmanagedString<'id>,
    nid: NodeId,
    source_buf: ValId,
    rhs_buf: Option<ValId>,
    len: u32,
    elem: ScalarTy,
    stages: RangeU32,
    sink: FusedSink,
    outs: &[ValId],
    indent: u32,
    lang: GpuLang,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<(), LowerGpuError> {
    let acc_val = outs[0];
    let acc_scalar = module.val_ty(acc_val).and_then(HlirTy::scalar).unwrap_or(elem);

    // Initialize accumulator before the single fused loop.
    match sink {
        FusedSink::Reduce { init, .. } | FusedSink::Scan { init, .. } => {
            emit_var_init(out, alloc, indent, lang, acc_scalar, acc_val, init)?;
        }
        FusedSink::Store { .. } => {
            let ty_s = lang_scalar(lang, ScalarTy::U32)?;
            push_indent(out, alloc, indent);
            match lang {
                GpuLang::Msl => {
                    out.push_str(alloc, ty_s);
                    out.push_str(alloc, " ");
                    push_val(out, alloc, acc_val);
                    out.push_str(alloc, " = 0u;\n");
                }
                GpuLang::Wgsl => {
                    out.push_str(alloc, "var ");
                    push_val(out, alloc, acc_val);
                    out.push_str(alloc, ": u32 = 0u;\n");
                }
            }
        }
    }

    // Single zero-allocation structured `for` loop!
    push_indent(out, alloc, indent);
    match lang {
        GpuLang::Msl => {
            out.push_str(alloc, "for (uint f_i");
            push_u32(out, alloc, nid.0);
            out.push_str(alloc, " = 0u; f_i");
            push_u32(out, alloc, nid.0);
            out.push_str(alloc, " < ");
            push_u32(out, alloc, len);
            out.push_str(alloc, "u; f_i");
            push_u32(out, alloc, nid.0);
            out.push_str(alloc, " += 1u) {\n");
        }
        GpuLang::Wgsl => {
            out.push_str(alloc, "for (var f_i");
            push_u32(out, alloc, nid.0);
            out.push_str(alloc, ": u32 = 0u; f_i");
            push_u32(out, alloc, nid.0);
            out.push_str(alloc, " < ");
            push_u32(out, alloc, len);
            out.push_str(alloc, "u; f_i");
            push_u32(out, alloc, nid.0);
            out.push_str(alloc, " = f_i");
            push_u32(out, alloc, nid.0);
            out.push_str(alloc, " + 1u) {\n");
        }
    }

    let body_indent = indent + 1;
    let elem_ty_s = lang_scalar(lang, elem)?;
    push_indent(out, alloc, body_indent);
    match lang {
        GpuLang::Msl => {
            out.push_str(alloc, elem_ty_s);
            out.push_str(alloc, " f_cur");
            push_u32(out, alloc, nid.0);
            out.push_str(alloc, " = ");
        }
        GpuLang::Wgsl => {
            out.push_str(alloc, "var f_cur");
            push_u32(out, alloc, nid.0);
            out.push_str(alloc, ": ");
            out.push_str(alloc, elem_ty_s);
            out.push_str(alloc, " = ");
        }
    }
    push_val(out, alloc, source_buf);
    out.push_str(alloc, "[f_i");
    push_u32(out, alloc, nid.0);
    out.push_str(alloc, "];\n");

    if let Some(rb) = rhs_buf {
        let re = match module.val_ty(rb) {
            Some(HlirTy::Ptr { elem: e, .. }) => e,
            _ => elem,
        };
        let re_s = lang_scalar(lang, re)?;
        push_indent(out, alloc, body_indent);
        match lang {
            GpuLang::Msl => {
                out.push_str(alloc, re_s);
                out.push_str(alloc, " f_rhs");
                push_u32(out, alloc, nid.0);
                out.push_str(alloc, " = ");
            }
            GpuLang::Wgsl => {
                out.push_str(alloc, "let f_rhs");
                push_u32(out, alloc, nid.0);
                out.push_str(alloc, ": ");
                out.push_str(alloc, re_s);
                out.push_str(alloc, " = ");
            }
        }
        push_val(out, alloc, rb);
        out.push_str(alloc, "[f_i");
        push_u32(out, alloc, nid.0);
        out.push_str(alloc, "];\n");
    }

    let mut open_filters = 0u32;
    let mut cur_indent = body_indent;
    let mut cur_scalar = elem;

    for &stage in module.fused_stage_slice(stages) {
        match stage {
            FusedStage::Map { region } => {
                let p = module.region_params(region)[0];
                let p_ty = lang_scalar(lang, cur_scalar)?;
                push_indent(out, alloc, cur_indent);
                emit_decl_prefix(out, alloc, lang, p_ty, p, true);
                out.push_str(alloc, "f_cur");
                push_u32(out, alloc, nid.0);
                out.push_str(alloc, ";\n");
                emit_pure_region_stmts(module, out, region, cur_indent, lang, alloc)?;
                let res = module.region_results(region)[0];
                if let Some(next_s) = module.val_ty(res).and_then(HlirTy::scalar) {
                    if next_s != cur_scalar {
                        cur_scalar = next_s;
                    }
                }
                push_indent(out, alloc, cur_indent);
                out.push_str(alloc, "f_cur");
                push_u32(out, alloc, nid.0);
                out.push_str(alloc, " = ");
                push_val(out, alloc, res);
                out.push_str(alloc, ";\n");
            }
            FusedStage::ZipMap { region } => {
                let ps = module.region_params(region);
                let p0_ty = lang_scalar(lang, cur_scalar)?;
                push_indent(out, alloc, cur_indent);
                emit_decl_prefix(out, alloc, lang, p0_ty, ps[0], true);
                out.push_str(alloc, "f_cur");
                push_u32(out, alloc, nid.0);
                out.push_str(alloc, ";\n");

                let p1_scalar =
                    module.val_ty(ps[1]).and_then(HlirTy::scalar).unwrap_or(cur_scalar);
                let p1_ty = lang_scalar(lang, p1_scalar)?;
                push_indent(out, alloc, cur_indent);
                emit_decl_prefix(out, alloc, lang, p1_ty, ps[1], true);
                out.push_str(alloc, "f_rhs");
                push_u32(out, alloc, nid.0);
                out.push_str(alloc, ";\n");

                emit_pure_region_stmts(module, out, region, cur_indent, lang, alloc)?;
                let res = module.region_results(region)[0];
                if let Some(next_s) = module.val_ty(res).and_then(HlirTy::scalar) {
                    cur_scalar = next_s;
                }
                push_indent(out, alloc, cur_indent);
                out.push_str(alloc, "f_cur");
                push_u32(out, alloc, nid.0);
                out.push_str(alloc, " = ");
                push_val(out, alloc, res);
                out.push_str(alloc, ";\n");
            }
            FusedStage::Filter { region } => {
                let p = module.region_params(region)[0];
                let p_ty = lang_scalar(lang, cur_scalar)?;
                push_indent(out, alloc, cur_indent);
                emit_decl_prefix(out, alloc, lang, p_ty, p, true);
                out.push_str(alloc, "f_cur");
                push_u32(out, alloc, nid.0);
                out.push_str(alloc, ";\n");
                emit_pure_region_stmts(module, out, region, cur_indent, lang, alloc)?;
                let pred = module.region_results(region)[0];
                push_indent(out, alloc, cur_indent);
                out.push_str(alloc, "if (");
                push_val(out, alloc, pred);
                out.push_str(alloc, ") {\n");
                cur_indent += 1;
                open_filters += 1;
            }
        }
    }

    // Emit terminal sink update inside the surviving block.
    match sink {
        FusedSink::Reduce { op, .. } => {
            push_indent(out, alloc, cur_indent);
            push_val(out, alloc, acc_val);
            out.push_str(alloc, " = ");
            emit_monoid_expr(out, alloc, op, acc_val, nid);
            out.push_str(alloc, ";\n");
        }
        FusedSink::Scan { op, out_buf, inclusive, .. } => {
            if !inclusive {
                push_indent(out, alloc, cur_indent);
                push_val(out, alloc, out_buf);
                out.push_str(alloc, "[f_i");
                push_u32(out, alloc, nid.0);
                out.push_str(alloc, "] = ");
                push_val(out, alloc, acc_val);
                out.push_str(alloc, ";\n");
            }
            push_indent(out, alloc, cur_indent);
            push_val(out, alloc, acc_val);
            out.push_str(alloc, " = ");
            emit_monoid_expr(out, alloc, op, acc_val, nid);
            out.push_str(alloc, ";\n");
            if inclusive {
                push_indent(out, alloc, cur_indent);
                push_val(out, alloc, out_buf);
                out.push_str(alloc, "[f_i");
                push_u32(out, alloc, nid.0);
                out.push_str(alloc, "] = ");
                push_val(out, alloc, acc_val);
                out.push_str(alloc, ";\n");
            }
        }
        FusedSink::Store { out_buf } => {
            push_indent(out, alloc, cur_indent);
            push_val(out, alloc, out_buf);
            out.push_str(alloc, "[");
            push_val(out, alloc, acc_val);
            out.push_str(alloc, "] = f_cur");
            push_u32(out, alloc, nid.0);
            out.push_str(alloc, ";\n");
            push_indent(out, alloc, cur_indent);
            push_val(out, alloc, acc_val);
            out.push_str(alloc, " = ");
            push_val(out, alloc, acc_val);
            out.push_str(alloc, " + 1u;\n");
        }
    }

    for _ in 0..open_filters {
        cur_indent -= 1;
        push_indent(out, alloc, cur_indent);
        out.push_str(alloc, "}\n");
    }

    push_indent(out, alloc, indent);
    out.push_str(alloc, "}\n");
    Ok(())
}

fn emit_monoid_expr<'id, A: Allocator>(
    out: &mut UnmanagedString<'id>,
    alloc: &BrandedAlloc<'id, A>,
    op: MonoidOp,
    acc: ValId,
    nid: NodeId,
) {
    match op {
        MonoidOp::Add => {
            push_val(out, alloc, acc);
            out.push_str(alloc, " + f_cur");
            push_u32(out, alloc, nid.0);
        }
        MonoidOp::Mul => {
            push_val(out, alloc, acc);
            out.push_str(alloc, " * f_cur");
            push_u32(out, alloc, nid.0);
        }
        MonoidOp::Min => {
            out.push_str(alloc, "min(");
            push_val(out, alloc, acc);
            out.push_str(alloc, ", f_cur");
            push_u32(out, alloc, nid.0);
            out.push_str(alloc, ")");
        }
        MonoidOp::Max => {
            out.push_str(alloc, "max(");
            push_val(out, alloc, acc);
            out.push_str(alloc, ", f_cur");
            push_u32(out, alloc, nid.0);
            out.push_str(alloc, ")");
        }
    }
}

fn emit_pure_region_stmts<'id, A: Allocator>(
    module: &HlirModule<'id>,
    out: &mut UnmanagedString<'id>,
    region: RegionId,
    indent: u32,
    lang: GpuLang,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<(), LowerGpuError> {
    for &nid in module.region_nodes(region) {
        let Some(&kind) = module.node_kinds().get(nid.index()) else { continue };
        let outs = module.node_outputs(nid);
        emit_simple_stmt(module, out, kind, outs, indent, lang, alloc)?;
    }
    Ok(())
}

fn emit_simple_stmt<'id, A: Allocator>(
    module: &HlirModule<'id>,
    out: &mut UnmanagedString<'id>,
    kind: NodeKind,
    outs: &[ValId],
    indent: u32,
    lang: GpuLang,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<(), LowerGpuError> {
    match kind {
        NodeKind::ConstI32(v) => {
            let ov = outs[0];
            let ty_s = lang_scalar(lang, ScalarTy::I32)?;
            push_indent(out, alloc, indent);
            emit_decl_prefix(out, alloc, lang, ty_s, ov, true);
            push_i64(out, alloc, i64::from(v));
            if lang == GpuLang::Wgsl {
                out.push_str(alloc, "i");
            }
            out.push_str(alloc, ";\n");
        }
        NodeKind::ConstU32(v) => {
            let ov = outs[0];
            let ty_s = lang_scalar(lang, ScalarTy::U32)?;
            push_indent(out, alloc, indent);
            emit_decl_prefix(out, alloc, lang, ty_s, ov, true);
            push_u32(out, alloc, v);
            out.push_str(alloc, "u;\n");
        }
        NodeKind::ConstI64(v) => {
            let ov = outs[0];
            let ty_s = lang_scalar(lang, ScalarTy::I64)?;
            push_indent(out, alloc, indent);
            emit_decl_prefix(out, alloc, lang, ty_s, ov, true);
            push_i64(out, alloc, v);
            out.push_str(alloc, ";\n");
        }
        NodeKind::ConstF32(bits) => {
            let ov = outs[0];
            let ty_s = lang_scalar(lang, ScalarTy::F32)?;
            push_indent(out, alloc, indent);
            emit_decl_prefix(out, alloc, lang, ty_s, ov, true);
            push_f32_lit(out, alloc, f32::from_bits(bits), lang);
            out.push_str(alloc, ";\n");
        }
        NodeKind::ConstBool(v) => {
            let ov = outs[0];
            let ty_s = lang_scalar(lang, ScalarTy::Bool)?;
            push_indent(out, alloc, indent);
            emit_decl_prefix(out, alloc, lang, ty_s, ov, true);
            out.push_str(alloc, if v { "true" } else { "false" });
            out.push_str(alloc, ";\n");
        }
        NodeKind::GpuThreadId { axis } => {
            let ov = outs[0];
            let ty_s = lang_scalar(lang, ScalarTy::U32)?;
            push_indent(out, alloc, indent);
            emit_decl_prefix(out, alloc, lang, ty_s, ov, true);
            out.push_str(alloc, match axis {
                0 => "gid.x",
                1 => "gid.y",
                _ => "gid.z",
            });
            out.push_str(alloc, ";\n");
        }
        NodeKind::GpuBuiltin { kind, axis } => {
            let ov = outs[0];
            let ty_s = lang_scalar(lang, ScalarTy::U32)?;
            push_indent(out, alloc, indent);
            emit_decl_prefix(out, alloc, lang, ty_s, ov, true);
            let var = match kind {
                GpuBuiltinKind::GlobalId => "gid",
                GpuBuiltinKind::LocalId => "lid",
                GpuBuiltinKind::WorkgroupId => "wgid",
                GpuBuiltinKind::NumWorkgroups => "nwg",
            };
            out.push_str(alloc, var);
            out.push_str(alloc, match axis {
                0 => ".x",
                1 => ".y",
                _ => ".z",
            });
            out.push_str(alloc, ";\n");
        }
        NodeKind::Barrier { .. } => {
            push_indent(out, alloc, indent);
            match lang {
                GpuLang::Msl => out.push_str(alloc, "threadgroup_barrier(mem_flags::mem_threadgroup);\n"),
                GpuLang::Wgsl => out.push_str(alloc, "workgroupBarrier();\n"),
            }
        }
        NodeKind::Unary { op, arg } => {
            let ov = outs[0];
            let dst_s = module.val_ty(ov).and_then(HlirTy::scalar).unwrap_or(ScalarTy::F32);
            let ty_s = lang_scalar(lang, dst_s)?;
            push_indent(out, alloc, indent);
            emit_decl_prefix(out, alloc, lang, ty_s, ov, true);
            match op {
                UnaryOp::Neg => {
                    out.push_str(alloc, "-");
                    push_val(out, alloc, arg);
                }
                UnaryOp::Not => {
                    out.push_str(alloc, "!");
                    push_val(out, alloc, arg);
                }
                UnaryOp::Abs => {
                    out.push_str(alloc, "abs(");
                    push_val(out, alloc, arg);
                    out.push_str(alloc, ")");
                }
                UnaryOp::Sqrt => {
                    out.push_str(alloc, "sqrt(");
                    push_val(out, alloc, arg);
                    out.push_str(alloc, ")");
                }
                UnaryOp::Exp => {
                    out.push_str(alloc, "exp(");
                    push_val(out, alloc, arg);
                    out.push_str(alloc, ")");
                }
                UnaryOp::Sin => {
                    out.push_str(alloc, "sin(");
                    push_val(out, alloc, arg);
                    out.push_str(alloc, ")");
                }
                UnaryOp::Cos => {
                    out.push_str(alloc, "cos(");
                    push_val(out, alloc, arg);
                    out.push_str(alloc, ")");
                }
                UnaryOp::Floor => {
                    out.push_str(alloc, "floor(");
                    push_val(out, alloc, arg);
                    out.push_str(alloc, ")");
                }
                UnaryOp::Fract => {
                    out.push_str(alloc, "fract(");
                    push_val(out, alloc, arg);
                    out.push_str(alloc, ")");
                }
                UnaryOp::Rsqrt => {
                    out.push_str(alloc, match lang {
                        GpuLang::Msl => "rsqrt(",
                        GpuLang::Wgsl => "inverseSqrt(",
                    });
                    push_val(out, alloc, arg);
                    out.push_str(alloc, ")");
                }
                UnaryOp::Cast(dst) => {
                    let cast_s = lang_scalar(lang, dst)?;
                    out.push_str(alloc, cast_s);
                    out.push_str(alloc, "(");
                    push_val(out, alloc, arg);
                    out.push_str(alloc, ")");
                }
            }
            out.push_str(alloc, ";\n");
        }
        NodeKind::Binary { op, lhs, rhs } => {
            let ov = outs[0];
            let dst_s = module.val_ty(ov).and_then(HlirTy::scalar).unwrap_or(ScalarTy::F32);
            let ty_s = lang_scalar(lang, dst_s)?;
            push_indent(out, alloc, indent);
            emit_decl_prefix(out, alloc, lang, ty_s, ov, true);
            match op {
                BinaryOp::Min => {
                    out.push_str(alloc, "min(");
                    push_val(out, alloc, lhs);
                    out.push_str(alloc, ", ");
                    push_val(out, alloc, rhs);
                    out.push_str(alloc, ")");
                }
                BinaryOp::Max => {
                    out.push_str(alloc, "max(");
                    push_val(out, alloc, lhs);
                    out.push_str(alloc, ", ");
                    push_val(out, alloc, rhs);
                    out.push_str(alloc, ")");
                }
                BinaryOp::Pow => {
                    out.push_str(alloc, "pow(");
                    push_val(out, alloc, lhs);
                    out.push_str(alloc, ", ");
                    push_val(out, alloc, rhs);
                    out.push_str(alloc, ")");
                }
                BinaryOp::Atan2 => {
                    out.push_str(alloc, "atan2(");
                    push_val(out, alloc, lhs);
                    out.push_str(alloc, ", ");
                    push_val(out, alloc, rhs);
                    out.push_str(alloc, ")");
                }
                _ => {
                    let sym = match op {
                        BinaryOp::Add => " + ",
                        BinaryOp::Sub => " - ",
                        BinaryOp::Mul => " * ",
                        BinaryOp::Div => " / ",
                        BinaryOp::Rem => " % ",
                        BinaryOp::And => " & ",
                        BinaryOp::Or => " | ",
                        BinaryOp::Xor => " ^ ",
                        BinaryOp::Shl => " << ",
                        BinaryOp::Shr => " >> ",
                        BinaryOp::Eq => " == ",
                        BinaryOp::Ne => " != ",
                        BinaryOp::Lt => " < ",
                        BinaryOp::Le => " <= ",
                        BinaryOp::Gt => " > ",
                        BinaryOp::Ge => " >= ",
                        BinaryOp::Min | BinaryOp::Max | BinaryOp::Pow | BinaryOp::Atan2 => " + ",
                    };
                    out.push_str(alloc, "(");
                    push_val(out, alloc, lhs);
                    out.push_str(alloc, sym);
                    push_val(out, alloc, rhs);
                    out.push_str(alloc, ")");
                }
            }
            out.push_str(alloc, ";\n");
        }
        NodeKind::Select { cond, if_true, if_false } => {
            let ov = outs[0];
            let dst_s = module.val_ty(ov).and_then(HlirTy::scalar).unwrap_or(ScalarTy::F32);
            let ty_s = lang_scalar(lang, dst_s)?;
            push_indent(out, alloc, indent);
            emit_decl_prefix(out, alloc, lang, ty_s, ov, true);
            match lang {
                GpuLang::Msl => {
                    out.push_str(alloc, "(");
                    push_val(out, alloc, cond);
                    out.push_str(alloc, " ? ");
                    push_val(out, alloc, if_true);
                    out.push_str(alloc, " : ");
                    push_val(out, alloc, if_false);
                    out.push_str(alloc, ");\n");
                }
                GpuLang::Wgsl => {
                    out.push_str(alloc, "select(");
                    push_val(out, alloc, if_false);
                    out.push_str(alloc, ", ");
                    push_val(out, alloc, if_true);
                    out.push_str(alloc, ", ");
                    push_val(out, alloc, cond);
                    out.push_str(alloc, ");\n");
                }
            }
        }
        NodeKind::Load { buf, idx, .. } | NodeKind::SoaField { base: buf, idx, .. } => {
            let ov = outs[0];
            let dst_s = module.val_ty(ov).and_then(HlirTy::scalar).unwrap_or(ScalarTy::F32);
            let ty_s = lang_scalar(lang, dst_s)?;
            push_indent(out, alloc, indent);
            emit_decl_prefix(out, alloc, lang, ty_s, ov, true);
            push_val(out, alloc, buf);
            out.push_str(alloc, "[");
            push_val(out, alloc, idx);
            out.push_str(alloc, "];\n");
        }
        NodeKind::Store { buf, idx, val, .. } => {
            push_indent(out, alloc, indent);
            push_val(out, alloc, buf);
            out.push_str(alloc, "[");
            push_val(out, alloc, idx);
            out.push_str(alloc, "] = ");
            push_val(out, alloc, val);
            out.push_str(alloc, ";\n");
        }
        _ => {}
    }
    Ok(())
}

fn emit_output_decls<'id, A: Allocator>(
    module: &HlirModule<'id>,
    out: &mut UnmanagedString<'id>,
    outs: &[ValId],
    indent: u32,
    lang: GpuLang,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<(), LowerGpuError> {
    for &ov in outs {
        if let Some(s) = module.val_ty(ov).and_then(HlirTy::scalar) {
            let ty_s = lang_scalar(lang, s)?;
            push_indent(out, alloc, indent);
            match lang {
                GpuLang::Msl => {
                    out.push_str(alloc, ty_s);
                    out.push_str(alloc, " ");
                    push_val(out, alloc, ov);
                    out.push_str(alloc, ";\n");
                }
                GpuLang::Wgsl => {
                    out.push_str(alloc, "var ");
                    push_val(out, alloc, ov);
                    out.push_str(alloc, ": ");
                    out.push_str(alloc, ty_s);
                    out.push_str(alloc, ";\n");
                }
            }
        }
    }
    Ok(())
}

fn emit_region_param_bindings<'id, A: Allocator>(
    module: &HlirModule<'id>,
    out: &mut UnmanagedString<'id>,
    region: RegionId,
    inputs: RangeU32,
    indent: u32,
    lang: GpuLang,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<(), LowerGpuError> {
    let params = module.region_params(region);
    let in_vals = module.val_slice(inputs);
    for (&p, &iv) in params.iter().zip(in_vals.iter()) {
        if let Some(s) = module.val_ty(p).and_then(HlirTy::scalar) {
            emit_const_alias(out, alloc, indent, lang, s, p, iv)?;
        }
    }
    Ok(())
}

fn emit_assign_results<'id, A: Allocator>(
    module: &HlirModule<'id>,
    out: &mut UnmanagedString<'id>,
    outs: &[ValId],
    results: &[ValId],
    indent: u32,
    alloc: &BrandedAlloc<'id, A>,
) {
    for (&ov, &rv) in outs.iter().zip(results.iter()) {
        if module.val_ty(ov).and_then(HlirTy::scalar).is_some() {
            push_indent(out, alloc, indent);
            push_val(out, alloc, ov);
            out.push_str(alloc, " = ");
            push_val(out, alloc, rv);
            out.push_str(alloc, ";\n");
        }
    }
}

fn emit_var_init<'id, A: Allocator>(
    out: &mut UnmanagedString<'id>,
    alloc: &BrandedAlloc<'id, A>,
    indent: u32,
    lang: GpuLang,
    scalar: ScalarTy,
    dst: ValId,
    src: ValId,
) -> Result<(), LowerGpuError> {
    let ty_s = lang_scalar(lang, scalar)?;
    push_indent(out, alloc, indent);
    emit_decl_prefix(out, alloc, lang, ty_s, dst, false);
    push_val(out, alloc, src);
    out.push_str(alloc, ";\n");
    Ok(())
}

fn emit_const_alias<'id, A: Allocator>(
    out: &mut UnmanagedString<'id>,
    alloc: &BrandedAlloc<'id, A>,
    indent: u32,
    lang: GpuLang,
    scalar: ScalarTy,
    dst: ValId,
    src: ValId,
) -> Result<(), LowerGpuError> {
    let ty_s = lang_scalar(lang, scalar)?;
    push_indent(out, alloc, indent);
    emit_decl_prefix(out, alloc, lang, ty_s, dst, true);
    push_val(out, alloc, src);
    out.push_str(alloc, ";\n");
    Ok(())
}

fn emit_decl_prefix<'id, A: Allocator>(
    out: &mut UnmanagedString<'id>,
    alloc: &BrandedAlloc<'id, A>,
    lang: GpuLang,
    ty_s: &str,
    dst: ValId,
    immutable: bool,
) {
    match lang {
        GpuLang::Msl => {
            if immutable {
                out.push_str(alloc, "const ");
            }
            out.push_str(alloc, ty_s);
            out.push_str(alloc, " ");
            push_val(out, alloc, dst);
            out.push_str(alloc, " = ");
        }
        GpuLang::Wgsl => {
            out.push_str(alloc, if immutable { "let " } else { "var " });
            push_val(out, alloc, dst);
            out.push_str(alloc, ": ");
            out.push_str(alloc, ty_s);
            out.push_str(alloc, " = ");
        }
    }
}

#[inline]
fn lang_case_open(lang: GpuLang) -> &'static str {
    match lang {
        GpuLang::Msl => ": {\n",
        GpuLang::Wgsl => "u: {\n",
    }
}

#[inline]
fn lang_default_open(lang: GpuLang) -> &'static str {
    match lang {
        GpuLang::Msl => "default: {\n",
        GpuLang::Wgsl => "default: {\n",
    }
}

#[inline]
fn msl_scalar(s: ScalarTy) -> Result<&'static str, LowerGpuError> {
    Ok(match s {
        ScalarTy::Bool => "bool",
        ScalarTy::I32 => "int",
        ScalarTy::U32 => "uint",
        ScalarTy::I64 => "long",
        ScalarTy::U64 => "ulong",
        ScalarTy::F32 => "float",
        ScalarTy::F64 => return Err(LowerGpuError::UnsupportedType { ty: s, target: "MSL" }),
    })
}

#[inline]
fn wgsl_scalar(s: ScalarTy) -> Result<&'static str, LowerGpuError> {
    Ok(match s {
        ScalarTy::Bool => "bool",
        ScalarTy::I32 => "i32",
        ScalarTy::U32 => "u32",
        ScalarTy::F32 => "f32",
        ScalarTy::I64 | ScalarTy::U64 | ScalarTy::F64 => {
            return Err(LowerGpuError::UnsupportedType { ty: s, target: "WGSL" });
        }
    })
}

#[inline]
fn lang_scalar(lang: GpuLang, s: ScalarTy) -> Result<&'static str, LowerGpuError> {
    match lang {
        GpuLang::Msl => msl_scalar(s),
        GpuLang::Wgsl => wgsl_scalar(s),
    }
}

#[inline]
fn push_indent<'id, A: Allocator>(
    out: &mut UnmanagedString<'id>,
    alloc: &BrandedAlloc<'id, A>,
    depth: u32,
) {
    for _ in 0..depth {
        out.push_str(alloc, "    ");
    }
}

#[inline]
fn push_val<'id, A: Allocator>(
    out: &mut UnmanagedString<'id>,
    alloc: &BrandedAlloc<'id, A>,
    v: ValId,
) {
    out.push(alloc, 'v');
    push_u32(out, alloc, v.0);
}

fn push_u64<'id, A: Allocator>(
    out: &mut UnmanagedString<'id>,
    alloc: &BrandedAlloc<'id, A>,
    mut v: u64,
) {
    if v == 0 {
        out.push(alloc, '0');
        return;
    }
    let mut buf = ['0'; 20];
    let mut len = 0usize;
    for slot in buf.iter_mut() {
        if v == 0 {
            break;
        }
        *slot = char::from(b'0' + u64_low_u8(v % 10));
        v /= 10;
        len += 1;
    }
    if let Some(digits) = buf.get(..len) {
        for &ch in digits.iter().rev() {
            out.push(alloc, ch);
        }
    }
}

#[inline]
fn push_u32<'id, A: Allocator>(
    out: &mut UnmanagedString<'id>,
    alloc: &BrandedAlloc<'id, A>,
    v: u32,
) {
    push_u64(out, alloc, u64::from(v));
}

fn push_i64<'id, A: Allocator>(
    out: &mut UnmanagedString<'id>,
    alloc: &BrandedAlloc<'id, A>,
    v: i64,
) {
    if v < 0 {
        out.push(alloc, '-');
    }
    push_u64(out, alloc, v.unsigned_abs());
}

#[derive(Clone, Copy, Default)]
struct UsedBuiltins {
    global_id: bool,
    local_id: bool,
    workgroup_id: bool,
    num_workgroups: bool,
}

fn scan_used_gpu_builtins<'id, A: Allocator>(
    module: &HlirModule<'id>,
    root: RegionId,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<UsedBuiltins, LowerGpuError> {
    let mut used = UsedBuiltins::default();
    let mut stack =
        LinearGuard::new(UnmanagedVec::new(), |v: UnmanagedVec<'id, RegionId>| v.free(alloc));
    stack.push(alloc, root);
    while let Some(rid) = stack.pop() {
        for &nid in module.region_nodes(rid) {
            let Some(&kind) = module.node_kinds().get(nid.index()) else { continue };
            match kind {
                NodeKind::GpuThreadId { .. } => {
                    used.global_id = true;
                }
                NodeKind::GpuBuiltin { kind: bk, .. } => match bk {
                    GpuBuiltinKind::GlobalId => used.global_id = true,
                    GpuBuiltinKind::LocalId => used.local_id = true,
                    GpuBuiltinKind::WorkgroupId => used.workgroup_id = true,
                    GpuBuiltinKind::NumWorkgroups => used.num_workgroups = true,
                },
                NodeKind::If { then_region, else_region, .. } => {
                    if stack.len() + 2 > MAX_REGION_DEPTH * 2 {
                        return Err(LowerGpuError::NestingTooDeep { limit: MAX_REGION_DEPTH });
                    }
                    stack.push(alloc, then_region);
                    stack.push(alloc, else_region);
                }
                NodeKind::Switch { arms, default_region, .. } => {
                    stack.push(alloc, default_region);
                    for &arm in module.switch_arm_slice(arms) {
                        stack.push(alloc, arm.region);
                    }
                }
                NodeKind::For { body_region, .. } | NodeKind::Tile { body_region, .. } => {
                    stack.push(alloc, body_region);
                }
                NodeKind::While { cond_region, body_region, .. } => {
                    stack.push(alloc, cond_region);
                    stack.push(alloc, body_region);
                }
                NodeKind::FusedPipeline { stages, .. } => {
                    for &st in module.fused_stage_slice(stages) {
                        let r = match st {
                            FusedStage::Map { region }
                            | FusedStage::ZipMap { region }
                            | FusedStage::Filter { region } => region,
                        };
                        stack.push(alloc, r);
                    }
                }
                _ => {}
            }
        }
    }
    Ok(used)
}

fn emit_fuel_check<'id, A: Allocator>(
    out: &mut UnmanagedString<'id>,
    alloc: &BrandedAlloc<'id, A>,
    indent: u32,
    lang: GpuLang,
) {
    push_indent(out, alloc, indent);
    match lang {
        GpuLang::Msl => {
            out.push_str(alloc, "if (_bz_gpu_fuel == 0u) { break; } _bz_gpu_fuel -= 1u;\n");
        }
        GpuLang::Wgsl => {
            out.push_str(alloc, "if (_bz_gpu_fuel == 0u) { break; } _bz_gpu_fuel = _bz_gpu_fuel - 1u;\n");
        }
    }
}

/// Computes `x * 10^exp` in `f64` using binary exponentiation without `std`/`core::fmt`.
fn scale_pow10_f64(x: f64, exp: i32) -> f64 {
    let mut e = exp.unsigned_abs();
    let mut base = 10.0_f64;
    let mut p = 1.0_f64;
    while e > 0 {
        if (e & 1) != 0 {
            p *= base;
        }
        e >>= 1;
        if e > 0 {
            base *= base;
        }
    }
    if exp >= 0 { x * p } else { x / p }
}

/// Extracts a 9-digit decimal integer `100_000_000 <= n <= 999_999_999` from `scaled` in `[1e8, 1e9)`
/// rounded to nearest integer, using zero `as` casts.
fn f64_to_u32_9digits(mut x: f64) -> u32 {
    x += 0.5;
    let places: [u32; 9] = [
        100_000_000,
        10_000_000,
        1_000_000,
        100_000,
        10_000,
        1_000,
        100,
        10,
        1,
    ];
    let mut acc = 0u32;
    for place in places {
        let pf = f64::from(place);
        let mut d = 0u32;
        for _ in 0..9 {
            if x >= pf {
                x -= pf;
                d += 1;
            } else {
                break;
            }
        }
        acc += d * place;
    }
    acc
}

/// Returns `(mantissa, exp10_of_msd)` where `mantissa` has no trailing zeros and is the shortest
/// decimal representation that rounds back to positive finite `v: f32`.
fn shortest_f32_decimal(v: f32) -> (u32, i32) {
    let bits = v.to_bits();
    let accept_bounds = (bits & 1) == 0;
    let xf = f64::from(v);
    let prev = f64::from(f32::from_bits(bits - 1));
    let lo = 0.5 * (prev + xf);
    let hi = if bits == f32::MAX.to_bits() {
        xf + 0.5 * (xf - prev)
    } else {
        0.5 * (xf + f64::from(f32::from_bits(bits + 1)))
    };

    // Find decimal exponent `e10` such that `1.0 <= xf * 10^(-e10) < 10.0`.
    let mut e10: i32 = 0;
    let mut norm = xf;
    while norm >= 1e8 {
        norm *= 1e-8;
        e10 += 8;
    }
    while norm < 1e-7 {
        norm *= 1e8;
        e10 -= 8;
    }
    while norm >= 10.0 {
        norm *= 0.1;
        e10 += 1;
    }
    while norm < 1.0 {
        norm *= 10.0;
        e10 -= 1;
    }

    let scaled = scale_pow10_f64(xf, 8 - e10);
    let mut mant = f64_to_u32_9digits(scaled);
    if mant >= 1_000_000_000 {
        mant /= 10;
        e10 += 1;
    }

    // Try progressively shorter prefixes (1..=9 digits), picking the shortest one inside the
    // rounding interval `(lo, hi)` (or `[lo, hi]` when `accept_bounds`).
    let divs: [(i32, u32); 9] = [
        (0, 100_000_000),
        (1, 10_000_000),
        (2, 1_000_000),
        (3, 100_000),
        (4, 10_000),
        (5, 1_000),
        (6, 100),
        (7, 10),
        (8, 1),
    ];
    for (idx, div) in divs {
        let q = mant / div;
        let exp_of_q = e10 - idx;
        let mut best: Option<(u32, f64)> = None;
        for cand in [q, q + 1] {
            if cand == 0 {
                continue;
            }
            let val = scale_pow10_f64(f64::from(cand), exp_of_q);
            let inside = if accept_bounds { val >= lo && val <= hi } else { val > lo && val < hi };
            if inside {
                let err = (val - xf).abs();
                let take = match best {
                    None => true,
                    Some((prev_c, prev_err)) => {
                        err < prev_err || (err == prev_err && (cand & 1) == 0 && (prev_c & 1) != 0)
                    }
                };
                if take {
                    best = Some((cand, err));
                }
            }
        }
        if let Some((cand, _)) = best {
            let mut m = cand;
            let mut e = e10;
            // Check if rounding carried into an extra digit (e.g. 999 -> 1000).
            let threshold = 1_000_000_000 / div;
            if m >= threshold {
                e += 1;
            }
            while m > 0 && m % 10 == 0 {
                m /= 10;
            }
            return (m, e);
        }
    }

    while mant > 0 && mant % 10 == 0 {
        mant /= 10;
    }
    (mant, e10)
}

/// Zero-alloc exact lossless IEEE-754 shortest round-trip formatter for `f32` literals
/// (plus `±INFINITY` / `NaN` guards), with zero `core::fmt`.
fn push_f32_lit<'id, A: Allocator>(
    out: &mut UnmanagedString<'id>,
    alloc: &BrandedAlloc<'id, A>,
    v: f32,
    lang: GpuLang,
) {
    if v.is_nan() {
        out.push_str(alloc, if lang == GpuLang::Msl { "0.0f" } else { "0.0" });
        return;
    }
    if v.is_infinite() {
        if v.is_sign_negative() {
            out.push_str(alloc, if lang == GpuLang::Msl { "-INFINITY" } else { "-3.40282347e+38" });
        } else {
            out.push_str(alloc, if lang == GpuLang::Msl { "INFINITY" } else { "3.40282347e+38" });
        }
        return;
    }
    if v.is_sign_negative() {
        out.push(alloc, '-');
    }
    let abs_v = v.abs();
    if abs_v == 0.0 {
        out.push_str(alloc, "0.0");
        if lang == GpuLang::Msl {
            out.push(alloc, 'f');
        }
        return;
    }

    let (mant, e10) = shortest_f32_decimal(abs_v);
    let mut digits = ['0'; 10];
    let mut ndigits = 0usize;
    let mut tmp = mant;
    for slot in digits.iter_mut() {
        if tmp == 0 {
            break;
        }
        *slot = char::from(b'0' + u64_low_u8(u64::from(tmp % 10)));
        tmp /= 10;
        ndigits += 1;
    }
    if let Some(d) = digits.get_mut(..ndigits) {
        d.reverse();
    }
    let dslice = digits.get(..ndigits).unwrap_or(&[]);

    // Match Rust's Debug float notation: fixed for -4 <= e10 <= 6, scientific otherwise.
    if (-4..=6).contains(&e10) {
        if e10 < 0 {
            out.push_str(alloc, "0.");
            let zeros = e10.unsigned_abs().saturating_sub(1);
            for _ in 0..zeros {
                out.push(alloc, '0');
            }
            for &ch in dslice {
                out.push(alloc, ch);
            }
        } else {
            let int_digits = u32_to_usize(e10.unsigned_abs() + 1);
            if int_digits >= ndigits {
                for &ch in dslice {
                    out.push(alloc, ch);
                }
                for _ in ndigits..int_digits {
                    out.push(alloc, '0');
                }
                out.push_str(alloc, ".0");
            } else {
                for (i, &ch) in dslice.iter().enumerate() {
                    if i == int_digits {
                        out.push(alloc, '.');
                    }
                    out.push(alloc, ch);
                }
            }
        }
    } else if let Some((&first, rest)) = dslice.split_first() {
        out.push(alloc, first);
        if !rest.is_empty() {
            out.push(alloc, '.');
            for &ch in rest {
                out.push(alloc, ch);
            }
        }
        out.push(alloc, 'e');
        push_i64(out, alloc, i64::from(e10));
    }

    if lang == GpuLang::Msl {
        out.push(alloc, 'f');
    }
}

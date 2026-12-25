//! Compute ABI: numbered storage buffers followed by the global X invocation ID.
const std = @import("std");
const ssa = @import("../../ir/ssa/mod.zig");
const validateFunc = ssa.validateFunc;
pub const msl = @import("msl.zig");
const ptx = @import("ptx.zig");
const web = @import("wgsl_spirv.zig");
pub const validateSpirv = web.validate;
pub const GpuTarget = enum { metal_msl, nvidia_ptx, spirv, wgsl };

/// Device instruction policy. Targets further constrain widths and features.
pub fn verifyGpuSafe(func: *const ssa.Function) !void {
    for (func.insts.items(.op)) |op| switch (op) {
        .const_u64,
        .param,
        .umulh,
        .smulh,
        .add,
        .sub,
        .mul,
        .udiv,
        .sdiv,
        .urem,
        .bit_and,
        .bit_or,
        .bit_xor,
        .shl,
        .lsr,
        .asr,
        .cmp_eq,
        .cmp_ne,
        .cmp_lt,
        .cmp_le,
        .cmp_ult,
        .cmp_ule,
        .select,
        .load8,
        .load32,
        .load64,
        .store8,
        .store32,
        .store64,
        .gep,
        .block,
        .jump,
        .branch,
        .phi,
        .ret,
        .copy,
        .reinterpret,
        .nop,
        .fadd,
        .fsub,
        .fmul,
        .fdiv,
        .fcmp_eq,
        .fcmp_ne,
        .fcmp_lt,
        .fcmp_le,
        .fneg,
        .fsqrt,
        .u64_to_f64,
        .i64_to_f64,
        .f64_to_u64,
        .f64_to_i64,
        .atomic_load,
        .atomic_store,
        .atomic_rmw_add,
        .atomic_rmw_sub,
        .atomic_rmw_xchg,
        .atomic_rmw_and,
        .atomic_rmw_or,
        .atomic_rmw_xor,
        .atomic_cas,
        .atomic_fence,
        => {},
        else => return error.UnsupportedGpuOp,
    };
    const n = func.param_count;
    if (n == 0 or n > ssa.MAX_PARAMS or func.param_types[n - 1] != .u32 or func.ret_type != .void) {
        return error.InvalidGpuSignature;
    }
    for (func.param_types[0 .. n - 1]) |ty| if (ty != .ptr) return error.InvalidGpuSignature;
    if (func.name.len == 0 or !std.ascii.isAlphabetic(func.name[0])) return error.InvalidGpuName;
    for (func.name) |c| if (!std.ascii.isAlphanumeric(c) and c != '_') return error.InvalidGpuName;
}

pub fn validateKernel(a: std.mem.Allocator, func: *const ssa.Function) !void {
    try verifyGpuSafe(func);
    try validateFunc(a, func, null);
    for (0..func.insts.len) |id| {
        const inst = func.insts.get(id);
        if (inst.op == .param and inst.ty != func.param_types[inst.aux]) return error.InvalidGpuSignature;
        if (inst.ty == .ptr) switch (inst.op) {
            .param, .gep, .copy, .phi, .select => {},
            else => return error.UnsupportedGpuOp,
        };
        switch (inst.op) {
            .gep,
            .load8,
            .load32,
            .load64,
            .store8,
            .store32,
            .store64,
            .atomic_load,
            .atomic_store,
            .atomic_rmw_add,
            .atomic_rmw_sub,
            .atomic_rmw_and,
            .atomic_rmw_or,
            .atomic_rmw_xor,
            .atomic_rmw_xchg,
            .atomic_cas,
            => if (inst.lhs >= func.insts.len or func.insts.items(.ty)[inst.lhs] != .ptr) return error.UnsupportedGpuOp,
            else => {},
        }
    }
}

/// Returns allocator-owned source or little-endian SPIR-V bytes.
pub fn emitKernel(a: std.mem.Allocator, func: *const ssa.Function, target: GpuTarget) ![]u8 {
    try validateKernel(a, func);
    return switch (target) {
        .metal_msl => msl.emit(a, func),
        .nvidia_ptx => ptx.emit(a, func),
        .wgsl => web.wgsl(a, func),
        .spirv => web.spirv(a, func),
    };
}

pub const ring_pool = @import("ring_pool.zig");
pub const archive_cache = @import("archive_cache.zig");
pub const tiles = @import("tiles.zig");
pub const fuse = @import("fuse.zig");

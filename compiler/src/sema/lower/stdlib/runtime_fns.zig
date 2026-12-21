const root = @import("../../lower.zig");
const Allocator = root.Allocator;
const ssa = root.ssa;
const typeck = root.typeck;
const runtime_helpers = root.runtime_helpers;
const FnId = root.FnId;
const IrType = root.IrType;
const NONE = root.NONE;
const LoweredModule = root.LoweredModule;

pub fn ensureBoxAllocFn(gpa: Allocator, out: *LoweredModule) !FnId {
    if (out.helpers.get(.box_alloc)) |id| return id;
    const func = try runtime_helpers.emitBoxAlloc(gpa);
    const id = try appendRuntimeHelper(gpa, out, func, func.param_count, func.ret_type);
    out.helpers.set(.box_alloc, id);
    return id;
}

pub fn ensureBoxFreeFn(gpa: Allocator, out: *LoweredModule) !FnId {
    if (out.helpers.get(.box_free)) |id| return id;
    const func = try runtime_helpers.emitBoxFree(gpa);
    const id = try appendRuntimeHelper(gpa, out, func, func.param_count, func.ret_type);
    out.helpers.set(.box_free, id);
    return id;
}

pub fn ensureVecReserveFn(gpa: Allocator, out: *LoweredModule) !FnId {
    if (out.vec_reserve_fn) |id| return id;
    const alloc_id = try ensureBoxAllocFn(gpa, out);
    const free_id = try ensureBoxFreeFn(gpa, out);
    const func = try runtime_helpers.emitVecReserve(gpa, alloc_id, free_id);
    const id = try appendRuntimeHelper(gpa, out, func, 2, .void);
    out.vec_reserve_fn = id;
    return id;
}

pub fn ensureVecPushFn(gpa: Allocator, out: *LoweredModule) !FnId {
    if (out.vec_push_fn) |id| return id;
    const res_id = try ensureVecReserveFn(gpa, out);
    const func = try runtime_helpers.emitVecPush(gpa, res_id);
    const id = try appendRuntimeHelper(gpa, out, func, 2, .void);
    out.vec_push_fn = id;
    return id;
}

pub fn ensureVecExtendFn(gpa: Allocator, out: *LoweredModule) !FnId {
    if (out.vec_extend_fn) |id| return id;
    const res_id = try ensureVecReserveFn(gpa, out);
    const func = try runtime_helpers.emitVecExtend(gpa, res_id);
    const id = try appendRuntimeHelper(gpa, out, func, 3, .void);
    out.vec_extend_fn = id;
    return id;
}

pub fn ensureBytesEqFn(gpa: Allocator, out: *LoweredModule) !FnId {
    if (out.bytes_eq_fn) |id| return id;
    const func = try runtime_helpers.emitBytesEq(gpa);
    const id = try appendRuntimeHelper(gpa, out, func, 4, .u64);
    out.bytes_eq_fn = id;
    return id;
}

pub fn ensureValidateUtf8Fn(gpa: Allocator, out: *LoweredModule) !FnId {
    if (out.validate_utf8_fn) |id| return id;
    const func = try runtime_helpers.emitValidateUtf8(gpa);
    const id = try appendRuntimeHelper(gpa, out, func, 2, .u64);
    out.validate_utf8_fn = id;
    return id;
}

pub fn appendRuntimeHelper(gpa: Allocator, out: *LoweredModule, func: ssa.Function, param_count: u8, ret_ir: IrType) !FnId {
    const fn_id: FnId = @intCast(out.fn_abis.items.len);
    try out.module.functions.append(gpa, func);
    try out.fn_abis.append(gpa, .{
        .item_id = NONE,
        .fn_id = fn_id,
        .has_sret = false,
        .ret_ty = if (ret_ir == .void) typeck.TY_VOID else typeck.TY_BOOL,
        .ssa_param_count = param_count,
        .ssa_ret_type = ret_ir,
    });
    try out.fn_specs.append(gpa, .{
        .kind = .runtime_helper,
        .item_id = NONE,
        .file_id = 0,
        .self_ty = typeck.TY_ERROR,
    });
    return fn_id;
}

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
    return ensure(gpa, out, out.helpers.getPtr(.box_alloc), runtime_helpers.emitBoxAlloc, .{});
}

pub fn ensureBoxFreeFn(gpa: Allocator, out: *LoweredModule) !FnId {
    return ensure(gpa, out, out.helpers.getPtr(.box_free), runtime_helpers.emitBoxFree, .{});
}

pub fn ensureVecReserveFn(gpa: Allocator, out: *LoweredModule) !FnId {
    return ensure(gpa, out, &out.vec_reserve_fn, runtime_helpers.emitVecReserve, .{ ensureBoxAllocFn, ensureBoxFreeFn });
}

pub fn ensureVecPushFn(gpa: Allocator, out: *LoweredModule) !FnId {
    return ensure(gpa, out, &out.vec_push_fn, runtime_helpers.emitVecPush, .{ensureVecReserveFn});
}

pub fn ensureVecExtendFn(gpa: Allocator, out: *LoweredModule) !FnId {
    return ensure(gpa, out, &out.vec_extend_fn, runtime_helpers.emitVecExtend, .{ensureVecReserveFn});
}

pub fn ensureBytesEqFn(gpa: Allocator, out: *LoweredModule) !FnId {
    return ensure(gpa, out, &out.bytes_eq_fn, runtime_helpers.emitBytesEq, .{});
}

pub fn ensureValidateUtf8Fn(gpa: Allocator, out: *LoweredModule) !FnId {
    return ensure(gpa, out, &out.validate_utf8_fn, runtime_helpers.emitValidateUtf8, .{});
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

// Resolve dependencies only on a cache miss. The SSA definition owns its ABI.
fn ensure(gpa: Allocator, out: *LoweredModule, slot: *?FnId, comptime emit: anytype, comptime deps: anytype) !FnId {
    if (slot.*) |id| return id;
    var args: root.std.meta.ArgsTuple(@TypeOf(emit)) = undefined;
    comptime root.std.debug.assert(deps.len + 1 == @typeInfo(@TypeOf(emit)).@"fn".param_types.len);
    args[0] = gpa;
    inline for (deps, 1..) |dep, i| args[i] = try dep(gpa, out);
    const func = try @call(.auto, emit, args);
    const id = try appendRuntimeHelper(gpa, out, func, func.param_count, func.ret_type);
    slot.* = id;
    return id;
}

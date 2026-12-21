const std = @import("std");
const Function = @import("../../ir/ssa/mod.zig").Function;
const types = @import("types.zig");
const emit = @import("emit.zig");
const enc = @import("enc.zig");

/// The fusion pass checked that the GEP scale is one or the access size.
pub fn indexed(
    allocator: std.mem.Allocator,
    code: *std.ArrayListUnmanaged(u32),
    func: *const Function,
    mode: types.CodegenMode,
    locs: []const types.Loc,
    p: u32,
    i: u32,
) types.CodegenError!void {
    if (mode != .native) return error.UnconfinedMemForbiddenInSfi;
    const op = func.insts.items(.op)[i];
    const rhs = func.insts.items(.rhs);
    const shifted = func.insts.items(.aux)[p] != 1;
    const base = try emit.emitLoadFromLoc(allocator, code, func, mode, locs[func.insts.items(.lhs)[p]], types.SCR0);
    const index = try emit.emitLoadFromLoc(allocator, code, func, mode, locs[rhs[p]], types.SCR1);

    // Large spill offsets use SCR2 as address scratch. Load the store
    // value last and reuse SCR0 for spilled load results after addressing.
    const load = op == .load8 or op == .load16 or op == .load32 or op == .load64;
    const rt = if (load) emit.dstRegOr(locs[i], types.SCR0) else try emit.emitLoadFromLocZero(allocator, code, func, mode, locs[rhs[i]], types.SCR2);
    try code.append(allocator, switch (op) {
        .load8 => enc.ldrbReg(rt, base, index),
        .load16 => enc.ldrHRegShift(rt, base, index, shifted),
        .load32 => enc.ldrWRegShift(rt, base, index, shifted),
        .load64 => enc.ldrRegShift(rt, base, index, shifted),
        .store8 => enc.strbReg(rt, base, index),
        .store16 => enc.strHRegShift(rt, base, index, shifted),
        .store32 => enc.strWRegShift(rt, base, index, shifted),
        .store64 => enc.strRegShift(rt, base, index, shifted),
        else => return error.UnsupportedOp,
    });
    if (load and locs[i].tag != .reg) try emit.emitStoreToLoc(allocator, code, locs[i], rt);
}

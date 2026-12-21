const std = @import("std");
const Allocator = std.mem.Allocator;
const ssa = @import("../../ir/ssa.zig");
const types = @import("types.zig");
const enc = @import("enc.zig");
const emit = @import("emit.zig");
const arithmetic = @import("arithmetic.zig");
const Code = std.ArrayListUnmanaged(u32);
const Patches = std.ArrayListUnmanaged(types.BranchPatch);

const Test = struct {
    cond: types.Cond,
    // A register test uses EQ/NE against zero instead of NZCV.
    reg: ?u5 = null,

    fn patch(self: Test, on_true: bool, target: u32, pos: usize) types.BranchPatch {
        const cond = if (on_true) self.cond else self.cond.invert();
        return .{
            .word_idx = @intCast(pos),
            .target_block = target,
            .kind = if (self.reg == null) .b_cond else if (cond == .eq) .cbz else .cbnz,
            .cond = cond,
            .rt = self.reg orelse 0,
        };
    }
};

fn condition(allocator: Allocator, code: *Code, func: *const ssa.Function, locs: []const types.Loc, i: u32, fused: ?u32) types.CodegenError!Test {
    const lhs = func.insts.items(.lhs);
    const c = fused orelse return .{
        .cond = .ne,
        .reg = try emit.emitLoadFromLoc(allocator, code, func, .native, locs[lhs[i]], types.SCR2),
    };
    const op = func.insts.items(.op)[c];
    if (op == .cmp_eq or op == .cmp_ne) {
        const args = [2]types.Loc{ locs[lhs[c]], locs[func.insts.items(.rhs)[c]] };
        for (args, 0..) |arg, k| {
            if (arg.tag == .remat and func.constValueAt(arg.val) == 0) return .{
                .cond = if (op == .cmp_eq) .eq else .ne,
                .reg = try emit.emitLoadFromLoc(allocator, code, func, .native, args[1 - k], types.SCR2),
            };
        }
    }
    return .{ .cond = try arithmetic.flags(allocator, code, func, .native, locs, c) };
}

fn jump(allocator: Allocator, code: *Code, scratch: Allocator, patches: *Patches, target: u32) !void {
    try patches.append(scratch, .{ .word_idx = @intCast(code.items.len), .target_block = target, .kind = .b });
    try code.append(allocator, enc.NOP);
}

pub fn native(allocator: Allocator, code: *Code, scratch: Allocator, patches: *Patches, func: *const ssa.Function, locs: []const types.Loc, i: u32, next: u32, tm: []types.Move, fm: []types.Move, fused: ?u32) types.CodegenError!void {
    const t = func.insts.items(.rhs)[i];
    const f = func.insts.items(.aux)[i];
    const short = func.insts.len <= 16384;
    if (short and t == f and tm.len == 0 and fm.len == 0) {
        if (t != next) try jump(allocator, code, scratch, patches, t);
        return;
    }

    const pred = try condition(allocator, code, func, locs, i, fused);
    if (short and (tm.len == 0 or fm.len == 0)) {
        // Branch directly to a move-free edge. Prefer the other edge
        // for fallthrough when it is physically next.
        const direct_true = tm.len == 0 and (fm.len != 0 or t != next);
        try patches.append(scratch, pred.patch(direct_true, if (direct_true) t else f, code.items.len));
        try code.append(allocator, enc.NOP);
        try emit.emitParallelMoves(allocator, code, func, .native, if (direct_true) fm else tm);
        const rest = if (direct_true) f else t;
        if (rest != next) try jump(allocator, code, scratch, patches, rest);
        return;
    }

    // Both edges need local moves or the targets may require full-range B.
    const skip = code.items.len;
    try code.append(allocator, enc.NOP);
    try emit.emitParallelMoves(allocator, code, func, .native, tm);
    try jump(allocator, code, scratch, patches, t);
    const delta = std.math.cast(i19, code.items.len - skip) orelse return error.BranchOutOfRange;
    code.items[skip] = if (pred.reg) |r|
        (if (pred.cond == .ne) enc.cbz(r, delta) else enc.cbnz(r, delta))
    else
        enc.bCond(pred.cond.invert(), delta);
    try emit.emitParallelMoves(allocator, code, func, .native, fm);
    if (!short or f != next) try jump(allocator, code, scratch, patches, f);
}

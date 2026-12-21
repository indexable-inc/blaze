const std = @import("std");
const Allocator = std.mem.Allocator;
const ssa = @import("../../ir/ssa.zig");
const Function = ssa.Function;
const NONE = ssa.NONE;
const types = @import("types.zig");

const Arm = @import("../regalloc.zig").For(struct {
    pub const CodegenMode = types.CodegenMode;
    pub const CodegenError = types.CodegenError;
    pub const MAX_PARAMS = ssa.MAX_PARAMS;
    pub const ABI_GPR = 0x3ffff;
    pub const ABI_FPR = 0xffff00ff;
    pub const LINK_REGISTER = true;
    pub const REMAT_CONSTANTS = true;
    pub const NATIVE_CALLER_REGS = CALLER_REGS ++ ARG_REGS;
    pub const MAX_FRAME = std.math.maxInt(u24);
    pub fn guardedFrame(mode: types.CodegenMode) bool {
        return mode == .sc_sfi_guard4g;
    }
    pub fn validAlignment(_: u32) bool {
        return true;
    }

    pub const MAX_REGS = 32;
    pub const CALLER_REGS: []const u5 = &.{ 9, 10, 11, 12, 13, 14, 15 };
    pub const ARG_REGS: []const u5 = &.{ 0, 1, 2, 3, 4, 5, 6, 7 };
    pub const CALLEE_REGS_NATIVE: []const u5 = &.{ 19, 20, 21, 22, 23, 24, 25, 26, 27, 28 };
    pub const CALLEE_REGS_SFI: []const u5 = &.{ 19, 20, 21, 22 };
});

pub const allocate = Arm.allocate;
pub const Allocation = Arm.Allocation;
pub const Clobbers = Arm.Clobbers;

/// Promote private 16-byte slots only when every address use is a vector
/// operand. Cross-block slots keep a dedicated register across backedges.
/// Block-local slots can reuse a register after their last read.
pub fn vectorSlots(scratch: std.mem.Allocator, func: *const Function, counts: []const u32) ![]const u5 {
    const ops = func.insts.items(.op);
    const aux = func.insts.items(.aux);
    const Slot = struct { uses: u32 = 0, first: u32 = NONE, last: u32 = 0, block: u32 = NONE, global: bool = false, defined: bool = false };
    var slots: []Slot = &.{};
    for (func.blocks.items) |block| {
        var i = block.inst_start;
        while (i < block.inst_end) : (i += 1) {
            if (ops[i] != .syscall) continue;
            const op = ssa.Neon.decode(aux[i]) orelse return &.{};
            if (slots.len == 0) {
                slots = try scratch.alloc(Slot, ops.len);
                @memset(slots, .{});
            }
            const args = func.callArgsOf(i);
            for (args, 0..) |v, j| {
                if (ops[v] != .stack_alloc or func.insts.items(.lhs)[v] != 16) continue;
                const output = op.vectorResult() and j + 1 == args.len;
                if (!output and (if (j == 0) op == .splat else !op.binary())) continue;
                const slot = &slots[v];
                if (slot.uses == 0) {
                    slot.first = i;
                    slot.block = block.inst_start;
                    slot.defined = output;
                }
                slot.global = slot.global or slot.block != block.inst_start;
                slot.uses += 1;
                slot.last = i;
            }
        }
    }
    if (slots.len == 0) return &.{};
    const regs = try scratch.alloc(u5, ops.len);
    @memset(regs, 0);
    var end: [16]u32 = @splat(0);
    for ([_]bool{ true, false }) |global| {
        for (slots, 0..) |s, v| {
            if (!s.defined or s.global != global or counts[v] != s.uses) continue;
            for (&end, 0..) |*until, r| {
                if (until.* >= s.first) continue;
                regs[v] = @intCast(16 + r);
                until.* = if (global) NONE else s.last;
                break;
            }
        }
    }
    return regs;
}

const std = @import("std");
const ssa = @import("../../ir/ssa/mod.zig");
const types = @import("types.zig");

fn arm(comptime guest: bool) type {
    return @import("../regalloc.zig").For(struct {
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
        pub const CALLEE_REGS_NATIVE: []const u5 = if (guest) &.{19} else &.{ 19, 20, 21, 22, 23, 24, 25, 26, 27, 28 };
        pub const CALLEE_REGS_SFI: []const u5 = &.{ 19, 20, 21, 22 };
    });
}
const Arm = arm(false);

pub fn allocateGuest(scratch: std.mem.Allocator, func: *const ssa.Function, masks: ?[]const u32) types.CodegenError!Allocation {
    const allocated = try arm(true).allocate(scratch, func, .native, masks);
    var result: Allocation = undefined;
    inline for (@typeInfo(Allocation).@"struct".field_names) |field| @field(result, field) = @field(allocated, field);
    return result;
}

pub const allocate = Arm.allocate;
pub const referenceAllocate = Arm.referenceAllocate;
pub const tryForward = Arm.tryForward;
pub const Allocation = Arm.Allocation;
pub const Clobbers = Arm.Clobbers;
pub const vectorSlots = @import("../regalloc.zig").neonSlots;

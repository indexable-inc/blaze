const std = @import("std");
const ssa = @import("../../ir/ssa/mod.zig");
const types = @import("types.zig");

const Arm = @import("../regalloc.zig").For(struct {
    pub const CodegenMode = types.CodegenMode;
    pub const CodegenError = types.CodegenError;
    pub const MAX_PARAMS = ssa.MAX_PARAMS;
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

    /// The system's code behind the address of a thread-local returns in x0 and keeps x1 to x15.
    pub const THREAD_LOST: ?u16 = 1;
    pub const MAX_REGS = 32;
    pub const CALLER_REGS: []const u5 = &.{ 9, 10, 11, 12, 13, 14, 15 };
    pub const ARG_REGS: []const u5 = ssa.convention.of(.aapcs64).gp;
    pub const CALLEE_REGS_NATIVE: []const u5 = &.{ 19, 20, 21, 22, 23, 24, 25, 26, 27, 28 };
    pub const CALLEE_REGS_SFI: []const u5 = &.{ 19, 20, 21, 22 };
    comptime {
        const saved = ssa.convention.set(CALLEE_REGS_NATIVE);
        if (saved & ssa.convention.of(.aapcs64).clobbers.gp != 0 or ssa.convention.set(CALLER_REGS) & ~ssa.convention.of(.aapcs64).clobbers.gp != 0) @compileError("allocator register sets disagree with the calling convention");
    }
});

/// What a thread-local's address may change apart from its result: the link register, and the two that
/// belong to linkers. The vectors from q16 up go too, but only a function without calls keeps values there.
pub const thread_lost: u32 = 1 << 16 | 1 << 17 | 1 << 30;

pub const allocate = Arm.allocate;
pub const referenceAllocate = Arm.referenceAllocate;
pub const tryForward = Arm.tryForward;
pub const Allocation = Arm.Allocation;
pub const Clobbers = Arm.Clobbers;
pub const vectorSlots = @import("../regalloc.zig").neonSlots;

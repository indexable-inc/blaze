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

pub const referenceAllocate = Arm.allocate;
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

pub fn allocate(scratch: Allocator, func: *const Function, mode: types.CodegenMode, masks: []const Clobbers) types.CodegenError!Allocation {
    if (mode == .native) {
        if (try tryForward(scratch, func, masks)) |a| return a;
    }
    return Arm.allocate(scratch, func, mode, masks);
}

const Loc = @import("../common.zig").Loc;
const Uses = struct {
    counts: []u32,
    users: []u32,
    ends: []u32,

    inline fn record(self: Uses, v: u32, pos: u32) bool {
        if (v == NONE) return true;
        if (v >= pos) return false;
        self.counts[v] += 1;
        self.users[v] = pos;
        self.ends[v] = @max(self.ends[v], pos);
        return true;
    }
};

/// In forward block order, every intervening predecessor exit lies
/// between definition and use. No live-in propagation can extend an
/// interval. Phi inputs are consumed at predecessor exits.
pub fn tryForward(scratch: Allocator, func: *const Function, masks: []const Clobbers) !?Allocation {
    const n = func.insts.len;
    if (n == 0 or n > 256 or func.param_count > ssa.MAX_PARAMS) return null;
    var next: usize = 0;
    for (func.blocks.items, 0..) |block, b| {
        if (block.inst_start != next) return null;
        next = block.inst_end;
        for (func.predsOf(@intCast(b))) |pred| if (pred >= b) return null;
    }
    if (next != n) return null;
    const ops = func.insts.items(.op);
    const lhs = func.insts.items(.lhs);
    const rhs = func.insts.items(.rhs);
    const aux = func.insts.items(.aux);
    const words = try scratch.alloc(u32, 4 * n);
    const expire = words[0..n];
    const uses = Uses{ .counts = words[n .. 2 * n], .users = words[2 * n .. 3 * n], .ends = words[3 * n ..] };
    @memset(words[0 .. 2 * n], 0);
    @memset(uses.users, NONE);
    const alignUp = @import("../common.zig").alignUp;
    var local_bytes: u32 = 0;
    var calls: [8]struct { pos: u32, killed: u32 } = undefined;
    var count: usize = 0;
    var last_param: u32 = 0;
    for (ops, 0..) |op, idx| {
        const i: u32 = @intCast(idx);
        uses.ends[i] = if (op.producesValue()) i else 0;
        switch (op) {
            .stack_alloc => {
                if (lhs[i] > 65535 or rhs[i] > 65535) return null;
                local_bytes = alignUp(local_bytes, @max(8, rhs[i])) + @max(8, lhs[i]);
                if (local_bytes > 65535) return null;
            },
            .phi => for (func.phiArgsOf(i)) |inc| {
                const end = func.blocks.items[inc.block].inst_end - 1;
                if (end >= i or inc.value >= end or !uses.record(inc.value, end)) return null;
                uses.users[inc.value] = i;
            },
            .call, .call_indirect => {
                const args = func.callArgsOf(i);
                if (count == calls.len or args.len > 8) return null;
                if (op == .call_indirect and !uses.record(aux[i], i)) return null;
                for (args) |arg| if (!uses.record(arg, i)) return null;
                const clobber = if (op == .call and aux[i] < masks.len) masks[aux[i]].gpr else Clobbers.abi.gpr;
                const killed = clobber | ((@as(u32, 1) << @intCast(args.len)) - 1);
                calls[count] = .{ .pos = i, .killed = ((killed >> 9) & 127) | ((killed & 255) << 7) };
                count += 1;
            },
            .param => {
                if (i != last_param + 1) return null;
                last_param = i;
            },
            .block, .jump, .nop, .const_u64, .fn_ptr, .str_ptr, .global_addr, .extern_addr, .atomic_fence => {},
            .atomic_load, .load8, .load32, .load64, .sfi_load8, .sfi_load64, .fneg, .fsqrt, .u64_to_f64, .i64_to_f64, .f64_to_u64, .f64_to_i64, .branch, .ret, .copy => if (!uses.record(lhs[i], i)) return null,
            .select => if (!uses.record(lhs[i], i) or !uses.record(rhs[i], i) or !uses.record(aux[i], i)) return null,
            else => {
                if (!op.isBinary() and switch (op) {
                    .store8, .store32, .store64, .gep, .sfi_store8, .sfi_store64, .atomic_store => false,
                    else => true,
                }) return null;
                if (!uses.record(lhs[i], i) or !uses.record(rhs[i], i)) return null;
            },
        }
    }

    const locs = try scratch.alloc(Loc, n);
    // Low bits follow native preference order x9..15 then x0..7.
    // High bits denote x19..28 directly. Calls only kill low bits.
    const callee: u32 = 0x3ff << 19;
    var free: u32 = callee | 0x7fff;
    var saved: u32 = 0;
    var cursor: usize = 0;
    var local: u32 = 0;
    for (ops, 0..) |op, i| {
        if (cursor < count and calls[cursor].pos == i) cursor += 1;
        if (op == .const_u64) {
            locs[i] = .{ .tag = .remat, .val = @intCast(i) };
        } else if (op == .stack_alloc) {
            local = alignUp(local, @max(8, rhs[i]));
            locs[i] = .{ .tag = .stack_obj, .val = local };
            local += @max(8, lhs[i]);
        } else if (op.producesValue()) {
            var available = free;
            for (calls[cursor..count]) |call| {
                if (call.pos >= uses.ends[i]) break;
                available &= ~call.killed;
            }
            if (available == 0) return null;
            // All loop depths are zero, so prefer the first free incoming.
            if (op == .phi) for (func.phiArgsOf(i)) |inc| {
                const loc = locs[inc.value];
                if (loc.tag != .reg) continue;
                const partner = @as(u32, 1) << @intCast(if (loc.val >= 19) loc.val else (loc.val + 7) & 15);
                if (available & partner != 0) {
                    available = partner;
                    break;
                }
            };
            const bit = available & (0 -% available);
            free ^= bit;
            saved |= bit & callee;
            const r = @ctz(bit);
            locs[i] = .{ .tag = .reg, .val = if (r >= 19) r else (r + 9) & 15 };
            // Prologue parameters are simultaneous. Otherwise a register
            // becomes free only after its final reader gets a destination.
            expire[@max(last_param, uses.ends[i])] |= bit;
        } else locs[i] = .{};
        free |= expire[i];
    }
    const lr: u32 = if (count != 0) 16 else 0;
    const base = lr + alignUp(@as(u32, @popCount(saved)) * 8, 16);
    var regs: [12]u5 = undefined;
    var len: usize = 0;
    while (saved != 0) : (saved &= saved - 1) {
        regs[len] = @intCast(@ctz(saved));
        len += 1;
    }
    if (base != 0 and local != 0) for (locs) |*loc| {
        if (loc.tag == .stack_obj) loc.val += base;
    };
    return .{
        .locs = locs,
        .use_count = uses.counts,
        .single_user = uses.users,
        .iv_end = uses.ends,
        .saved_callee = regs,
        .saved_callee_len = len,
        .has_calls = count != 0,
        .outgoing_bytes = 0,
        .locals_base = base,
        .spills_base = base + alignUp(local, 8),
        .frame_size = base + alignUp(local, 16),
        .lr_save_bytes = lr,
    };
}

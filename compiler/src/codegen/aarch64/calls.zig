//! Lower operations with fixed argument registers. All register arguments,
//! including indirect targets, participate in one parallel move.
const std = @import("std");
const Allocator = std.mem.Allocator;
const ssa = @import("../../ir/ssa/mod.zig");
const Function = ssa.Function;
const ValueId = ssa.ValueId;
const types = @import("types.zig");
const common = @import("../common.zig");
const CodegenMode = types.CodegenMode;
const CodegenError = types.CodegenError;
const SP = types.SP;
const XZR = types.XZR;
const SCR0 = types.SCR0;
const SCR1 = types.SCR1;
const CallPatch = types.CallPatch;
const Move = types.Move;
const emit = @import("emit.zig");
const dstRegOr = emit.dstRegOr;
const emitFuelCheck = emit.emitFuelCheck;
const emitImm64 = emit.emitImm64;
const emitLoadFromLoc = emit.emitLoadFromLoc;
const emitStoreToLoc = emit.emitStoreToLoc;
const emitParallelMoves = emit.emitParallelMoves;
const emitMemchr = emit.emitMemchr;
const enc = @import("enc.zig");
const vector_registers = @import("vector_registers.zig");
const frame = @import("frame.zig");
const regalloc = @import("regalloc.zig");
const ArrayListUnmanaged = std.ArrayListUnmanaged;
const math = std.math;

const Calls = @This();
allocator: Allocator,
code: *ArrayListUnmanaged(u32),
func: *const Function,
ref_sites: common.RefSites,
mode: CodegenMode,
locs: []const types.Loc,
/// Calls with a landing pad, for the caller's unwind tables.
landings: *ArrayListUnmanaged(types.Landing),
landing_allocator: Allocator,

// SSA uses GPR homes for the raw bits. SIMD registers are live only
// between this boundary and the actual call or return.
pub const Cursor = struct {
    // Both ARM rows use the same registers. Their differences are settled before SSA.
    const row = ssa.convention.of(.aapcs64);
    comptime {
        const apple = ssa.convention.of(.apple_arm64);
        if (!std.mem.eql(u5, row.gp, apple.gp) or
            !std.mem.eql(u5, row.fp, apple.fp) or
            row.indirect.register != apple.indirect.register)
        {
            @compileError("the ARM conventions differ in registers");
        }
        for (row.gp, 0..) |r, i| {
            if (r != i or row.fp[i] != i) @compileError("ARM argument registers are not x0.. and v0..");
        }
    }
    gp: u5 = 0,
    fp: u5 = 0,
    stack: u32 = 0,

    /// `high` is the upper half of the vector register that the argument before it took.
    pub const Slot = union(enum) { gp: u5, fp: u5, high: u5, stack: u32 };

    pub fn next(self: *Cursor, ty: ssa.IrType) Slot {
        if (ty == .arm_result) return .{ .gp = row.indirect.register };
        if (ty == .quad_hi) return .{ .high = self.fp - 1 };
        if (ty.isFloat() or ty == .quad_lo) {
            if (self.fp < row.fp.len) {
                defer self.fp += 1;
                return .{ .fp = self.fp };
            }
        } else if (self.gp < row.gp.len) {
            defer self.gp += 1;
            return .{ .gp = self.gp };
        }
        defer self.stack += 8;
        return .{ .stack = self.stack };
    }
};

fn arguments(self: Calls, args: []const ValueId, indirect: ?ValueId) CodegenError!void {
    return self.argumentsWithResult(args, indirect, null);
}

fn argumentsWithResult(self: Calls, args: []const ValueId, indirect: ?ValueId, sret: ?ValueId) CodegenError!void {
    var moves: [10]Move = undefined;
    for (args, 0..) |arg, index| {
        moves[index] = .{ .dst = .{ .tag = .reg, .val = @intCast(index) }, .src = self.locs[arg] };
    }
    var count = args.len;
    if (sret) |v| {
        moves[count] = .{ .dst = .{ .tag = .reg, .val = Cursor.row.indirect.register }, .src = self.locs[v] };
        count += 1;
    }
    if (indirect) |target| {
        moves[count] = .{ .dst = .{ .tag = .reg, .val = SCR1 }, .src = self.locs[target] };
        count += 1;
    }
    try emitParallelMoves(self.allocator, self.code, self.func, self.mode, moves[0..count]);
}

fn result(self: Calls, i: ValueId, reg: u5) CodegenError!void {
    const dst = self.locs[i];
    if (dst.tag != .none) try emitStoreToLoc(self.allocator, self.code, dst, reg);
}

pub const Target = union(enum) { direct: u32, indirect: ValueId };

pub fn call(
    self: Calls,
    i: ValueId,
    target: Target,
    allocation: *const regalloc.Allocation,
    scratch: Allocator,
    fuel_trap_patches: *ArrayListUnmanaged(u32),
    patch_allocator: Allocator,
    call_patches: *ArrayListUnmanaged(CallPatch),
) CodegenError!void {
    if (target == .indirect and self.mode.isSfi()) return error.UnsupportedOp;
    const all = self.func.callArgsOf(i);
    const pair = self.func.insts.items(.ty)[i].isPair();
    // `become`: the frame is undone, and the callee returns to this function's caller. What would lie in the frame,
    // an argument on the stack or a result in memory, refuses instead.
    const tail = self.func.tailCall(i);
    if (tail and
        (self.mode.isSfi() or
            pair or
            target == .indirect and self.func.insts.items(.ty)[target.indirect] == .variadic_ptr))
    {
        return error.TailCallLost;
    }
    if (pair and (self.mode.isSfi() or all.len == 0 or !self.func.pairSlot(all[0], self.func.insts.items(.ty)[i]))) {
        return error.UnsupportedOp;
    }
    const args = all[@intFromBool(pair)..];
    if (self.mode.isSfi()) {
        // Charge x27 fuel proportional to stack frame size (1 unit per 16 bytes)
        // so recursive calls cannot exhaust the stack before fuel runs out.
        const call_fuel: u12 = @intCast(@max(@as(u32, 1), @min(@as(u32, 4095), allocation.frame_size >> 4)));
        try emitFuelCheck(self.allocator, self.code, scratch, fuel_trap_patches, call_fuel);
    }
    // Store overflow arguments before shuffling registers. These slots are
    // disjoint from all sources and this keeps x17 free for indirect calls.
    if (args.len > ssa.MAX_PARAMS) return error.TooManyCallArgs;
    var gp: [8]ValueId = undefined;
    var sret: ?ValueId = null;
    var cursor: Cursor = .{};
    const tys = self.func.insts.items(.ty);
    for (args) |arg| {
        const ty = if (self.mode.isSfi()) .u64 else tys[arg];
        const slot = cursor.next(ty);
        // A 128-bit float takes both halves of a vector register, which the check of a tail call does not follow.
        if (tail and (slot == .stack or slot == .high or ty == .quad_lo)) return error.TailCallLost;
        switch (slot) {
            .gp => |r| {
                if (r == Cursor.row.indirect.register) {
                    if (sret != null) return error.UnsupportedOp;
                    sret = arg;
                } else gp[r] = arg;
            },
            .fp => |r| {
                const src = try emitLoadFromLoc(self.allocator, self.code, self.func, self.mode, self.locs[arg], SCR0);
                try self.code.append(self.allocator, enc.precision(enc.fmovGprToD(r, src), ty == .f32));
            },
            .high => |r| {
                const src = try emitLoadFromLoc(self.allocator, self.code, self.func, self.mode, self.locs[arg], SCR0);
                try self.code.append(self.allocator, enc.fmovGprToHigh(r, src));
            },
            .stack => |offset| {
                const src = try emitLoadFromLoc(self.allocator, self.code, self.func, self.mode, self.locs[arg], SCR0);
                try self.code.append(self.allocator, enc.str64Imm(src, SP, @intCast(offset / 8)));
            },
        }
    }
    if (tail and sret != null) return error.TailCallLost;
    try self.argumentsWithResult(gp[0..cursor.gp], switch (target) {
        .direct => null,
        .indirect => |v| v,
    }, sret);
    if (tail) {
        // The undoing writes neither the argument registers nor x17. A B in the place of the call stays a B when
        // the call is linked.
        try frame.undo(self.allocator, self.code, self.mode, allocation);
        switch (target) {
            .indirect => try self.code.append(self.allocator, enc.br(SCR1)),
            .direct => |callee| {
                try call_patches.append(patch_allocator, .{
                    .word_idx = @intCast(self.code.items.len),
                    .callee = callee,
                    .site = self.ref_sites.at(self.func, i),
                });
                try self.code.append(self.allocator, enc.b(1));
            },
        }
        return;
    }
    switch (target) {
        .indirect => try self.code.append(self.allocator, enc.blr(SCR1)),
        .direct => |callee| {
            const patch_idx: u32 = @intCast(self.code.items.len);
            try self.code.append(self.allocator, enc.NOP);
            try call_patches.append(patch_allocator, .{
                .word_idx = patch_idx,
                .callee = callee,
                .site = self.ref_sites.at(self.func, i),
            });
        },
    }
    if (self.func.unwinds(i)) {
        try self.landings.append(self.landing_allocator, .of(self.func, i, @intCast(self.code.items.len)));
    }
    if (pair) {
        if (tys[i].parts() != 2) {
            const slot = self.locs[all[0]];
            if (slot.tag != .stack_obj) return error.UnsupportedOp;
            for (0..tys[i].parts()) |k| {
                try self.code.append(self.allocator, enc.fmovDToGpr(0, @intCast(k)));
                try emit.emitStoreMem(self.allocator, self.code, .store64, 0, SP, slot.val + 8 * @as(u32, @intCast(k)));
            }
            return;
        }
        if (tys[i] == .pair_ff) {
            try self.code.append(self.allocator, enc.fmovDToGpr(0, 0));
            try self.code.append(self.allocator, enc.fmovDToGpr(1, 1));
        } else if (tys[i] == .pair_quad) {
            try self.code.append(self.allocator, enc.fmovDToGpr(0, 0));
            try self.code.append(self.allocator, enc.fmovHighToGpr(1, 0));
        } else if (tys[i] != .pair64) return error.UnsupportedOp;
        const slot = self.locs[all[0]];
        if (slot.tag != .stack_obj) return error.UnsupportedOp;
        try emit.emitStoreMem(self.allocator, self.code, .store64, 0, SP, slot.val);
        return emit.emitStoreMem(self.allocator, self.code, .store64, 1, SP, slot.val + 8);
    }
    if (self.mode == .native and tys[i].isFloat()) {
        if (self.locs[i].tag == .none) return;
        const dst = dstRegOr(self.locs[i], SCR0);
        try self.code.append(self.allocator, enc.precision(enc.fmovDToGpr(dst, 0), tys[i] == .f32));
        return self.result(i, dst);
    }
    try self.result(i, 0);
}

pub fn memchr(self: Calls, i: ValueId) CodegenError!void {
    if (self.mode.isSfi()) return error.UnconfinedMemForbiddenInSfi;
    try self.arguments(
        &.{ self.func.insts.items(.lhs)[i], self.func.insts.items(.rhs)[i], self.func.insts.items(.aux)[i] },
        null,
    );
    try emitMemchr(self.allocator, self.code);
    try self.result(i, 3);
}

pub const Atomic = enum { add, sub, xchg, @"and", @"or", xor, cas };

pub fn atomic(self: Calls, i: ValueId, op: Atomic) CodegenError!void {
    if (self.mode.isSfi()) return error.UnconfinedMemForbiddenInSfi;
    // x0 address, x1 operand/expected, x2 replacement, x3 old value, w4 status.
    const cas = op == .cas;
    const ty = self.func.insts.items(.ty)[i];

    const args = [_]ValueId{
        self.func.insts.items(.lhs)[i],
        self.func.insts.items(.rhs)[i],
        self.func.insts.items(.aux)[i],
    };
    try self.arguments(args[0..if (cas) @as(usize, 3) else 2], null);
    if (cas and ty == .u8) {
        try self.code.append(self.allocator, enc.andImm(1, 1, comptime enc.LogicalImm64.lowMask(0xff).?));
    }
    if (cas and ty == .u16) {
        try self.code.append(self.allocator, enc.andImm(1, 1, comptime enc.LogicalImm64.lowMask(0xffff).?));
    }
    const retry = self.code.items.len;
    const width = ty.atomicWidth() orelse return error.UnsupportedOp;
    try self.code.append(self.allocator, enc.ldaxr(width, 3, 0));
    try self.code.append(self.allocator, switch (op) {
        .cas => if (ty == .u64) enc.cmpReg(3, 1) else enc.cmpWReg(3, 1),
        .add => enc.addReg(2, 3, 1),
        .sub => enc.subReg(2, 3, 1),
        .@"and" => enc.andReg(2, 3, 1),
        .@"or" => enc.orrReg(2, 3, 1),
        .xor => enc.eorReg(2, 3, 1),
        .xchg => enc.movReg(2, 1),
    });
    const mismatch = self.code.items.len;
    if (cas) try self.code.append(self.allocator, 0);
    try self.code.append(self.allocator, enc.stlxr(width, 4, 2, 0));
    try self.code.append(self.allocator, enc.cbnzW(4, -@as(i19, @intCast(self.code.items.len - retry))));
    if (cas) {
        try self.code.append(self.allocator, enc.b(2));
        self.code.items[mismatch] = enc.bCond(.ne, @intCast(self.code.items.len - mismatch));
        try self.code.append(self.allocator, enc.clrex());
    }

    try self.result(i, 3);
}

pub fn syscall(self: Calls, i: ValueId, syscall_target: CodegenMode) CodegenError!void {
    const number = self.func.insts.items(.aux)[i];
    const dst = self.locs[i];
    if (number == ssa.SMULH) {
        const args = self.func.callArgsOf(i);
        if (args.len != 2) return error.UnsupportedOp;
        const x = try emitLoadFromLoc(self.allocator, self.code, self.func, self.mode, self.locs[args[0]], SCR0);
        const y = try emitLoadFromLoc(self.allocator, self.code, self.func, self.mode, self.locs[args[1]], SCR1);
        const rd = dstRegOr(dst, SCR0);
        try self.code.append(self.allocator, enc.smulhReg(rd, x, y));
        try emitStoreToLoc(self.allocator, self.code, dst, rd);
        return;
    }
    if (ssa.Neon.decode(number) != null) return error.UnconfinedMemForbiddenInSfi;
    if (self.mode.isSfi()) return error.SyscallForbiddenInSfi;

    const args = self.func.callArgsOf(i);
    if (args.len > 6) return error.TooManyCallArgs;

    try self.arguments(args, null);
    if (syscall_target == .linux) {
        // The runtime helpers express traps in Darwin's numbering. Linux
        // takes the number in x8 and returns negative errors directly in x0.
        const runtime = @import("../runtime.zig");
        const linux: std.os.linux.syscalls.Arm64 = switch (number) {
            runtime.DARWIN_SYS_MMAP => blk: {
                // The only mapping primitive in the guest runtime is
                // anonymous private memory. Linux MAP_ANONYMOUS is 0x20.
                if (args.len != 6 or
                    self.func.insts.items(.op)[args[3]] != .const_u64 or
                    self.func.constValueAt(args[3]) != runtime.MAP_PRIVATE_ANON)
                {
                    return error.UnsupportedDarwinSyscall;
                }
                try emitImm64(self.allocator, self.code, 3, 0x22, self.mode);
                break :blk .mmap;
            },
            runtime.DARWIN_SYS_MUNMAP => .munmap,
            runtime.DARWIN_SYS_EXIT => .exit_group,
            runtime.DARWIN_SYS_WRITE => .write,
            runtime.DARWIN_SYS_READ => .read,
            runtime.DARWIN_SYS_CLOSE => .close,
            @as(u32, @bitCast(@as(i32, -60))) => .sched_yield,
            else => return error.UnsupportedDarwinSyscall,
        };
        try emitImm64(self.allocator, self.code, 8, @backingInt(linux), self.mode);
        try self.code.append(self.allocator, enc.svc(0));
        return self.result(i, 0);
    }
    // Darwin uses negative trap numbers for Mach and positive
    // syscall numbers for BSD. SSA stores the low 32 bits.
    const trap: i32 = @bitCast(number);
    try emitImm64(self.allocator, self.code, 16, @bitCast(@as(i64, trap)), self.mode);
    try self.code.append(self.allocator, enc.svc(0x80));
    if (trap < 0) {
        // Mach returns its result directly, without BSD carry.

        return self.result(i, 0);
    }
    // Darwin returns positive errno with carry set.
    // fork marks the child in x1. pipe returns a pair in
    // x0/x1, packed low/high for the scalar SSA syscall ABI.
    // These instructions preserve NZCV for errno handling.
    if (number == 2 or number == 42) {
        try self.code.append(self.allocator, enc.bCond(.cs, 3));
        if (number == 2) {
            try self.code.append(self.allocator, enc.cbz(1, 2));
            try self.code.append(self.allocator, enc.movReg(0, XZR));
        } else {
            try self.code.append(self.allocator, enc.lslImm(1, 1, 32));
            try self.code.append(self.allocator, enc.orrReg(0, 0, 1));
        }
    }
    try self.code.append(self.allocator, enc.bCond(.cc, 2));
    try self.code.append(self.allocator, enc.subReg(0, XZR, 0));

    try self.result(i, 0);
}

/// An instruction on words. The one on vectors became an operation of `vector`.
pub fn encoded(self: Calls, i: ValueId) CodegenError!void {
    if (self.mode.isSfi()) return error.UnsupportedOp;
    const x = self.func.insts.get(i);
    const word: ssa.Encoded = @bitCast(x.aux);
    const args = self.func.callArgsOf(i);
    if (x.ty.isVector() or word.onto or args.len > 2) return error.UnsupportedOp;
    var sources: [2]u5 = undefined;
    // For operands that are in memory.
    const spare: [2]u5 = .{ SCR0, SCR1 };
    for (args, sources[0..args.len], spare[0..args.len]) |v, *r, free| {
        r.* = try emitLoadFromLoc(self.allocator, self.code, self.func, self.mode, self.locs[v], free);
    }
    const dst = self.locs[i];
    const rd = dstRegOr(dst, SCR0);
    try self.code.append(self.allocator, word.with(rd, sources[0..args.len]));
    try emitStoreToLoc(self.allocator, self.code, dst, rd);
}

/// The address of the 16 bytes `at` times 16 behind `v`. A home on the stack takes no instruction for it.
fn home(self: Calls, v: ValueId, at: u12) CodegenError!struct { base: u5, at: u12 } {
    const loc = self.locs[v];
    if (loc.tag == .stack_obj and loc.val % 16 == 0) {
        if (math.cast(u12, loc.val / 16 + at)) |all| return .{ .base = types.SP, .at = all };
    }
    return .{ .base = try emitLoadFromLoc(self.allocator, self.code, self.func, self.mode, loc, SCR0), .at = at };
}

pub fn vector(self: Calls, i: ValueId, inst_mir: @import("../mfunc.zig").Inst) CodegenError!void {
    const plan = inst_mir.vector;
    const neon = plan.op;
    const dst = self.locs[i];
    if (self.mode.isSfi()) return error.UnconfinedMemForbiddenInSfi;
    if (ssa.VectorOp.isWideAny(self.func.insts.items(.aux)[i])) return error.UnsupportedOp;
    const args = self.func.callArgsOf(i);
    if (neon == .cas128) {
        if (args.len != 2) return error.UnsupportedOp;
        if (self.mode.isSfi()) return error.UnconfinedMemForbiddenInSfi;
        // x0 words, x1 address, x2:x3 expected, x4:x5 new, x6:x7 old. Storing the old value back on
        // a mismatch is what makes the pair one read before Armv8.4.
        try self.arguments(args, null);
        return self.code.appendSlice(self.allocator, &.{
            enc.ldp64(2, 3, 0, 0),
            enc.ldp64(4, 5, 0, 2),
            enc.ldaxp(6, 7, 1),
            enc.cmpReg(6, 2),
            enc.ccmpReg(7, 3, .eq, 0),
            enc.csel(9, 4, 6, .eq),
            enc.csel(10, 5, 7, .eq),
            enc.stlxp(8, 9, 10, 1),
            enc.cbnzW(8, -6),
            enc.stp64(6, 7, 0, 0),
        });
    }
    const count = neon.arity();
    if (args.len != count) return error.UnsupportedOp;
    const out_reg = plan.dst;
    const load_acc = neon.updates() and out_reg == 0;
    const hands = vector_registers.hands(neon, .{ plan.lhs, plan.rhs, plan.third }, out_reg);
    const inputs = hands.inputs;
    if (neon == .vwords) {
        // FMOV clears the high half, so the other word can only come after it.
        const low = try emitLoadFromLoc(self.allocator, self.code, self.func, self.mode, self.locs[args[0]], SCR0);
        const high = try emitLoadFromLoc(self.allocator, self.code, self.func, self.mode, self.locs[args[1]], SCR1);
        try self.code.append(self.allocator, 0x9e670000 | (@as(u32, low) << 5) | out_reg);
        try self.code.append(self.allocator, 0x4e181c00 | (@as(u32, high) << 5) | out_reg);
        if (out_reg != 0) return;
        const out = try self.home(args[2], 0);
        return self.code.append(self.allocator, enc.strQ(0, out.base, out.at));
    }
    if (neon == .vword0 or neon == .vword1) {
        const high = neon == .vword1;
        const rd = dstRegOr(dst, SCR0);
        if (plan.lhs != 0) {
            const from: u32 = if (high) 0x4e183c00 else 0x9e660000;
            try self.code.append(self.allocator, from | (@as(u32, plan.lhs) << 5) | rd);
        } else {
            const addr_v = if (inst_mir.lhs != .zero) inst_mir.lhs.id() else args[0];
            const base = try emitLoadFromLoc(self.allocator, self.code, self.func, self.mode, self.locs[addr_v], SCR0);
            const folded: u32 = if (inst_mir.lhs != .zero) plan.lhs_off else 0;
            try emit.emitLoadMem(
                self.allocator,
                self.code,
                .load64,
                rd,
                base,
                16 * folded + @as(u32, if (high) 8 else 0),
            );
        }
        return emitStoreToLoc(self.allocator, self.code, dst, rd);
    }
    const scalar = neon == .splat or neon == .vsplat64 or neon == .vsplat32 or neon == .viota64;
    const byte = if (scalar and self.func.insts.items(.op)[args[0]] == .const_u64)
        neon.repeated(self.func.constValueAt(args[0]))
    else
        null;
    if (byte) |b| {
        // MOVI
        try self.code.append(self.allocator, enc.moviSplat(out_reg, b, 1).?);
        if (out_reg != 0) return;
        const out = try self.home(args[1], 0);
        return self.code.append(self.allocator, enc.strQ(0, out.base, out.at));
    }
    for (inputs[0..if (neon.binary() and neon != .vstore128) @as(usize, 2) else 1], 0..) |reg, j| {
        const v = args[j];
        const slot = if (j == 0) plan.lhs else plan.rhs;
        if (scalar or slot == 0) {
            const folded_base = if (j == 0) inst_mir.lhs else inst_mir.rhs;
            const addr_v = if (!scalar and folded_base != .zero) folded_base.id() else v;
            const imm12: u12 = if (!scalar and folded_base != .zero)
                (if (j == 0) plan.lhs_off else plan.rhs_off)
            else
                0;
            if (!scalar) {
                const from = try self.home(addr_v, imm12);
                try self.code.append(self.allocator, enc.ldrQ(reg, from.base, from.at));
                continue;
            }
            const size: u7 = if (neon == .splat) 1 else if (neon == .vsplat32) 4 else 8;
            if (neon == .vsplat64) {
                if (@import("arithmetic.zig").floatHome(self.locs[addr_v])) |float_reg| {
                    // DUP Vd.2D, Vn.D[0]
                    try self.code.append(self.allocator, 0x4e080400 | (@as(u32, float_reg) << 5) | out_reg);
                    continue;
                }
            }
            if (neon != .viota64 and self.locs[addr_v].tag == .remat) {
                if (enc.moviSplat(out_reg, self.func.constValueAt(self.locs[addr_v].val), size)) |word| {
                    try self.code.append(self.allocator, word);
                    continue;
                }
            }
            const base = try emitLoadFromLoc(self.allocator, self.code, self.func, self.mode, self.locs[addr_v], SCR0);
            const dup = enc.dup16B(out_reg, base);
            try self.code.append(self.allocator, dup + (@as(u32, size - 1) << 16));
            if (neon == .viota64) {
                try self.code.append(self.allocator, enc.addImm(SCR1, base, 1, false));
                try self.code.append(self.allocator, 0x4e181c00 | (@as(u32, SCR1) << 5) | out_reg);
            }
        }
    }
    const n = inputs[0];
    const m = inputs[1];
    const third = inputs[2];
    if (neon == .vcode3 and plan.third == 0) {
        const from = try self.home(args[2], 0);
        try self.code.append(self.allocator, enc.ldrQ(third, from.base, from.at));
    }
    if (load_acc) {
        const from = try self.home(args[count - 1], 0);
        try self.code.append(self.allocator, enc.ldrQ(0, from.base, from.at));
    }
    const inst: ?u32 = switch (neon) {
        .load, .vload128 => move: {
            if (out_reg != 0 or n == 0) break :move if (n == out_reg) null else enc.orr16B(out_reg, n, n);
            const out = try self.home(args[1], 0);
            return self.code.append(self.allocator, enc.strQ(n, out.base, out.at));
        },
        .vstore128 => {
            if (plan.rhs != 0) {
                if (plan.rhs != n) try self.code.append(self.allocator, enc.orr16B(plan.rhs, n, n));
            } else {
                const addr_v = if (inst_mir.rhs != .zero) inst_mir.rhs.id() else args[1];
                const imm12: u12 = if (inst_mir.rhs != .zero) plan.rhs_off else 0;
                const to = try self.home(addr_v, imm12);
                try self.code.append(self.allocator, enc.strQ(n, to.base, to.at));
            }
            return;
        },
        .cas128, .vwords, .vword0, .vword1 => unreachable, // returned above
        .vcode1, .vcode2, .vcode3, .vonto1, .vonto2 => code: {
            const given = args[neon.sources().?];
            if (self.func.insts.items(.op)[given] != .const_u64) return error.UnsupportedOp;
            const word: ssa.Encoded = @bitCast(math.cast(u32, self.func.constValueAt(given)) orelse
                return error.UnsupportedOp);
            break :code word.with(out_reg, ([3]u5{ n, m, third })[0..neon.sources().?]);
        },
        .splat, .vsplat64, .vsplat32, .viota64 => null,
        .vor128 => enc.orr16B(out_reg, n, m),
        .vadd_u8x16 => enc.neonBinary(0x4e208400, out_reg, n, m),
        .vadd_u16x8 => enc.neonBinary(0x4e608400, out_reg, n, m),
        .vsub_u8x16 => enc.neonBinary(0x6e208400, out_reg, n, m),
        .vsub_u16x8 => enc.neonBinary(0x6e608400, out_reg, n, m),
        .vsub_u32x4 => enc.neonBinary(0x6ea08400, out_reg, n, m),
        .vsub_u64x2 => enc.neonBinary(0x6ee08400, out_reg, n, m),
        .vmul_u8x16 => enc.neonBinary(0x4e209c00, out_reg, n, m),
        .vmul_u16x8 => enc.neonBinary(0x4e609c00, out_reg, n, m),
        .vmul_u32x4 => enc.neonBinary(0x4ea09c00, out_reg, n, m),
        .veq_u8x16 => enc.neonBinary(0x6e208c00, out_reg, n, m),
        .veq_u16x8 => enc.neonBinary(0x6e608c00, out_reg, n, m),
        .veq_u32x4 => enc.neonBinary(0x6ea08c00, out_reg, n, m),
        .vgt_i8x16 => enc.neonBinary(0x4e203400, out_reg, n, m),
        .vgt_i16x8 => enc.neonBinary(0x4e603400, out_reg, n, m),
        .vgt_i32x4 => enc.neonBinary(0x4ea03400, out_reg, n, m),
        .vqadd_u8x16 => enc.neonBinary(0x6e200c00, out_reg, n, m),
        .vqadd_u16x8 => enc.neonBinary(0x6e600c00, out_reg, n, m),
        .vqadd_i8x16 => enc.neonBinary(0x4e200c00, out_reg, n, m),
        .vqadd_i16x8 => enc.neonBinary(0x4e600c00, out_reg, n, m),
        .vqsub_u8x16 => enc.neonBinary(0x6e202c00, out_reg, n, m),
        .vqsub_u16x8 => enc.neonBinary(0x6e602c00, out_reg, n, m),
        .vqsub_i8x16 => enc.neonBinary(0x4e202c00, out_reg, n, m),
        .vqsub_i16x8 => enc.neonBinary(0x4e602c00, out_reg, n, m),
        .vadd_f32x4 => enc.neonBinary(0x4e20d400, out_reg, n, m),
        .vsub_f32x4 => enc.neonBinary(0x4ea0d400, out_reg, n, m),
        .vsub_f64x2 => enc.neonBinary(0x4ee0d400, out_reg, n, m),
        .vmul_f32x4 => enc.neonBinary(0x6e20dc00, out_reg, n, m),
        .vmul_f64x2 => enc.neonBinary(if (plan.rhs_lane_zero) 0x4fc09000 else 0x6e60dc00, out_reg, n, m),
        .vdiv_f32x4 => enc.neonBinary(0x6e20fc00, out_reg, n, m),
        .vdiv_f64x2 => enc.neonBinary(0x6e60fc00, out_reg, n, m),
        .vlow_u8x16 => enc.neonBinary(0x4e003800, out_reg, n, m),
        .vlow_u16x8 => enc.neonBinary(0x4e403800, out_reg, n, m),
        .vlow_u32x4 => enc.neonBinary(0x4e803800, out_reg, n, m),
        .vlow_u64x2 => enc.neonBinary(0x4ec03800, out_reg, n, m),
        .vhigh_u8x16 => enc.neonBinary(0x4e007800, out_reg, n, m),
        .vhigh_u16x8 => enc.neonBinary(0x4e407800, out_reg, n, m),
        .vhigh_u32x4 => enc.neonBinary(0x4e807800, out_reg, n, m),
        .vhigh_u64x2 => enc.neonBinary(0x4ec07800, out_reg, n, m),
        .veven_u8x16 => enc.neonBinary(0x4e001800, out_reg, n, m), // UZP1
        .veven_u16x8 => enc.neonBinary(0x4e401800, out_reg, n, m),
        .veven_u32x4 => enc.neonBinary(0x4e801800, out_reg, n, m),
        .vodd_u8x16 => enc.neonBinary(0x4e005800, out_reg, n, m), // UZP2
        .vodd_u16x8 => enc.neonBinary(0x4e405800, out_reg, n, m),
        .vodd_u32x4 => enc.neonBinary(0x4e805800, out_reg, n, m),
        .vpairs_u8x16 => enc.neonBinary(0x4e20bc00, out_reg, n, m), // ADDP
        .vpairs_u16x8 => enc.neonBinary(0x4e60bc00, out_reg, n, m),
        .vpairs_u32x4 => enc.neonBinary(0x4ea0bc00, out_reg, n, m),
        .vadd_u64x2 => enc.neonBinary(0x4ee08400, out_reg, n, m),
        .vadd_u32x4 => enc.neonBinary(0x4ea08400, out_reg, n, m),
        .vmla_u32x4 => enc.neonBinary(0x4ea09400, out_reg, n, m),
        .vadd_f64x2 => enc.neonBinary(0x4e60d400, out_reg, n, m),
        .vmla_f64x2 => enc.neonBinary(0x4e60cc00, out_reg, n, m),
        .vmla_f32x4 => enc.neonBinary(0x4e20cc00, out_reg, n, m),
        .vwindow => @as(u32, 0x6e000000) |
            @as(u32, m) << 16 |
            @as(u32, ssa.VectorOp.turn(self.func.insts.items(.aux)[i]).?.by) << 11 |
            @as(u32, n) << 5 |
            out_reg, // EXT
        .vshli, .vshri, .vsari, .vroli => turn: {
            const by = ssa.VectorOp.turn(self.func.insts.items(.aux)[i]).?;
            const left = @as(u32, by.width + by.by) << 16;
            const right = @as(u32, 2 * by.width - by.by) << 16;
            const from = @as(u32, n) << 5;
            if (neon != .vroli) break :turn from | out_reg | @as(u32, switch (neon) {
                .vshli => 0x4f005400 | left,
                .vshri => 0x6f000400 | right,
                else => 0x4f000400 | right,
            });
            // Half of the way round exchanges the halves of each lane: REV16, REV32 or REV64.
            if (2 * by.by == by.width and by.width != 8) break :turn from | out_reg | @as(u32, switch (by.width) {
                16 => 0x4e201800,
                32 => 0x6e600800,
                else => 0x4ea00800,
            });
            // SHL, then SRI puts the bits that left the lane below, where the source still has to be there.
            const to: u5 = if (out_reg != n) out_reg else hands.spare;
            try self.code.appendSlice(
                self.allocator,
                &.{ 0x4f005400 | left | from | to, 0x6f004400 | left | from | to },
            );
            break :turn if (to == out_reg) null else enc.orr16B(out_reg, to, to);
        },
        .vshl_u8x16,
        .vshl_u16x8,
        .vshl_u32x4,
        .vshl_u64x2,
        .vshr_u8x16,
        .vshr_u16x8,
        .vshr_u32x4,
        .vshr_u64x2,
        .vshr_i8x16,
        .vshr_i16x8,
        .vshr_i32x4,
        .vshr_i64x2,
        => shift: {
            // The instruction reads the low byte of each lane as a signed number of bits to the left.
            const width = neon.shifts().?;
            const left = switch (neon) {
                .vshl_u8x16, .vshl_u16x8, .vshl_u32x4, .vshl_u64x2 => true,
                else => false,
            };
            const signed = switch (neon) {
                .vshr_i8x16, .vshr_i16x8, .vshr_i32x4, .vshr_i64x2 => true,
                else => false,
            };
            const mask = 8 * @as(u32, width) - 1;
            try self.code.appendSlice(self.allocator, &.{
                0x4f00e400 | (mask >> 5) << 16 | (mask & 31) << 5 | hands.spare, // movi spare.16b, #mask
                enc.neonBinary(0x4e201c00, hands.spare, hands.spare, m),
            });
            // neg
            if (!left) try self.code.append(self.allocator, 0x6e20b800 | @as(u32, hands.spare) << 5 | hands.spare);
            const size = @as(u32, math.log2_int(u8, width)) << 22;
            break :shift enc.neonBinary(
                size | @as(u32, if (signed) 0x4e204400 else 0x6e204400),
                out_reg,
                n,
                hands.spare,
            );
        },
        .vpick128 => enc.neonBinary(0x6e601c00, out_reg, n, m), // BSL
        .vmul_u64x2 => blk_mul: {
            try self.code.appendSlice(self.allocator, &enc.mul2D(out_reg, n, m));
            break :blk_mul null;
        },
        .vpaddl_u8x16 => 0x6e202800 | (@as(u32, n) << 5) | out_reg,
        .vmask_u8x16 => blk_mask: {
            // At each width USRA packs the high half's bits immediately
            // above the low half's bits. The two low bytes form the mask.
            try self.code.appendSlice(self.allocator, &.{
                0x6f090400 | (@as(u32, n) << 5),
                0x6f191400,
                0x6f321400,
                0x6f641400,
                0x6e034400,
            });
            break :blk_mask null;
        },
        .vsum_u64x2 => 0x5ef1b800 | (@as(u32, n) << 5),
        .vsum_f64x2 => sum_double: {
            // FADDP Dd,Vn.2D. A floating consumer can read Dd directly.
            const add = 0x7e70d800 | (@as(u32, n) << 5);
            if (@import("arithmetic.zig").floatHome(dst)) |float_reg| {
                return self.code.append(self.allocator, add | float_reg);
            }
            break :sum_double add;
        },
        .eq => enc.cmeq16B(out_reg, n, m),
        .and_, .vand128 => enc.neonBinary(0x4e201c00, out_reg, n, m),
        .or_ => enc.orr16B(out_reg, n, m),
        .xor, .vxor128 => enc.eor16B(out_reg, n, m),
        .tbl => enc.neonBinary(enc.tbl_one, out_reg, n, m),
        .pmax => enc.neonBinary(0x6e20a400, out_reg, n, m),
        .rev16 => enc.neonBinary(0x4e201800, out_reg, n, 0),
        .max => enc.umaxv16B(0, n),
        .min => 0x6e31a800 | (@as(u32, n) << 5),
        .vsum_u8x16 => 0x6e303800 | (@as(u32, n) << 5),
        .vsum_u32x4 => 0x6eb03800 | (@as(u32, n) << 5),
        .sum => 0x4e31b800 | (@as(u32, n) << 5),
        .vcnt128 => 0x4e205800 | (@as(u32, n) << 5) | out_reg,
        .vpopcnt128 => bits: {
            // CNT V0.16B, Vn.16B then ADDV B0, V0.16B. At most 128 bits.
            try self.code.append(self.allocator, 0x4e205800 | (@as(u32, n) << 5));
            break :bits 0x4e31b800;
        },
        .shrn => blk_shift: {
            if (self.func.insts.items(.op)[args[1]] != .const_u64) return error.UnsupportedOp;
            const shift = self.func.constValueAt(args[1]);
            if (shift == 0 or shift > 8) return error.UnsupportedOp;
            break :blk_shift 0x0f008400 | (@as(u32, n) << 5) | (@as(u32, @intCast(16 - shift)) << 16);
        },
        .vshuf_u32x4 => shuf: {
            if (self.func.insts.items(.op)[args[1]] != .const_u64) return error.UnsupportedOp;
            const imm8 = math.cast(u8, self.func.constValueAt(args[1])) orelse return error.UnsupportedOp;
            if (imm8 == 0xe4) break :shuf enc.orr16B(out_reg, n, n);
            const to: u5 = if (out_reg != n) out_reg else hands.spare;
            try self.code.append(self.allocator, 0x4f00e400 | @as(u32, to));
            inline for (0..4) |lane| {
                const src_lane: u32 = (imm8 >> @intCast(2 * lane)) & 3;
                // INS Vto.S[lane], Vn.S[src_lane]
                try self.code.append(
                    self.allocator,
                    0x6e040400 | (@as(u32, @intCast(lane)) << 19) | (src_lane << 13) | (@as(u32, n) << 5) | to,
                );
            }
            break :shuf if (to == out_reg) null else enc.orr16B(out_reg, to, to);
        },
        .vf32_to_f64_lo => 0x0e617800 | (@as(u32, n) << 5) | out_reg, // FCVTL Vd.2D, Vn.2S
        .vf32_to_f64_hi => 0x4e617800 | (@as(u32, n) << 5) | out_reg, // FCVTL2 Vd.2D, Vn.4S
        .vpair256, .vlo128, .vhi128, .vpair512, .vlo256, .vhi256 => return error.UnsupportedOp,
    };
    if (inst) |word| try self.code.append(self.allocator, word);
    if (out_reg != 0) return;
    if (neon.vectorResult()) {
        const out = try self.home(args[count - 1], 0);
        try self.code.append(self.allocator, enc.strQ(0, out.base, out.at));
    } else if (dst.tag != .none) {
        const rd = dstRegOr(dst, SCR0);
        try self.code.append(self.allocator, switch (neon) {
            .shrn => 0x4e083c00 | @as(u32, rd),
            .vsum_u8x16, .vmask_u8x16 => enc.umovHalf(rd),
            .vsum_u32x4, .vsum_u64x2, .vsum_f64x2 => enc.fmovDToGpr(rd, 0),
            .sum, .vpopcnt128, .max, .min => enc.umovW_B0(rd, 0),
            else => unreachable, // Only scalar results reach the GPR bank.
        });
        try emitStoreToLoc(self.allocator, self.code, dst, rd);
    }
}

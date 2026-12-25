//! Scalar SysV and Win64 argument assignment. Float values stay in XMM homes
//! where allocated, falling back to GPRs or stack slots across calls that clobber them.
const std = @import("std");
const common = @import("../common.zig");
const enc = @import("enc.zig");
const ssa = @import("../../ir/ssa/mod.zig");
const FP = @import("../regalloc_check.zig").FP;
const Loc = common.Loc;
const testing = std.testing;
const mem = std.mem;
/// `high` is the upper half of the vector register that the argument before it took.
const Slot = union(enum) { loc: Loc, xmm: u8, high: u8 };
const Cursor = struct {
    row: *const ssa.convention.Convention,
    stack: u32,
    gp: usize = 0,
    fp: u8 = 0,

    fn next(self: *Cursor, ty: ssa.IrType) Slot {
        if (ty == .quad_hi) return .{ .high = self.fp - 1 };
        if (self.row.positional) {
            const index = self.gp;
            self.gp += 1;
            if (index < self.row.gp.len) {
                if (ty.isFloat()) return .{ .xmm = @intCast(index) };
                return .{ .loc = .{ .tag = .reg, .val = self.row.gp[index] } };
            }
        } else if (ty.isFloat() or ty == .quad_lo) {
            if (self.fp < self.row.fp.len) {
                defer self.fp += 1;
                return .{ .xmm = self.fp };
            }
        } else if (self.gp < self.row.gp.len) {
            defer self.gp += 1;
            return .{ .loc = .{ .tag = .reg, .val = self.row.gp[self.gp] } };
        }
        defer self.stack += 8;
        return .{ .loc = .{ .tag = .spill, .val = self.stack } };
    }
};

const rax: Loc = .{ .tag = .reg, .val = 0 };

pub fn fromXmm(c: anytype, index: u8, ty: ssa.IrType) !void {
    try c.b.append(c.a, 0x66);
    if (ty != .f32) try c.b.append(c.a, 0x48);
    try c.b.appendSlice(c.a, &.{ 0x0f, 0x7e, 0xc0 | index << 3 });
}

pub fn toXmm(c: anytype, index: u8, ty: ssa.IrType) !void {
    try c.b.append(c.a, 0x66);
    if (ty != .f32) try c.b.append(c.a, 0x48);
    try c.b.appendSlice(c.a, &.{ 0x0f, 0x6e, 0xc0 | index << 3 });
}

/// Through xmm8, which holds no argument and which SysV calls may change. Win64 has no
/// 128-bit float in a register.
pub fn fromHigh(c: anytype, index: u8) !void {
    try c.b.appendSlice(c.a, &.{ 0x66, 0x44, 0x0f, 0x70, 0xc0 | index, 0xee }); // pshufd xmm8, xmmN, 0xee
    try c.b.appendSlice(c.a, "\x66\x4c\x0f\x7e\xc0"); // movq rax, xmm8
}

pub fn toHigh(c: anytype, index: u8) !void {
    try c.b.appendSlice(c.a, "\x66\x4c\x0f\x6e\xc0"); // movq xmm8, rax
    try c.b.appendSlice(c.a, &.{ 0x66, 0x41, 0x0f, 0x6c, 0xc0 | index << 3 }); // punpcklqdq xmmN, xmm8
}

fn isQuad(ty: ssa.IrType) bool {
    return ty == .quad_lo or ty == .quad_hi or ty == .pair_quad;
}

fn isXmm(loc: Loc) bool {
    return loc.tag == .reg and loc.val >= FP;
}

pub fn parameters(c: anytype, row: *const ssa.convention.Convention) !void {
    if (c.f.param_count > ssa.MAX_PARAMS) return error.TooManyCallArgs;
    var slots: [ssa.MAX_PARAMS]Slot = undefined;
    const ret_and_fp: u32 = if (c.has_fp) 16 else 8;
    var cursor = Cursor{ .row = row, .stack = @as(u32, @intCast(c.frame)) + ret_and_fp + row.shadow };
    for (c.f.param_types[0..c.f.param_count], 0..) |ty, i| {
        if (ty.isVector() or
            (c.strict and (ty.isFloat() or ty == .u16)) or
            ((c.strict or row.positional) and isQuad(ty)))
        {
            return error.UnsupportedOp;
        }
        slots[i] = cursor.next(ty);
    }
    var gp_moves: std.ArrayListUnmanaged(common.Move) = .empty;
    var fp_moves: std.ArrayListUnmanaged(common.Move) = .empty;
    const ops = c.f.insts.items(.op);
    const aux = c.f.insts.items(.aux);
    var has_high = false;
    var needs_narrow = false;
    for (ops, 0..) |op, i| {
        if (op == .param and c.loc[i].tag != .none) {
            if (aux[i] >= c.f.param_count) return error.TooManyCallArgs;
            const dst = c.loc[i];
            const ty = c.f.param_types[aux[i]];
            switch (slots[aux[i]]) {
                .loc => |src| {
                    if (isXmm(dst))
                        try fp_moves.append(c.tmp, .{ .dst = dst, .src = src })
                    else
                        try gp_moves.append(c.tmp, .{ .dst = dst, .src = src });
                },
                .xmm => |index| if (ty == .quad_lo) {
                    has_high = true;
                } else {
                    try fp_moves.append(c.tmp, .{
                        .dst = dst,
                        .src = .{ .tag = .reg, .val = FP + index },
                        .narrow32 = ty == .f32,
                    });
                },
                .high => has_high = true,
            }
            if (ty == .u16 or (ty == .f32 and slots[aux[i]] == .loc and !isXmm(dst))) needs_narrow = true;
        }
    }
    // Move GP/non-XMM parameters first so incoming XMMs stay intact for quad extraction and XMM moves.
    try c.parallel(gp_moves.items);
    if (has_high) {
        for (ops, 0..) |op, i| {
            if (op == .param and c.loc[i].tag != .none) {
                const ty = c.f.param_types[aux[i]];
                switch (slots[aux[i]]) {
                    .xmm => |index| if (ty == .quad_lo) {
                        // Extract low word through RAX so regalloc_check unwraps .joined before any spill store.
                        try fromXmm(c, index, .f64);
                        try c.emitMove(c.loc[i], rax);
                    },
                    .high => |index| {
                        try fromHigh(c, index);
                        try c.emitMove(c.loc[i], rax);
                    },
                    else => {},
                }
            }
        }
    }
    try c.parallel(fp_moves.items);
    if (needs_narrow) {
        for (ops, 0..) |op, i| {
            if (op == .param and c.loc[i].tag != .none) {
                const ty = c.f.param_types[aux[i]];
                if (ty != .u16 and !(ty == .f32 and slots[aux[i]] == .loc and !isXmm(c.loc[i]))) continue;
                try c.read(@intCast(i), .rax);
                if (ty == .u16) try narrow(c) else try enc.movReg32(c.b, c.a, .rax, .rax);
                try c.emitMove(c.loc[i], rax);
            }
        }
    }
}

pub fn arguments(
    c: anytype,
    args: []const u32,
    row: *const ssa.convention.Convention,
    syscall: bool,
    variadic: bool,
) !void {
    if (syscall and args.len > row.gp.len) return error.TooManyCallArgs;
    var cursor = Cursor{ .row = row, .stack = row.shadow };
    var gp_moves: [16]common.Move = undefined;
    var gp_count: usize = 0;
    var fp_moves: [16]common.Move = undefined;
    var fp_count: usize = 0;
    var highs: [8]struct { v: u32, index: u8 } = undefined;
    var high_count: usize = 0;
    for (args, 0..) |v, j| {
        const ty = c.f.insts.items(.ty)[v];
        if (((syscall or c.strict or row.positional) and isQuad(ty)) or (syscall and ty.isFloat())) {
            return error.UnsupportedOp;
        }
        switch (cursor.next(ty)) {
            .loc => |dst| {
                if (dst.tag == .spill) {
                    try c.emitMoveKind(dst, c.loc[v], ty == .f32);
                } else {
                    gp_moves[gp_count] = .{
                        .dst = if (syscall and j == 3) .{ .tag = .reg, .val = @backingInt(enc.Reg.r10) } else dst,
                        .src = c.loc[v],
                        .narrow32 = ty == .f32,
                    };
                    gp_count += 1;
                }
            },
            .xmm => |index| {
                fp_moves[fp_count] = .{
                    .dst = .{ .tag = .reg, .val = FP + index },
                    .src = c.loc[v],
                    .narrow32 = ty == .f32,
                };
                fp_count += 1;
                if (variadic and row.variadic == .mirrored) {
                    gp_moves[gp_count] = .{
                        .dst = .{ .tag = .reg, .val = row.gp[index] },
                        .src = c.loc[v],
                        .narrow32 = ty == .f32,
                    };
                    gp_count += 1;
                }
            },
            .high => |index| {
                highs[high_count] = .{ .v = v, .index = index };
                high_count += 1;
            },
        }
    }
    if (high_count == 0) {
        // Unified parallel moves handle Win64 variadic mirrored args reading an XMM home into both XMM and GP.
        var all: [24]common.Move = undefined;
        @memcpy(all[0..gp_count], gp_moves[0..gp_count]);
        @memcpy(all[gp_count..][0..fp_count], fp_moves[0..fp_count]);
        try c.parallel(all[0 .. gp_count + fp_count]);
    } else {
        // SysV quad_hi reads its GP home after quad_lo is placed in XMM, before GP arg moves overwrite GP homes.
        try c.parallel(fp_moves[0..fp_count]);
        for (highs[0..high_count]) |h| {
            try c.read(h.v, .rax);
            try toHigh(c, h.index);
        }
        try c.parallel(gp_moves[0..gp_count]);
    }
    if (variadic and row.variadic == .vector_count) try enc.movImm32(c.b, c.a, .rax, cursor.fp);
}

/// End byte offset from SP written by `arguments` (including callee shadow space).
pub fn outgoingEnd(c: anytype, args: []const u32, row: *const ssa.convention.Convention) !u32 {
    var cursor = Cursor{ .row = row, .stack = row.shadow };
    for (args) |v| {
        const ty = c.f.insts.items(.ty)[v];
        if (((c.strict or row.positional) and isQuad(ty)) or (ty == .quad_hi and cursor.fp == 0)) {
            return error.UnsupportedOp;
        }
        _ = cursor.next(ty);
    }
    return cursor.stack;
}

/// Whether one of `args` goes on the stack, where `arguments` would put it.
pub fn stacked(c: anytype, args: []const u32, row: *const ssa.convention.Convention) !bool {
    return (try outgoingEnd(c, args, row)) > row.shadow;
}

pub fn narrow(c: anytype) !void {
    try c.b.appendSlice(c.a, "\x0f\xb7\xc0"); // movzx eax,ax
}

pub fn signed(c: anytype, x: ssa.Inst) !void {
    if (c.f.insts.items(.ty)[x.lhs] != .u16) return;
    switch (x.op) {
        .asr => try c.b.appendSlice(c.a, "\x48\x0f\xbf\xc0"),
        .sdiv, .cmp_lt, .cmp_le => try c.b.appendSlice(c.a, "\x48\x0f\xbf\xc0\x4d\x0f\xbf\xd2"),
        else => {},
    }
}

test "rust.code x86 mixed scalar arguments, word memory and SSE on both ABIs" {
    const x86 = @import("../x86_64.zig");
    const a = testing.allocator;
    var m = ssa.Module{};
    defer m.deinit(a);
    const types = [_]ssa.IrType{ .ptr, .f32, .u16, .f32 };
    var b = try ssa.SsaBuilder.init(a, "mixed", &types, .f32);
    defer b.deinit();
    b.switchToBlock(try b.createBlock());
    try b.sealBlock(0);
    const ptr = try b.param(0);
    const x = try b.param(1);
    const word = try b.param(2);
    const y = try b.param(3);
    try b.store16(ptr, try b.binop(.asr, .u16, word, try b.constU64(17)), 2);
    _ = try b.atomicRmwAdd(.u16, ptr, try b.load16(ptr, 2));
    try b.ret(try b.fadd(x, y));
    const id = try m.addFunction(a, try b.finish());

    var caller = try ssa.SsaBuilder.init(a, "caller", &types, .f32);
    defer caller.deinit();
    caller.switchToBlock(try caller.createBlock());
    try caller.sealBlock(0);
    var args: [types.len]u32 = undefined;
    for (&args, 0..) |*arg, i| arg.* = try caller.param(@intCast(i));
    try caller.ret(try caller.call(id, .f32, &args));
    const call_id = try m.addFunction(a, try caller.finish());

    inline for ([_]x86.CodegenMode{ .native, .native_windows }) |mode| {
        var c = try x86.compileModule(a, &m, mode);
        defer c.deinit(a);
        if (comptime @import("builtin").cpu.arch == .x86_64) {
            var image = try @import("../jit.zig").JitArena.load(a, &c);
            defer image.deinit();
            const abi: std.lang.CallingConvention = if (mode == .native)
                .{ .x86_64_sysv = .{} }
            else
                .{ .x86_64_win = .{} };
            const Fn = *const fn (*[2]u16, f32, u16, f32) callconv(abi) f32;
            for ([_]u32{ id, call_id }) |target| {
                const run = try image.getFn(Fn, target);
                for ([_]u16{ 0, 1, 2, 0x7fff, 0x8000, 0xffff }) |input| {
                    var words = [_]u16{ 9, 0 };
                    const half: u16 = @bitCast(@as(i16, @bitCast(input)) >> 1);
                    const sum = run(&words, 1.25, input, -0.5);
                    try testing.expectEqual(@as(f32, 0.75), sum);
                    try testing.expectEqualSlices(u16, &.{ 9 +% half, half }, &words);
                }
            }
        }
        const code = c.functionBytes(id);
        for ([_][]const u8{
            "\x48\x0f\xbf\xc0",
            "\x48\xc1\xf8\x01",
            "\x66\xf0\x41\x0f\xc1\x02",
            "\xf3\x0f\x58",
        }) |bytes| try testing.expect(mem.count(u8, code, bytes) > 0);
        const decoder = @import("regalloc_decode.zig").Decoder{ .code = code };
        var saw_store16 = false;
        var saw_load16 = false;
        var pos: u32 = 0;
        while (pos < code.len) {
            const step = decoder.decode(pos).?;
            if (step.kind == .store and step.width == 2 and step.disp == 2) saw_store16 = true;
            if (step.kind == .load and step.width == 2 and step.disp == 2) saw_load16 = true;
            pos = step.next;
        }
        try testing.expect(saw_store16 and saw_load16);
        // Scalar f32 arguments stay in XMM registers without GPR<->XMM movd bounces.
        try testing.expectEqual(@as(usize, 0), mem.count(u8, code, "\x66\x0f\x6e"));
        try testing.expectEqual(@as(usize, 0), mem.count(u8, code, "\x66\x0f\x7e"));
        try testing.expectEqual(@as(usize, 0), mem.count(u8, c.functionBytes(call_id), "\x66\x0f\x6e"));
        try testing.expectEqual(@as(usize, 0), mem.count(u8, c.functionBytes(call_id), "\x66\x0f\x7e"));
    }
}

// XMM transfers use RAX. Produce the integer component last and
// consume it first so mixed results survive the transfer.
pub fn returnPair(c: anytype, ty: ssa.IrType, base: u32) !void {
    if (ty == .pair_quad) {
        try enc.loadRsp64(c.b, c.a, .rax, @intCast(base));
        try toXmm(c, 0, .f64);
        try enc.loadRsp64(c.b, c.a, .rax, @intCast(base + 8));
        return toHigh(c, 0);
    }
    const first = base + @as(u32, if (ty == .pair_if) 8 else 0);
    try enc.loadRsp64(c.b, c.a, .rax, @intCast(first));
    try toXmm(c, 0, .f64);
    const second = base + @as(u32, if (ty == .pair_if) 0 else 8);
    try enc.loadRsp64(c.b, c.a, .rax, @intCast(second));
    if (ty == .pair_ff) try toXmm(c, 1, .f64);
}

pub fn receivePair(c: anytype, ty: ssa.IrType, base: u32) !void {
    if (ty == .pair_quad) {
        try fromXmm(c, 0, .f64);
        try enc.storeRsp64(c.b, c.a, .rax, @intCast(base));
        try fromHigh(c, 0);
        return enc.storeRsp64(c.b, c.a, .rax, @intCast(base + 8));
    }
    if (ty == .pair_ff) try fromXmm(c, 1, .f64);
    const second = base + @as(u32, if (ty == .pair_if) 0 else 8);
    try enc.storeRsp64(c.b, c.a, .rax, @intCast(second));
    try fromXmm(c, 0, .f64);
    const first = base + @as(u32, if (ty == .pair_if) 8 else 0);
    try enc.storeRsp64(c.b, c.a, .rax, @intCast(first));
}

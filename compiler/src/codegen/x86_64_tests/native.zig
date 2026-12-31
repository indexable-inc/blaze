const std = @import("std");
const ssa = @import("../../ir/ssa/mod.zig");
const x = @import("../x86_64.zig");
const x_decode = @import("../x86_64/regalloc_decode.zig");
const x_module = @import("../x86_64/module.zig");
const a = std.testing.allocator;
const expect = std.testing.expect;
const Builder = ssa.SsaBuilder;
const fixtures = @import("fixtures.zig");
const builder = fixtures.builder;
const sumTo = fixtures.sumTo;
const has = fixtures.has;
const debug = std.debug;
const mem = std.mem;
const testing = std.testing;
const lang = std.lang;
const math = std.math;

test "x86 native module covers every SSA opcode and rebases address patches" {
    var m: ssa.Module = .{};
    defer m.deinit(a);
    const callee = try m.addFunction(a, try sumTo());
    var b = try builder("all_ops");
    defer b.deinit();
    const n = try b.param(0);
    const d = try b.constU64(3);
    _ = try b.argumentArea(.outgoing, 16, .system);
    const ptr = try b.stackAlloc(32, 16);
    const str_p = try b.strPtr(try m.addRodata(a, "x"), 1);
    _ = try b.load8(str_p, 0);
    const glob_p = try b.globalAddr(24);
    _ = try b.load64(glob_p, 0);
    _ = try b.threadAddr(2);
    const sym = try m.internExternSym(a, "symbol");
    const ext_p = try b.externAddr(sym);
    _ = try b.load64(ext_p, 0);
    _ = try b.gep(ptr, d, 2);
    try b.store8(ptr, n, 0);
    try b.store16(ptr, n, 2);
    try b.store32(ptr, n, 4);
    try b.store64(ptr, n, 8);
    _ = try b.load8(ptr, 0);
    _ = try b.load16(ptr, 2);
    _ = try b.load32(ptr, 4);
    _ = try b.load64(ptr, 8);
    try b.sfiStore8(n, d);
    try b.sfiStore64(n, d);
    _ = try b.sfiLoad8(n);
    _ = try b.sfiLoad64(n);
    _ = try b.call(callee, .u64, &.{n});
    _ = try b.callIndirect(try b.fnPtr(callee), .u64, &.{n});
    _ = try b.syscall(39, &.{});
    const packet = try b.load128(.u8x16, ptr, 0);
    try b.store128(ptr, try b.v128(.vxor128, packet, packet), 0);
    const fpacket = try b.load128(.f32x4, ptr, 0);
    try b.store128(ptr, try b.vfma(.f32x4, fpacket, fpacket, fpacket), 0);
    // Only the optimizer makes one, from an address and a distance as a load has them.
    const peeked = try b.load128(.u8x16, ptr, 0);
    b.insts.items(.op)[peeked] = .peek128;
    try b.store128(ptr, peeked, 16);
    _ = try b.vector(.vxor128, ptr, ptr, ptr);
    const fp = try b.reinterpret(n, .f64);
    const g = try b.constTyped(.f64, @bitCast(@as(f64, 3)));
    for (std.enums.values(ssa.Op)) |op| switch (op) {
        .fcmp_eq, .fcmp_ne, .fcmp_lt, .fcmp_le => _ = try b.select(.u64, try b.cmp(op, fp, g), d, n),
        .fadd, .fsub, .fmul, .fdiv => _ = try b.binop(op, .f64, fp, g),
        else => if (op.isCompare()) {
            _ = try b.select(.u64, try b.cmp(op, n, d), d, n);
        } else if (op.isBinary()) {
            _ = try b.binop(op, .u64, n, d);
        },
    };
    _ = try b.convertFloat(fp, .f32, false);
    _ = try b.fneg(fp);
    _ = try b.fsqrt(fp);
    _ = try b.convertFloat(n, .f64, true);
    _ = try b.convertFloat(n, .f64, false);
    _ = try b.convertFloat(fp, .u64, true);
    _ = try b.convertFloat(fp, .u64, false);
    _ = try b.memchr(ptr, d, n);
    _ = try b.atomicLoad(.u64, ptr);
    try b.atomicStore(.u64, ptr, n);
    _ = try b.atomicRmwAdd(.u64, ptr, n);
    _ = try b.atomicRmwSub(.u64, ptr, n);
    _ = try b.atomicRmwXchg(.u64, ptr, n);
    _ = try b.atomicRmwAnd(.u64, ptr, n);
    _ = try b.atomicRmwOr(.u64, ptr, n);
    _ = try b.atomicRmwXor(.u64, ptr, n);
    _ = try b.atomicCas(.u64, ptr, d, n);
    try b.atomicFence();
    // finish strips nop and copy. Install them after linearization.
    _ = try b.add(n, d);
    try b.ret(try b.add(n, d));
    const id = try m.addFunction(a, try b.finish());
    const insts = &m.functions.items[id].insts;
    insts.set(insts.len - 3, .{ .op = .nop, .ty = .void });
    // The unused operand of a copy can hold a borrow proof, so nothing of the addition may stay.
    insts.set(insts.len - 2, .{ .op = .copy, .ty = .u64, .lhs = insts.items(.lhs)[insts.len - 2] });
    var fault = try builder("fault");
    defer fault.deinit();
    try fault.trap();
    const fault_id = try m.addFunction(a, try fault.finish());
    var covered: std.EnumSet(ssa.Op) = .{};
    for (m.functions.items) |f| for (f.insts.items(.op)) |op| covered.insert(op);
    // A landing pad compiles, but its module needs a personality, which the tables name.
    var pads: ssa.Module = .{};
    defer pads.deinit(a);
    var caller = try builder("caller");
    defer caller.deinit();
    const returned = try caller.call(0, .u64, &.{try caller.param(0)});
    const normal = try caller.createBlock();
    const pad = try caller.createBlock();
    try caller.unwind(normal, pad);
    try caller.sealBlock(normal);
    try caller.sealBlock(pad);
    caller.switchToBlock(normal);
    try caller.ret(returned);
    caller.switchToBlock(pad);
    try caller.ret(try caller.reinterpret(try caller.caught(.cleanup), .u64));
    _ = try pads.addFunction(a, try caller.finish());
    for (pads.functions.items[0].insts.items(.op)) |op| covered.insert(op);
    try testing.expectError(error.NoUnwindTables, x.compileModule(a, &pads, .native));
    // A word of an ARM processor, here CRC32CX. `codegen/vendor.zig` makes none for x86-64, so it is refused, not
    // guessed at.
    var foreign: ssa.Module = .{};
    defer foreign.deinit(a);
    var word = try builder("arm_word");
    defer word.deinit();
    try word.ret(try word.encoded(@bitCast(@as(u32, 0x9ac05c00)), .u64, &.{ try word.param(0), try word.constU64(3) }));
    _ = try foreign.addFunction(a, try word.finish());
    for (foreign.functions.items[0].insts.items(.op)) |op| covered.insert(op);
    try testing.expectError(error.UnsupportedOp, x.compileModule(a, &foreign, .native));
    var missing = covered.complement().iterator();
    while (missing.next()) |op| debug.print("no function has {t}\n", .{op});
    try testing.expectEqual(std.EnumSet(ssa.Op).len, covered.count());
    var c = try x.compileModule(a, &m, .native);
    defer c.deinit(a);
    try expect(has(c.functionBytes(fault_id), &.{ 0x0f, 0x0b }));
    const code = c.functionBytes(id);
    for ([_]u8{ 0x58, 0x5c, 0x59, 0x5e, 0x51 }) |opcode| try expect(has(code, &.{ 0xf2, 0x0f, opcode }));
    try expect(mem.count(u8, code, "\x0f\x2e") >= 4);
    try expect(mem.count(u8, code, "\x0f\x2a") >= 2);
    try expect(mem.count(u8, code, "\x0f\x2c") >= 2);
    for ([_][]const u8{ "\x66\x0f\x74", "\x66\x0f\xd7", "\x0f\xbc", "\x49\xf7\xe2", "\x0f\xae\xf0" }) |bytes| {
        try expect(has(code, bytes));
    }
    try expect(mem.count(u8, code, "\xf0\x49\x0f\xc1") == 2);
    try expect(mem.count(u8, code, "\xf0\x49\x0f\xb1") == 4);
    try expect(mem.count(u8, code, "\x0f\x92\xc0\x0f\xb6\xc0") == 2);
    for ([_][]const u8{
        "\x0f\x94\xc0\x0f\x9b\xc4\x20\xe0", // ordered equality
        "\x0f\x95\xc0\x0f\x9a\xc4\x08\xe0", // unordered or unequal
        "\x0f\x97\xc0", "\x0f\x93\xc0", // reversed < and <=
        "\x66\x0f\x57", // negate by toggling the sign bit in XMM
        "\x44\x38\x14\x01", // scalar memchr tail
        "\x49\x8b\x02",
        "\x49\x89\x02",
        "\x49\x87\x02",
        "\x48\xf7\xd8\xf0\x49\x0f\xc1", // neg then lock xadd
        "\x4c\x21\xd9", "\x4c\x09\xd9", "\x4c\x31\xd9", // CAS loop updates
    }) |pattern| try expect(has(code, pattern));
    for ([_][]const u8{
        "\x49\x8b\x02",                     "\x49\x89\x02",         "\x49\x87\x02",
        "\x48\xf7\xd8\xf0\x49\x0f\xc1\x02", "\x4c\x01\xd0\x0f\x92", "\x4c\x29\xd0\x0f\x92",
        "\x0f\x94\xc0\x0f\x9b",             "\x0f\x95\xc0\x0f\x9a", "\x66\x0f\x2e",
        "\x48\x0f\xba\xe8\x3f",             "\xf2\x0f\x58",
    }) |seq| try expect(has(code, seq));
    for ([_]u8{ 0x21, 0x09, 0x31 }) |opcode| {
        try expect(has(code, &.{ 0x4c, opcode, 0xd9, 0xf0, 0x49, 0x0f, 0xb1, 0x0a, 0x75 }));
    }
    try expect(c.global_patches.items.len == 2 and c.extern_patches.items.len == 1);
    const global = c.global_patches.items[0];
    const thread = c.global_patches.items[1];
    try testing.expectEqual(2, thread.target.thread);
    try expect(mem.allEqual(u8, c.asBytes()[thread.word_idx..][0..x_module.thread_site], 0x90));
    const ext = c.extern_patches.items[0];
    try expect(try global.global() == 24 and ext.sym_id == sym);
    for ([_]struct { at: u32, rd: u5, op: u8 }{
        .{ .at = global.word_idx, .rd = global.rd, .op = 0x8d },
        .{ .at = ext.word_idx, .rd = ext.rd, .op = 0x8b },
    }) |site| {
        try expect(site.at >= c.fn_byte_offsets.items[id] + 3);
        const want = [7]u8{
            if (site.rd >= 8) 0x4c else 0x48,
            site.op,
            @as(u8, @intCast(site.rd & 7)) << 3 | 0x05,
            0,
            0,
            0,
            0,
        };
        try testing.expectEqualSlices(u8, &want, c.asBytes()[site.at - 3 ..][0..7]);
    }
}

test "x86 eight arguments use aligned SysV and Win64 frames and home space" {
    var m: ssa.Module = .{};
    defer m.deinit(a);
    var leaf = try Builder.init(a, "last", &@as([8]ssa.IrType, @splat(.u64)), .u64);
    defer leaf.deinit();
    leaf.switchToBlock(try leaf.createBlock());
    try leaf.sealBlock(0);
    try leaf.ret(try leaf.param(7));
    const target = try m.addFunction(a, try leaf.finish());
    var b = try builder("caller");
    defer b.deinit();
    const v = try b.param(0);
    try b.ret(try b.call(target, .u64, &@as([8]ssa.ValueId, @splat(v))));
    const caller = try m.addFunction(a, try b.finish());
    for ([_]x.CodegenMode{ .native, .native_windows }, [_]u8{ 8, 56 }) |mode, last| {
        var c = try x.compileModule(a, &m, mode);
        defer c.deinit(a);
        const frame = c.fn_frame_sizes.items[caller];
        try expect(frame >= last + 8 and frame % 16 == 0);
        const code = c.functionBytes(caller);
        try expect(mem.startsWith(u8, code, "\x55\x48\x89\xe5"));
        try expect(has(code, &.{ 0x24, last }));
        // Zero-frame leaf omits push rbp, so incoming stack args sit at rsp + 8 + last.
        try expect(!mem.startsWith(u8, c.functionBytes(target), "\x55\x48\x89\xe5"));
        try expect(has(c.functionBytes(target), &.{ 0x24, @intCast(c.fn_frame_sizes.items[target] + 8 + last) }));
    }
}

test "x86 parallel layout preserves function order and fuses single-use comparisons" {
    var m: ssa.Module = .{};
    defer m.deinit(a);
    for (0..18) |i| {
        var b = try builder("patch");
        defer b.deinit();
        try b.ret(try b.globalAddr(@intCast(i * 8)));
        _ = try m.addFunction(a, try b.finish());
    }
    const loop = try m.addFunction(a, try sumTo());
    var c = try x.compileModule(a, &m, .native);
    defer c.deinit(a);
    try expect(c.global_patches.items.len == 18);
    for (c.global_patches.items, 0..) |p, i| {
        try expect(try p.global() == i * 8);
        try expect(p.word_idx >= c.fn_byte_offsets.items[i]);
        try expect(p.word_idx + 4 <= c.fn_byte_offsets.items[i + 1]);
    }
    const loop_bytes = c.functionBytes(loop);
    const decoder = x_decode.Decoder{ .code = loop_bytes };
    const no_reg = @import("../regalloc_check.zig").NO;
    var fused_cmps: usize = 0;
    var flag_setters: usize = 0;
    var back_conds: usize = 0;
    var back_jmps: usize = 0;
    var pos: u32 = 0;
    while (pos < loop_bytes.len) {
        const step = decoder.decode(pos).?;
        if (step.kind == .jump and step.target <= pos) back_jmps += 1;
        if (step.kind == .cond and step.target <= pos) back_conds += 1;
        if (step.kind == .op and step.flags_out and step.rd == no_reg) {
            flag_setters += 1;
            if (step.next < loop_bytes.len) {
                const next = decoder.decode(step.next).?;
                if (next.kind == .cond and next.flags_in) fused_cmps += 1;
            }
        }
        pos = step.next;
    }
    // Loop rotation duplicates the header check into an entry guard and bottom latch; peephole folds `cmp r, 0`
    // into `test r, r`, fuses both with `jcc` (no 0/1 materialization), and removes the back-edge `jmp`.
    try expect(flag_setters == 2 and fused_cmps == 2 and back_conds == 1 and back_jmps == 0);
    // Direct ALU + rematerialized constants + peephole keep the rotated loop compact.
    try expect(loop_bytes.len <= 64);
}

const JitArena = @import("../jit.zig").JitArena;
const live_x86 = @import("builtin").cpu.arch == .x86_64;

fn publish(m: *ssa.Module) !JitArena {
    // JitArena.callN uses the host C ABI, including Win64 argument registers and shadow space.
    const abi: x.CodegenMode = if (@import("builtin").os.tag == .windows) .native_windows else .native;
    var image = try x.compileModule(a, m, abi);
    defer image.deinit(a);
    return JitArena.load(a, &image);
}

test "x86 live SSE2 arithmetic comparisons sqrt and integer conversions" {
    if (comptime !live_x86) return error.SkipZigTest;
    var m: ssa.Module = .{};
    defer m.deinit(a);
    const FloatOp = enum {
        fadd,
        fsub,
        fmul,
        fdiv,
        fcmp_eq,
        fcmp_ne,
        fcmp_lt,
        fcmp_le,
        fsqrt,
        fneg,
        i64_to_f64,
        f64_to_i64,
        u64_to_f64,
        f64_to_u64,
    };
    const cases = [_]struct { op: FloatOp, input: u64, expected: u64 }{
        .{ .op = .fadd, .input = @bitCast(@as(f64, 4)), .expected = @bitCast(@as(f64, 6)) },
        .{ .op = .fsub, .input = @bitCast(@as(f64, 4)), .expected = @bitCast(@as(f64, 2)) },
        .{ .op = .fmul, .input = @bitCast(@as(f64, 4)), .expected = @bitCast(@as(f64, 8)) },
        .{ .op = .fdiv, .input = @bitCast(@as(f64, 4)), .expected = @bitCast(@as(f64, 2)) },
        .{ .op = .fcmp_eq, .input = @bitCast(@as(f64, 2)), .expected = 1 },
        .{ .op = .fcmp_ne, .input = @bitCast(@as(f64, 4)), .expected = 1 },
        .{ .op = .fcmp_lt, .input = @bitCast(@as(f64, -1)), .expected = 1 },
        .{ .op = .fcmp_le, .input = @bitCast(@as(f64, 4)), .expected = 0 },
        .{ .op = .fsqrt, .input = @bitCast(@as(f64, 4)), .expected = @bitCast(@as(f64, 2)) },
        .{ .op = .fneg, .input = @bitCast(@as(f64, 4)), .expected = @bitCast(@as(f64, -4)) },
        .{ .op = .i64_to_f64, .input = @bitCast(@as(i64, -4)), .expected = @bitCast(@as(f64, -4)) },
        .{ .op = .f64_to_i64, .input = @bitCast(@as(f64, -4.75)), .expected = @bitCast(@as(i64, -4)) },
        .{ .op = .u64_to_f64, .input = 0xc000000000000000, .expected = 0x43e8000000000000 },
        .{ .op = .f64_to_u64, .input = 0x43e8000000000000, .expected = 0xc000000000000000 },
    };
    for (cases) |case| {
        errdefer debug.print("{s}\n", .{@tagName(case.op)});
        var b = try builder(@tagName(case.op));
        defer b.deinit();
        const input = try b.param(0);
        const v = try b.reinterpret(input, .f64);
        const two = try b.constTyped(.f64, @bitCast(@as(f64, 2)));
        const result = switch (case.op) {
            .fsqrt => try b.fsqrt(v),
            .fneg => try b.fneg(v),
            .i64_to_f64, .u64_to_f64 => try b.convertFloat(input, .f64, case.op == .i64_to_f64),
            .f64_to_i64, .f64_to_u64 => try b.convertFloat(v, .u64, case.op == .f64_to_i64),
            .fcmp_eq => try b.cmp(.fcmp_eq, v, two),
            .fcmp_ne => try b.cmp(.fcmp_ne, v, two),
            .fcmp_lt => try b.cmp(.fcmp_lt, v, two),
            .fcmp_le => try b.cmp(.fcmp_le, v, two),
            .fadd => try b.fadd(v, two),
            .fsub => try b.fsub(v, two),
            .fmul => try b.fmul(v, two),
            .fdiv => try b.fdiv(v, two),
        };
        try b.ret(if (b.insts.items(.ty)[result].isFloat()) try b.reinterpret(result, .u64) else result);
        _ = try m.addFunction(a, try b.finish());
    }
    var arena = try publish(&m);
    defer arena.deinit();
    for (cases, 0..) |case, i| {
        errdefer debug.print("{s}\n", .{@tagName(case.op)});
        try testing.expectEqual(case.expected, try arena.call1(@intCast(i), case.input));
    }
}

test "x86 live LOCK atomics return old values and update memory" {
    if (comptime !live_x86) return error.SkipZigTest;
    var m: ssa.Module = .{};
    defer m.deinit(a);
    const Operation = enum {
        atomic_store,
        atomic_rmw_add,
        atomic_rmw_sub,
        atomic_rmw_xchg,
        atomic_rmw_and,
        atomic_rmw_or,
        atomic_rmw_xor,
        atomic_cas,
    };
    const cases = [_]struct { op: Operation, old: u64, new: u64 }{
        .{ .op = .atomic_store, .old = 5, .new = 5 },
        .{ .op = .atomic_rmw_add, .old = 5, .new = 10 },
        .{ .op = .atomic_rmw_sub, .old = 10, .new = 8 },
        .{ .op = .atomic_rmw_xchg, .old = 8, .new = 7 },
        .{ .op = .atomic_rmw_and, .old = 7, .new = 5 },
        .{ .op = .atomic_rmw_or, .old = 5, .new = 7 },
        .{ .op = .atomic_rmw_xor, .old = 7, .new = 2 },
        .{ .op = .atomic_cas, .old = 2, .new = 5 },
        .{ .op = .atomic_cas, .old = 5, .new = 5 },
    };
    for (cases, 0..) |case, i| {
        const op = case.op;
        errdefer debug.print("{s} step {d}\n", .{ @tagName(op), i });
        var b = try builder(@tagName(op));
        defer b.deinit();
        const p = try b.param(0);
        const k = try b.constU64(5);
        const old = switch (op) {
            .atomic_store => blk: {
                try b.atomicStore(.u64, p, k);
                try b.atomicFence();
                break :blk try b.atomicLoad(.u64, p);
            },
            .atomic_rmw_add => try b.atomicRmwAdd(.u64, p, k),
            .atomic_rmw_sub => try b.atomicRmwSub(.u64, p, try b.constU64(2)),
            .atomic_rmw_xchg => try b.atomicRmwXchg(.u64, p, try b.constU64(7)),
            .atomic_rmw_and => try b.atomicRmwAnd(.u64, p, k),
            .atomic_rmw_or => try b.atomicRmwOr(.u64, p, try b.constU64(2)),
            .atomic_rmw_xor => try b.atomicRmwXor(.u64, p, k),
            .atomic_cas => try b.atomicCas(.u64, p, try b.constU64(2), k),
        };
        try b.ret(old);
        _ = try m.addFunction(a, try b.finish());
    }
    var arena = try publish(&m);
    defer arena.deinit();
    var cell: u64 = 0;
    for (cases, 0..) |case, i| {
        errdefer debug.print("{s} step {d}\n", .{ @tagName(case.op), i });
        try testing.expectEqual(case.old, try arena.call1(@intCast(i), @intFromPtr(&cell)));
        try testing.expectEqual(case.new, cell);
    }
}

test "x86 live SSE2 memchr vector boundaries scalar tail and miss" {
    if (comptime !live_x86) return error.SkipZigTest;
    var m: ssa.Module = .{};
    defer m.deinit(a);
    var b = try builder("scan");
    defer b.deinit();
    var bytes: [38]u8 = @splat(0);
    try b.ret(try b.memchr(try b.param(0), try b.constU64(255), try b.constU64(bytes.len)));
    const scan = try m.addFunction(a, try b.finish());
    var arena = try publish(&m);
    defer arena.deinit();
    for ([_]usize{ 0, 15, 16, 37 }) |i| {
        bytes[i] = 255;
        try testing.expectEqual(@as(u64, i), try arena.call1(scan, @intFromPtr(&bytes)));
        bytes[i] = 0;
    }
    try testing.expectEqual(@as(u64, math.maxInt(u64)), try arena.call1(scan, @intFromPtr(&bytes)));
}

test "x86 live eight arguments recursive call and fused cmp jcc" {
    if (comptime !live_x86) return error.SkipZigTest;
    var m: ssa.Module = .{};
    defer m.deinit(a);
    var leaf = try Builder.init(a, "decimal", &@as([8]ssa.IrType, @splat(.u64)), .u64);
    defer leaf.deinit();
    leaf.switchToBlock(try leaf.createBlock());
    try leaf.sealBlock(0);
    var value = try leaf.param(0);
    const ten = try leaf.constU64(10);
    for (1..8) |i| value = try leaf.add(try leaf.mul(value, ten), try leaf.param(@intCast(i)));
    const local = try leaf.stackAlloc(128, 128);
    try leaf.ret(try leaf.add(value, try leaf.bitAnd(local, try leaf.constU64(127))));
    const target = try m.addFunction(a, try leaf.finish());
    var b = try builder("recur");
    defer b.deinit();
    const n = try b.param(0);
    const step = try b.createBlock();
    const base = try b.createBlock();
    try b.branch(try b.cmp(.cmp_ne, n, try b.constU64(0)), step, base);
    try b.sealBlock(step);
    b.switchToBlock(step);
    const rec = try b.call(1, .u64, &.{try b.sub(n, try b.constU64(1))});
    try b.ret(try b.add(n, rec));
    try b.sealBlock(base);
    b.switchToBlock(base);
    var args: [8]ssa.ValueId = undefined;
    for (&args, 1..) |*arg, i| arg.* = try b.constU64(@intCast(i));
    try b.ret(try b.call(target, .u64, &args));
    const entry = try m.addFunction(a, try b.finish());
    var arena = try publish(&m);
    defer arena.deinit();
    try testing.expectEqual(@as(u64, 12345678), try arena.call1(entry, 0));
    try testing.expectEqual(@as(u64, 12345733), try arena.call1(entry, 10));
}

test "x86 native frames exceed IXTV1 capacity" {
    var m: ssa.Module = .{};
    defer m.deinit(a);
    var b = try builder("large");
    defer b.deinit();
    const ptr = try b.stackAlloc(65536, 16);
    try b.store64(ptr, try b.param(0), 65528);
    try b.ret(try b.load64(ptr, 65528));
    _ = try m.addFunction(a, try b.finish());
    for ([_]x.CodegenMode{ .native, .native_windows }) |mode| {
        var image = try x.compileModule(a, &m, mode);
        defer image.deinit(a);
        try expect(image.fn_frame_sizes.items[0] >= 65536);
    }
    try testing.expectError(error.FrameTooLarge, x.compileModule(a, &m, .sfi_x86_64_v1_strict));
}

test "x86 native IPRA keeps live values in caller-saved regs across leaf calls on SysV and Win64" {
    const decode = x_decode;
    for ([_]bool{ false, true }) |with_args| {
        var m: ssa.Module = .{};
        defer m.deinit(a);
        var b = try Builder.init(a, "accumulate", &.{ .u64, .u64 }, .u64);
        defer b.deinit();
        const entry = try b.createBlock();
        const loop = try b.createBlock();
        const exit = try b.createBlock();
        b.switchToBlock(entry);
        const bias = try b.param(0);
        try b.writeVar(0, entry, try b.param(1));
        try b.writeVar(1, entry, try b.constU64(0));
        try b.jump(loop);
        b.switchToBlock(loop);
        const count = try b.readVar(0, loop);
        const sum = try b.readVar(1, loop);
        const term = try b.call(1, .u64, if (with_args) &.{count} else &.{});
        const total = try b.add(sum, try b.add(bias, term));
        const next = try b.sub(count, try b.constU64(1));
        try b.writeVar(0, loop, next);
        try b.writeVar(1, loop, total);
        try b.branch(next, loop, exit);
        b.switchToBlock(exit);
        try b.ret(total);
        _ = try m.addFunction(a, try b.finish());

        var leaf = try Builder.init(a, "term", if (with_args) &.{.u64} else &.{}, .u64);
        defer leaf.deinit();
        leaf.switchToBlock(try leaf.createBlock());
        if (with_args) {
            const p = try leaf.param(0);
            try leaf.ret(try leaf.add(p, p));
        } else {
            try leaf.ret(try leaf.constU64(3));
        }
        _ = try m.addFunction(a, try leaf.finish());

        inline for ([_]x.CodegenMode{ .native, .native_windows }) |mode| {
            var ipra = try x.compileModule(a, &m, mode);
            defer ipra.deinit(a);
            var full = try x.compileFullAbi(a, &m, mode);
            defer full.deinit(a);
            const full_mask = x_module.fullCallerSaved(mode);
            const leaf_mask = decode.clobberMask(ipra.functionBytes(1), &.{}, full_mask);
            // Leaf helper leaves r9 (and rsi/r8 on SysV) untouched so IPRA keeps loop values in caller-saved regs.
            try expect(leaf_mask & (@as(u32, 1) << 9) == 0);
            if (mode == .native) {
                try expect(leaf_mask & ((@as(u32, 1) << 6) | (@as(u32, 1) << 8)) == 0);
                try expect(ipra.fn_frame_sizes.items[0] < full.fn_frame_sizes.items[0]);
            } else {
                try expect(ipra.fn_frame_sizes.items[0] <= full.fn_frame_sizes.items[0]);
            }
            try expect(ipra.functionBytes(0).len < full.functionBytes(0).len);
            if (comptime live_x86) {
                const abi: lang.CallingConvention = if (mode == .native)
                    .{ .x86_64_sysv = .{} }
                else
                    .{ .x86_64_win = .{} };
                var arena_ipra = try JitArena.load(a, &ipra);
                defer arena_ipra.deinit();
                var arena_full = try JitArena.load(a, &full);
                defer arena_full.deinit();
                const run_ipra = try arena_ipra.getFn(*const fn (u64, u64) callconv(abi) u64, 0);
                const run_full = try arena_full.getFn(*const fn (u64, u64) callconv(abi) u64, 0);
                const n: u64 = 128;
                const expected: u64 = if (with_args) n * 7 + n * (n + 1) else n * 10;
                try testing.expectEqual(expected, run_ipra(7, n));
                try testing.expectEqual(expected, run_full(7, n));
            }
        }
    }
}

test "x86 native IPRA propagates through forward call chains and stays conservative on recursion" {
    // 1. Forward chain: caller -> middle -> leaf, plus a noreturn callee.
    {
        var m: ssa.Module = .{};
        defer m.deinit(a);
        var caller = try Builder.init(a, "caller", &.{ .u64, .u64 }, .u64);
        defer caller.deinit();
        caller.switchToBlock(try caller.createBlock());
        const live = try caller.param(0);
        const arg = try caller.param(1);
        try caller.ret(try caller.add(live, try caller.call(1, .u64, &.{arg})));
        _ = try m.addFunction(a, try caller.finish());

        var middle = try Builder.init(a, "middle", &.{.u64}, .u64);
        defer middle.deinit();
        middle.switchToBlock(try middle.createBlock());
        try middle.ret(try middle.call(2, .u64, &.{try middle.param(0)}));
        _ = try m.addFunction(a, try middle.finish());

        var leaf = try Builder.init(a, "leaf", &.{.u64}, .u64);
        defer leaf.deinit();
        leaf.switchToBlock(try leaf.createBlock());
        const l0 = try leaf.param(0);
        // Keeps l0 in one register (rdi on SysV, r8 on Win64), leaving r9 free through the whole chain.
        try leaf.ret(try leaf.add(l0, l0));
        _ = try m.addFunction(a, try leaf.finish());

        var never = try Builder.init(a, "never", &.{}, .u64);
        defer never.deinit();
        never.switchToBlock(try never.createBlock());
        try never.trap();
        const never_id = try m.addFunction(a, try never.finish());

        var trap_caller = try Builder.init(a, "trap_caller", &.{.u64}, .u64);
        defer trap_caller.deinit();
        trap_caller.switchToBlock(try trap_caller.createBlock());
        const p = try trap_caller.param(0);
        const r = try trap_caller.call(never_id, .u64, &.{});
        try trap_caller.ret(try trap_caller.add(r, try trap_caller.mul(p, r)));
        _ = try m.addFunction(a, try trap_caller.finish());

        inline for ([_]x.CodegenMode{ .native, .native_windows }) |mode| {
            var ipra = try x.compileModule(a, &m, mode);
            defer ipra.deinit(a);
            var full = try x.compileFullAbi(a, &m, mode);
            defer full.deinit(a);
            try expect(ipra.fn_frame_sizes.items[0] < full.fn_frame_sizes.items[0]);
            if (comptime live_x86) {
                const abi: lang.CallingConvention = if (mode == .native)
                    .{ .x86_64_sysv = .{} }
                else
                    .{ .x86_64_win = .{} };
                var arena = try JitArena.load(a, &ipra);
                defer arena.deinit();
                const run = try arena.getFn(*const fn (u64, u64) callconv(abi) u64, 0);
                try testing.expectEqual(@as(u64, 37 + 14), run(37, 7));
            }
        }
    }
    // 2. Mutual recursion retains full ABI masks on both cycle edges.
    {
        var m: ssa.Module = .{};
        defer m.deinit(a);
        for ([_]ssa.FnId{ 1, 0 }) |other| {
            var b = try Builder.init(a, "triangular", &.{.u64}, .u64);
            defer b.deinit();
            const entry = try b.createBlock();
            const step = try b.createBlock();
            const base = try b.createBlock();
            b.switchToBlock(entry);
            const n = try b.param(0);
            try b.branch(n, step, base);
            b.switchToBlock(step);
            const prev = try b.call(other, .u64, &.{try b.sub(n, try b.constU64(1))});
            try b.ret(try b.add(n, prev));
            b.switchToBlock(base);
            try b.ret(n);
            _ = try m.addFunction(a, try b.finish());
        }
        inline for ([_]x.CodegenMode{ .native, .native_windows }) |mode| {
            var ipra = try x.compileModule(a, &m, mode);
            defer ipra.deinit(a);
            var full = try x.compileFullAbi(a, &m, mode);
            defer full.deinit(a);
            try testing.expectEqualSlices(u8, full.bytes.items, ipra.bytes.items);
            if (comptime live_x86) {
                const abi: lang.CallingConvention = if (mode == .native)
                    .{ .x86_64_sysv = .{} }
                else
                    .{ .x86_64_win = .{} };
                var arena = try JitArena.load(a, &ipra);
                defer arena.deinit();
                const run = try arena.getFn(*const fn (u64) callconv(abi) u64, 0);
                try testing.expectEqual(@as(u64, 528), run(32));
            }
        }
    }
}

test "x86 native caller saves preserve live values across cold, indirect, recursive, and mixed-ABI calls" {
    var m: ssa.Module = .{};
    defer m.deinit(a);
    // Function 0: cold callee that clobbers all volatile regs via an indirect call to function 1 (or arithmetic).
    // Give it 6 params and use all of them so it clobbers rdi, rsi, r8, r9 on SysV and r8, r9 on Win64.
    var clobber = try Builder.init(a, "clobber", &.{ .u64, .u64, .u64, .u64, .u64, .u64 }, .u64);
    defer clobber.deinit();
    clobber.switchToBlock(try clobber.createBlock());
    var acc = try clobber.param(0);
    for (1..6) |k| acc = try clobber.add(try clobber.mul(acc, try clobber.constU64(3)), try clobber.param(@intCast(k)));
    // Keep params live past intermediate ops so every caller-saved register is touched.
    for (0..6) |k| acc = try clobber.bitXor(acc, try clobber.param(@intCast(k)));
    try clobber.ret(acc);
    var clobber_fn = try clobber.finish();
    clobber_fn.attrs.cold = true;
    const cold_id = try m.addFunction(a, clobber_fn);

    // Function 1: hot loop with 7 live values calling cold_id on a cold branch and indirectly calling clobber. With 5
    // callee-saved regs (rbx, r12-r15), the remaining live values stay in caller-saved regs and save around the cold
    // call.
    var hot = try Builder.init(a, "hot", &.{ .u64, .u64, .u64, .u64, .u64, .u64 }, .u64);
    defer hot.deinit();
    const entry = try hot.createBlock();
    const head = try hot.createBlock();
    const cold_blk = try hot.createBlock();
    const latch = try hot.createBlock();
    const exit = try hot.createBlock();
    hot.switchToBlock(entry);
    var ps: [6]ssa.ValueId = undefined;
    for (&ps, 0..) |*p, i| p.* = try hot.param(@intCast(i));
    const ptr = try hot.fnPtr(cold_id);
    try hot.writeVar(0, entry, ps[0]);
    try hot.writeVar(1, entry, ps[1]);
    try hot.jump(head);

    hot.switchToBlock(head);
    const n = try hot.readVar(0, head);
    const sum = try hot.readVar(1, head);
    const step = try hot.add(
        try hot.add(sum, try hot.add(ps[2], ps[3])),
        try hot.add(ps[4], ps[5]),
    );
    try hot.writeVar(1, head, step);
    const trigger = try hot.cmp(.cmp_eq, n, try hot.constU64(2));
    try hot.branch(trigger, cold_blk, latch);

    hot.switchToBlock(cold_blk);
    const c1 = try hot.call(cold_id, .u64, &.{ ps[0], ps[1], ps[2], ps[3], ps[4], ps[5] });
    const c2 = try hot.callIndirect(ptr, .u64, &.{ c1, ps[1], ps[2], ps[3], ps[4], ps[5] });
    try hot.writeVar(1, cold_blk, try hot.add(step, c2));
    try hot.jump(latch);

    hot.switchToBlock(latch);
    const cur = try hot.readVar(1, latch);
    const next_n = try hot.sub(n, try hot.constU64(1));
    try hot.writeVar(0, latch, next_n);
    try hot.writeVar(1, latch, cur);
    try hot.branch(next_n, head, exit);

    hot.switchToBlock(exit);
    try hot.ret(try hot.add(cur, try hot.add(try hot.add(ps[2], ps[3]), try hot.add(ps[4], ps[5]))));
    const hot_id = try m.addFunction(a, try hot.finish());

    // Function 2..7: foreign Win64 callees with 5, 6, and 7 integer arguments called from SysV/Win64 callers
    // with live values across each call (verifying outgoing stack arg allocation beyond Win64's 4 GP arg regs).
    var mixed_ids: [3]ssa.FnId = undefined;
    for ([_]usize{ 5, 6, 7 }, 0..) |arity, k| {
        const pts: [7]ssa.IrType = @splat(.u64);
        var win_callee = try Builder.define(a, "win_callee", .{
            .params = pts[0..arity],
            .result = .u64,
            .convention = .win64,
        });
        defer win_callee.deinit();
        win_callee.switchToBlock(try win_callee.createBlock());
        var wsum = try win_callee.param(0);
        for (1..arity) |j| {
            wsum = try win_callee.add(
                try win_callee.mul(wsum, try win_callee.constU64(3)),
                try win_callee.param(@intCast(j)),
            );
        }
        try win_callee.ret(wsum);
        const win_id = try m.addFunction(a, try win_callee.finish());

        var mixed = try Builder.init(a, "mixed_caller", pts[0..arity], .u64);
        defer mixed.deinit();
        mixed.switchToBlock(try mixed.createBlock());
        var mp: [7]ssa.ValueId = undefined;
        for (0..arity) |j| mp[j] = try mixed.param(@intCast(j));
        const wptr = try mixed.reinterpret(try mixed.fnPtr(win_id), .win64_ptr);
        const wres = try mixed.callIndirect(wptr, .u64, mp[0..arity]);
        var live_sum = wres;
        for (0..arity) |j| live_sum = try mixed.add(live_sum, mp[j]);
        try mixed.ret(live_sum);
        mixed_ids[k] = try m.addFunction(a, try mixed.finish());
    }

    inline for ([_]x.CodegenMode{ .native, .native_windows }) |mode| {
        var code = try x.compileModule(a, &m, mode);
        defer code.deinit(a);
        if (comptime live_x86) {
            const abi: lang.CallingConvention = if (mode == .native)
                .{ .x86_64_sysv = .{} }
            else
                .{ .x86_64_win = .{} };
            var arena = try JitArena.load(a, &code);
            defer arena.deinit();
            const run_hot = try arena.getFn(*const fn (u64, u64, u64, u64, u64, u64) callconv(abi) u64, hot_id);
            const run_clobber = try arena.getFn(*const fn (u64, u64, u64, u64, u64, u64) callconv(abi) u64, cold_id);
            const c1_val = run_clobber(5, 10, 2, 3, 4, 5);
            const c2_val = run_clobber(c1_val, 10, 2, 3, 4, 5);
            // 5 iterations adding (2+3+4+5)=14 each time, plus c2_val on n==2, plus trailing 14:
            const expected_hot = 10 + 5 * 14 + c2_val + 14;
            try testing.expectEqual(expected_hot, run_hot(5, 10, 2, 3, 4, 5));
            const run5 = try arena.getFn(*const fn (u64, u64, u64, u64, u64) callconv(abi) u64, mixed_ids[0]);
            const run6 = try arena.getFn(*const fn (u64, u64, u64, u64, u64, u64) callconv(abi) u64, mixed_ids[1]);
            const run7 = try arena.getFn(
                *const fn (u64, u64, u64, u64, u64, u64, u64) callconv(abi) u64,
                mixed_ids[2],
            );
            const args = [_]u64{ 11, 22, 33, 44, 55, 66, 77 };
            var want: [3]u64 = undefined;
            for ([_]usize{ 5, 6, 7 }, 0..) |arity, k| {
                var w: u64 = args[0];
                for (1..arity) |j| w = w * 3 + args[j];
                for (0..arity) |j| w += args[j];
                want[k] = w;
            }
            try testing.expectEqual(want[0], run5(11, 22, 33, 44, 55));
            try testing.expectEqual(want[1], run6(11, 22, 33, 44, 55, 66));
            try testing.expectEqual(want[2], run7(11, 22, 33, 44, 55, 66, 77));
        }
    }
}

test "x86 native caller saves survive unwinding landing pads and r15 respects sfi and calls" {
    const decode = x_decode;
    const regalloc_check = @import("../regalloc_check.zig");
    // 1. Unwinding call with 7 params (6 values live across the call, exceeding 5 non-leaf callee-saved regs)
    //    forces caller-save store before the call and reload after the call and in the landing pad.
    {
        var m: ssa.Module = .{ .personality = 0 };
        defer m.deinit(a);
        var pers = try Builder.init(a, "pers", &.{}, .u64);
        defer pers.deinit();
        pers.switchToBlock(try pers.createBlock());
        try pers.ret(try pers.constU64(0));
        _ = try m.addFunction(a, try pers.finish());

        var cold = try Builder.init(a, "may_throw", &.{.u64}, .u64);
        defer cold.deinit();
        cold.switchToBlock(try cold.createBlock());
        try cold.ret(try cold.add(try cold.param(0), try cold.constU64(1)));
        var cold_fn = try cold.finish();
        cold_fn.attrs.cold = true;
        const cold_id = try m.addFunction(a, cold_fn);

        var b = try Builder.init(a, "unwind_saves", &.{ .u64, .u64, .u64, .u64, .u64, .u64, .u64 }, .u64);
        defer b.deinit();
        const entry = try b.createBlock();
        const loop = try b.createBlock();
        const invoke = try b.createBlock();
        const normal = try b.createBlock();
        const pad = try b.createBlock();
        b.switchToBlock(entry);
        var vals: [7]ssa.ValueId = undefined;
        for (&vals, 0..) |*v, i| v.* = try b.param(@intCast(i));
        try b.writeVar(0, entry, vals[0]);
        try b.jump(loop);
        b.switchToBlock(loop);
        const i = try b.readVar(0, loop);
        const mix = try b.add(
            try b.add(vals[1], vals[2]),
            try b.add(try b.add(vals[3], vals[4]), try b.add(vals[5], vals[6])),
        );
        const next_i = try b.sub(i, try b.constU64(1));
        try b.writeVar(0, loop, next_i);
        try b.branch(next_i, loop, invoke);
        b.switchToBlock(invoke);
        const res = try b.call(cold_id, .u64, &.{mix});
        try b.unwind(normal, pad);
        b.switchToBlock(normal);
        try b.ret(try b.add(
            res,
            try b.add(
                try b.add(vals[1], vals[2]),
                try b.add(try b.add(vals[3], vals[4]), try b.add(vals[5], vals[6])),
            ),
        ));
        b.switchToBlock(pad);
        const exc = try b.reinterpret(try b.caught(.cleanup), .u64);
        try b.ret(try b.add(
            exc,
            try b.add(
                try b.add(vals[1], vals[2]),
                try b.add(try b.add(vals[3], vals[4]), try b.add(vals[5], vals[6])),
            ),
        ));
        const id = try m.addFunction(a, try b.finish());

        var code = try x.compileModule(a, &m, .native);
        defer code.deinit(a);
        try expect(code.unwind.pads and code.unwind.entries.len == 3);
        const bytes = code.functionBytes(id);
        const decoder = decode.Decoder{ .code = bytes };
        // Verify at least one caller-saved GPR (rcx=1, rdx=2, rsi=6, rdi=7, r8=8, r9=9) is saved before the call
        // and reloaded both on the normal return path (before its ret) and in the landing pad (after that ret).
        var call_pos: u32 = 0;
        var normal_ret_pos: u32 = 0;
        var saved_slot: ?struct { reg: u8, disp: i64 } = null;
        var normal_reload = false;
        var pad_reload = false;
        var pos: u32 = 0;
        while (pos < bytes.len) {
            const step = decoder.decode(pos).?;
            if (step.kind == .call) call_pos = pos;
            if (call_pos != 0 and normal_ret_pos == 0 and step.kind == .ret) normal_ret_pos = pos;
            if (call_pos == 0 and step.kind == .store and step.base == regalloc_check.SP and
                (step.a == 1 or step.a == 2 or step.a == 6 or step.a == 7 or step.a == 8 or step.a == 9))
            {
                saved_slot = .{ .reg = step.a, .disp = step.disp };
            }
            if (call_pos != 0 and step.kind == .load and step.base == regalloc_check.SP) {
                if (saved_slot) |s| {
                    if (step.rd == s.reg and step.disp == s.disp) {
                        if (normal_ret_pos == 0) normal_reload = true else pad_reload = true;
                    }
                }
            }
            pos = step.next;
        }
        try expect(call_pos != 0 and normal_ret_pos != 0 and saved_slot != null and normal_reload and pad_reload);
        if (comptime live_x86) {
            try testing.expectError(error.NoUnwindTables, JitArena.load(a, &code));
        }
    }
    // 2. Native leaf without SFI ops allocates r15 under pressure; leaf with SFI ops and any non-leaf
    //    (e.g. caller calling a callee with SFI ops) never write r15.
    const R15Case = enum { leaf_plain, leaf_sfi, caller_to_sfi };
    for (std.enums.values(R15Case)) |case| {
        var m: ssa.Module = .{};
        defer m.deinit(a);
        var sfi_callee = try Builder.init(a, "sfi_callee", &.{.u64}, .u64);
        defer sfi_callee.deinit();
        sfi_callee.switchToBlock(try sfi_callee.createBlock());
        try sfi_callee.ret(try sfi_callee.sfiLoad64(try sfi_callee.param(0)));
        const callee_id = try m.addFunction(a, try sfi_callee.finish());

        const pts: [13]ssa.IrType = @splat(.u64);
        var b = try Builder.init(a, "pressure", &pts, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        var vs: [13]ssa.ValueId = undefined;
        for (&vs, 0..) |*v, idx| v.* = try b.param(@intCast(idx));
        var sum = switch (case) {
            .leaf_plain => try b.add(vs[0], vs[1]),
            .leaf_sfi => try b.sfiLoad64(vs[0]),
            .caller_to_sfi => try b.call(callee_id, .u64, &.{vs[0]}),
        };
        for (vs) |v| sum = try b.add(sum, v);
        for (vs) |v| sum = try b.bitXor(sum, v);
        try b.ret(sum);
        const fn_id = try m.addFunction(a, try b.finish());

        var code = try x.compileModule(a, &m, .native);
        defer code.deinit(a);
        const bytes = code.functionBytes(fn_id);
        const decoder = decode.Decoder{ .code = bytes };
        var writes_r15 = false;
        var pos: u32 = 0;
        while (pos < bytes.len) {
            const step = decoder.decode(pos).?;
            if (step.rd == 15 or step.rd2 == 15) writes_r15 = true;
            pos = step.next;
        }
        try testing.expectEqual(case == .leaf_plain, writes_r15);
    }
}

test "x86 encoded 128-bit SSE ops lower, verify under baseline/AVX2/AVX-512/spills, and execute" {
    const CpuFeatures = @import("../../cpu_features.zig").CpuFeatures;
    const x86_decode = x_decode;
    const regalloc_check = @import("../regalloc_check.zig");
    const builtin = @import("builtin");

    const sha256rnds2 = (ssa.Encoded.X86{ .kind = .op_0f38_xmm0, .opcode = 0xcb, .onto = true }).encode();
    const sha256msg1 = (ssa.Encoded.X86{ .kind = .op_0f38, .opcode = 0xcc, .onto = true }).encode();
    const sha256msg2 = (ssa.Encoded.X86{ .kind = .op_0f38, .opcode = 0xcd, .onto = true }).encode();
    const aesenc = (ssa.Encoded.X86{ .kind = .op_66_0f38, .opcode = 0xdc, .onto = true }).encode();
    const aesimc = (ssa.Encoded.X86{ .kind = .op_66_0f38, .opcode = 0xdb, .onto = false }).encode();
    const pshufb = (ssa.Encoded.X86{ .kind = .op_66_0f38, .opcode = 0x00, .onto = true }).encode();
    const packssdw = (ssa.Encoded.X86{ .kind = .op_66_0f, .opcode = 0x6b, .onto = true }).encode();
    const pavgb = (ssa.Encoded.X86{ .kind = .op_66_0f, .opcode = 0xe0, .onto = true }).encode();

    // 1. Encoded.X86 validation + Decoder.given unit checks (exact match + negative controls).
    {
        const bad_words = [_]u32{
            1 | (@as(u32, 1) << 21) | (@as(u32, 0xcb) << 24), // op_0f38 + sha256rnds2 (missing implicit xmm0)
            1 | (@as(u32, 2) << 21) | (@as(u32, 0xcc) << 24), // op_0f38_xmm0 + sha256msg1
            1 | (@as(u32, 4) << 21) | (@as(u32, 0x79) << 24), // extrq (partial result)
            0 | (@as(u32, 4) << 21) | (@as(u32, 0x5b) << 24), // cvtps2dq (MXCSR-dependent)
            0 | (@as(u32, 3) << 21) | (@as(u32, 0xdc) << 24), // aesenc with onto=false
            0xce80_0000, // ARM64 XAR base word
        };
        for (bad_words) |raw| {
            try testing.expectEqual(@as(?ssa.Encoded.X86, null), ssa.Encoded.X86.decode(@bitCast(raw)));
        }

        // `sha256rnds2 xmm4, xmm5` (`0F 38 CB E5`): reads rm (xmm5), implicit xmm0, and tied rd (xmm4) with .pick3.
        const s_rnds = (x86_decode.Decoder{ .code = &.{ 0x0f, 0x38, 0xcb, 0xe5 } }).given(0, sha256rnds2, 2, false).?;
        try testing.expectEqual(regalloc_check.FP + 4, s_rnds.rd);
        try testing.expectEqual(regalloc_check.FP + 5, s_rnds.a);
        try testing.expectEqual(regalloc_check.FP + 0, s_rnds.b);
        try testing.expectEqual(regalloc_check.FP + 4, s_rnds.c);
        try testing.expectEqual(regalloc_check.Order.pick3, s_rnds.order);
        // `aesenc xmm8, xmm9` (`66 45 0F 38 DC C1`) with REX.R + REX.B and .arith role ordering.
        const s_aes = (x86_decode.Decoder{ .code = &.{ 0x66, 0x45, 0x0f, 0x38, 0xdc, 0xc1 } }).given(
            0,
            aesenc,
            1,
            false,
        ).?;
        try testing.expectEqual(regalloc_check.FP + 8, s_aes.rd);
        try testing.expectEqual(regalloc_check.FP + 9, s_aes.a);
        try testing.expectEqual(regalloc_check.FP + 8, s_aes.b);
        try testing.expectEqual(regalloc_check.NO, s_aes.c);
        try testing.expectEqual(regalloc_check.Order.arith, s_aes.order);
        // `aesimc xmm4, xmm9` (`66 41 0F 38 DB E1`) non-tied (`onto == false`).
        const s_imc = (x86_decode.Decoder{ .code = &.{ 0x66, 0x41, 0x0f, 0x38, 0xdb, 0xe1 } }).given(
            0,
            aesimc,
            1,
            false,
        ).?;
        try testing.expectEqual(regalloc_check.FP + 4, s_imc.rd);
        try testing.expectEqual(regalloc_check.FP + 9, s_imc.a);
        try testing.expectEqual(regalloc_check.NO, s_imc.b);
        try testing.expectEqual(regalloc_check.NO, s_imc.c);
        // Reject wrong opcode, missing 0x66, memory ModRM, REX.W=1, wrong source count, words=true, and ARM64 word.
        try testing.expectEqual(
            @as(?regalloc_check.Step, null),
            (x86_decode.Decoder{ .code = &.{ 0x0f, 0x38, 0xcc, 0xe5 } }).given(0, sha256rnds2, 2, false),
        );
        try testing.expectEqual(
            @as(?regalloc_check.Step, null),
            (x86_decode.Decoder{ .code = &.{ 0x0f, 0x38, 0xdc, 0xe5 } }).given(0, aesenc, 1, false),
        );
        try testing.expectEqual(
            @as(?regalloc_check.Step, null),
            (x86_decode.Decoder{ .code = &.{ 0x0f, 0x38, 0xcb, 0x05 } }).given(0, sha256rnds2, 2, false),
        );
        try testing.expectEqual(
            @as(?regalloc_check.Step, null),
            (x86_decode.Decoder{ .code = &.{ 0x48, 0x0f, 0x38, 0xcb, 0xe5 } }).given(0, sha256rnds2, 2, false),
        );
        try testing.expectEqual(
            @as(?regalloc_check.Step, null),
            (x86_decode.Decoder{ .code = &.{ 0x0f, 0x38, 0xcb, 0xe5 } }).given(0, sha256rnds2, 1, false),
        );
        try testing.expectEqual(
            @as(?regalloc_check.Step, null),
            (x86_decode.Decoder{ .code = &.{ 0x0f, 0x38, 0xcb, 0xe5 } }).given(0, sha256rnds2, 2, true),
        );
        try testing.expectEqual(
            @as(?regalloc_check.Step, null),
            (x86_decode.Decoder{ .code = &.{ 0x0f, 0x38, 0xcb, 0xe5 } }).given(
                0,
                @bitCast(@as(u32, 0x5e004001)),
                2,
                false,
            ),
        );
    }

    // 2. Mutation test: swapping tied operands on `.vonto1` (`packssdw`) or `.vonto2` (`sha256rnds2`) is caught by
    //    `regalloc_check` with `error.WrongAllocation`.
    {
        const SwapKind = enum { onto1_ab, onto2_ab, onto2_ac, onto2_bc };
        const SwapWitness = struct {
            w: x86_decode.Witness = .{ .see = see },
            swap_kind: SwapKind,
            caught: bool = false,

            fn see(w: *x86_decode.Witness, in: regalloc_check.Input, isa: x86_decode.Decoder) void {
                const self: *@This() = @fieldParentPtr("w", w);
                const Mut = struct {
                    base: x86_decode.Decoder,
                    swap_kind: SwapKind,

                    pub fn decode(d: @This(), pos: u32) ?regalloc_check.Step {
                        return d.base.decode(pos);
                    }

                    pub fn given(
                        d: @This(),
                        pos: u32,
                        code: ssa.Encoded,
                        sources: u8,
                        words: bool,
                    ) ?regalloc_check.Step {
                        var s = d.base.given(pos, code, sources, words) orelse return null;
                        switch (d.swap_kind) {
                            .onto1_ab => if (s.order == .arith) mem.swap(u8, &s.a, &s.b),
                            .onto2_ab => if (s.order == .pick3) mem.swap(u8, &s.a, &s.b),
                            .onto2_ac => if (s.order == .pick3) mem.swap(u8, &s.a, &s.c),
                            .onto2_bc => if (s.order == .pick3) mem.swap(u8, &s.b, &s.c),
                        }
                        return s;
                    }
                };
                var arena = std.heap.ArenaAllocator.init(a);
                defer arena.deinit();
                const res = regalloc_check.For(Mut).prove(
                    arena.allocator(),
                    in,
                    .{ .base = isa, .swap_kind = self.swap_kind },
                );
                if (res == error.WrongAllocation) self.caught = true;
            }
        };
        for ([_]SwapKind{ .onto1_ab, .onto2_ab, .onto2_ac, .onto2_bc }) |sk| {
            var m: ssa.Module = .{};
            defer m.deinit(a);
            var b = try Builder.init(a, "swap_check", &.{ .ptr, .ptr }, .void);
            defer b.deinit();
            b.switchToBlock(try b.createBlock());
            const sp = try b.param(0);
            const dp = try b.param(1);
            const v0 = try b.load128(.u8x16, sp, 0);
            const v1 = try b.load128(.u8x16, sp, 16);
            const v2 = try b.load128(.u8x16, sp, 32);
            const out = if (sk == .onto1_ab)
                try b.encoded(packssdw, .u8x16, &.{ v0, v1 })
            else
                try b.encoded(sha256rnds2, .u8x16, &.{ v0, v1, v2 });
            try b.store128(dp, out, 0);
            try b.ret(null);
            _ = try m.addFunction(a, try b.finish());

            var sw: SwapWitness = .{ .swap_kind = sk };
            x86_decode.witness = &sw.w;
            defer x86_decode.witness = null;
            var compiled = try x.compileModule(a, &m, .native);
            compiled.deinit(a);
            try expect(sw.caught);
        }
    }

    // 3. Compile & formally verify (`regalloc_check`) under baseline SSE2, AVX2, AVX-512 (32 regs -> xmm16..31
    //    staging), aliased operands, and spilled memory homes (live across a call) on both SysV and Win64.
    const cpus = [_]CpuFeatures{
        .{},
        .{ .ssse3 = true, .sse4_1 = true, .avx = true, .avx2 = true },
        .{
            .ssse3 = true,
            .sse4_1 = true,
            .avx = true,
            .avx2 = true,
            .avx512f = true,
            .avx512bw = true,
            .avx512dq = true,
            .avx512vl = true,
        },
    };
    const modes = [_]x.CodegenMode{ .native, .native_windows };
    for (cpus) |cpu| {
        for (modes) |mode| {
            var m: ssa.Module = .{};
            defer m.deinit(a);
            var nop_fn = try Builder.init(a, "clobber", &.{}, .void);
            defer nop_fn.deinit();
            nop_fn.switchToBlock(try nop_fn.createBlock());
            try nop_fn.ret(null);
            const clobber_id = try m.addFunction(a, try nop_fn.finish());

            // High-pressure leaf function with 18 live vectors across encoded ops so AVX-512 MUST allocate
            // `xmm16..xmm21` for encoded operands and emit EVEX staging moves to/from `xmm0..xmm2`.
            var b = try Builder.init(a, "sse_all", &.{ .ptr, .ptr }, .void);
            defer b.deinit();
            b.switchToBlock(try b.createBlock());
            const src_p = try b.param(0);
            const dst_p = try b.param(1);
            var vs: [18]ssa.ValueId = undefined;
            for (&vs, 0..) |*v, idx| v.* = try b.load128(.u8x16, src_p, @intCast(idx * 16));
            var acc = try b.encoded(sha256msg1, .u8x16, &.{ vs[0], vs[1] });
            acc = try b.encoded(sha256msg2, .u8x16, &.{ acc, vs[2] });
            acc = try b.encoded(sha256rnds2, .u8x16, &.{ acc, vs[3], vs[4] });
            // Aliased operands (`dst == src0 == src1`).
            acc = try b.encoded(sha256rnds2, .u8x16, &.{ acc, acc, acc });
            const a1 = try b.encoded(aesimc, .u8x16, &.{vs[5]});
            acc = try b.encoded(aesenc, .u8x16, &.{ acc, a1 });
            acc = try b.encoded(pshufb, .u8x16, &.{ acc, vs[6] });
            acc = try b.encoded(packssdw, .u8x16, &.{ acc, vs[7] });
            acc = try b.encoded(pavgb, .u8x16, &.{ acc, vs[8] });
            // Consume every remaining live vector in encoded ops so at least 6 encoded operands live in xmm16..31.
            for (9..18) |idx| acc = try b.encoded(sha256rnds2, .u8x16, &.{ vs[idx], acc, vs[idx - 9] });
            try b.store128(dst_p, acc, 0);
            try b.ret(null);
            const fn_id = try m.addFunction(a, try b.finish());

            // Separate spill-across-call function to force memory-homed operands for `aesimc` and `sha256rnds2`.
            var sb = try Builder.init(a, "sse_spill", &.{ .ptr, .ptr }, .void);
            defer sb.deinit();
            sb.switchToBlock(try sb.createBlock());
            const ssp = try sb.param(0);
            const sdp = try sb.param(1);
            const sv0 = try sb.load128(.u8x16, ssp, 0);
            const sv1 = try sb.load128(.u8x16, ssp, 16);
            const sv2 = try sb.load128(.u8x16, ssp, 32);
            _ = try sb.call(clobber_id, .void, &.{});
            const sp1 = try sb.encoded(aesimc, .u8x16, &.{sv2});
            const sp2 = try sb.encoded(sha256rnds2, .u8x16, &.{ sv0, sv1, sp1 });
            try sb.store128(sdp, sp2, 0);
            try sb.ret(null);
            const spill_id = try m.addFunction(a, try sb.finish());

            var compiled = try x.compileModuleFor(a, &m, mode, cpu);
            defer compiled.deinit(a);
            const bytes = compiled.functionBytes(fn_id);
            const spill_bytes = compiled.functionBytes(spill_id);
            // SHA-NI instructions have no VEX encoding and always emit legacy `0F 38 CB/CC/CD`.
            try expect(has(bytes, &.{ 0x0f, 0x38, 0xcb }));
            try expect(has(bytes, &.{ 0x0f, 0x38, 0xcc }));
            try expect(has(bytes, &.{ 0x0f, 0x38, 0xcd }));
            try expect(has(spill_bytes, &.{ 0x0f, 0x38, 0xcb }));
            if (cpu.avx) {
                // Under AVX, `66 0F 38` and `66 0F` ops emit 128-bit VEX
                // (`vaesenc`/`vaesimc`/`vpshufb`/`vpackssdw`/`vpavgb`) with zero legacy SSE fallback for those opcodes.
                try expect(!has(bytes, &.{ 0x0f, 0x38, 0xdc }));
                try expect(!has(bytes, &.{ 0x0f, 0x38, 0xdb }));
                try expect(!has(bytes, &.{ 0x0f, 0x38, 0x00 }));
                try expect(!has(bytes, &.{ 0x0f, 0x6b }));
                try expect(!has(bytes, &.{ 0x0f, 0xe0 }));
                try expect(!has(spill_bytes, &.{ 0x0f, 0x38, 0xdb }));
                const dec = x86_decode.Decoder{ .code = bytes };
                for ([_]struct { ssa.Encoded, u8 }{
                    .{ aesenc, 1 },
                    .{ aesimc, 1 },
                    .{ pshufb, 1 },
                    .{ packssdw, 1 },
                    .{ pavgb, 1 },
                }) |wanted| {
                    var found_vex = false;
                    for (0..bytes.len) |off| {
                        if (bytes[off] != 0xc4 and bytes[off] != 0xc5) continue;
                        if (dec.given(@intCast(off), wanted[0], wanted[1], false) != null) {
                            found_vex = true;
                            break;
                        }
                    }
                    try expect(found_vex);
                }
            } else {
                try expect(has(bytes, &.{ 0x0f, 0x38, 0xdc }));
                try expect(has(bytes, &.{ 0x0f, 0x38, 0xdb }));
                try expect(has(bytes, &.{ 0x0f, 0x38, 0x00 }));
                try expect(has(bytes, &.{ 0x0f, 0x6b }));
                try expect(has(bytes, &.{ 0x0f, 0xe0 }));
                try expect(has(spill_bytes, &.{ 0x0f, 0x38, 0xdb }));
            }
            // Confirm AVX-512 actually allocates xmm16..31 and emits decoded EVEX staging moves to/from xmm0..2.
            if (cpu.avx512vl) {
                const dec = x86_decode.Decoder{ .code = bytes };
                var saw_evex_stage = false;
                for (0..bytes.len) |off| {
                    if (bytes[off] != 0x62) continue;
                    const step = dec.decode(@intCast(off)) orelse continue;
                    if (step.kind != .move) continue;
                    const hi_to_lo = step.a >= regalloc_check.FP + 16 and step.rd >= regalloc_check.FP and
                        step.rd <= regalloc_check.FP + 2;
                    const lo_to_hi = step.rd >= regalloc_check.FP + 16 and step.a >= regalloc_check.FP and
                        step.a <= regalloc_check.FP + 2;
                    if (hi_to_lo or lo_to_hi) {
                        saw_evex_stage = true;
                        break;
                    }
                }
                try expect(saw_evex_stage);
            }
        }
    }

    // 4. Live host JIT execution of baseline SSE2 (`packssdw`, `pavgb`, aliased `packssdw(x, x)`) and SSSE3 (`pshufb`).
    if (comptime builtin.cpu.arch == .x86_64 and builtin.os.tag == .linux) {
        const host = CpuFeatures.native();
        var m: ssa.Module = .{};
        defer m.deinit(a);
        var b = try Builder.init(a, "exec_sse", &.{ .ptr, .ptr, .ptr }, .void);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const pa = try b.param(0);
        const pb = try b.param(1);
        const po = try b.param(2);
        const va = try b.load128(.u8x16, pa, 0);
        const vb = try b.load128(.u8x16, pb, 0);
        try b.store128(po, try b.encoded(packssdw, .u8x16, &.{ va, vb }), 0);
        try b.store128(
            po,
            try b.encoded(pavgb, .u8x16, &.{ try b.load128(.u8x16, pa, 16), try b.load128(.u8x16, pb, 16) }),
            16,
        );
        try b.store128(po, try b.encoded(packssdw, .u8x16, &.{ va, va }), 32);
        if (host.ssse3) {
            try b.store128(
                po,
                try b.encoded(pshufb, .u8x16, &.{ try b.load128(.u8x16, pa, 32), try b.load128(.u8x16, pb, 32) }),
                48,
            );
        }
        try b.ret(null);
        const exec_id = try m.addFunction(a, try b.finish());

        var compiled = try x.compileModuleFor(a, &m, .native, host);
        defer compiled.deinit(a);
        var arena = try JitArena.load(a, &compiled);
        defer arena.deinit();
        const run = try arena.getFn(*const fn ([*]const u8, [*]const u8, [*]u8) callconv(.c) void, exec_id);

        var in_a: [48]u8 align(16) = @splat(0);
        var in_b: [48]u8 align(16) = @splat(0);
        var out_buf: [64]u8 align(16) = @splat(0);
        const i32_a = [_]i32{ 10, -20, 40000, -40000 };
        const i32_b = [_]i32{ 1, 2, 3, 4 };
        @memcpy(in_a[0..16], mem.asBytes(&i32_a));
        @memcpy(in_b[0..16], mem.asBytes(&i32_b));
        @memset(in_a[16..32], 10);
        @memset(in_b[16..32], 20);
        for (0..16) |idx| {
            in_a[32 + idx] = @intCast(idx);
            in_b[32 + idx] = @intCast(15 - idx);
        }
        run(&in_a, &in_b, &out_buf);
        const want_pack = [_]i16{ 10, -20, 32767, -32768, 1, 2, 3, 4 };
        try testing.expectEqualSlices(u8, mem.asBytes(&want_pack), out_buf[0..16]);
        try testing.expectEqualSlices(u8, &@as([16]u8, @splat(15)), out_buf[16..32]);
        const want_alias = [_]i16{ 10, -20, 32767, -32768, 10, -20, 32767, -32768 };
        try testing.expectEqualSlices(u8, mem.asBytes(&want_alias), out_buf[32..48]);
        if (host.ssse3) {
            try testing.expectEqualSlices(
                u8,
                &[_]u8{ 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0 },
                out_buf[48..64],
            );
        }
    }
}

const ShuffleCounts = struct {
    sse_pshufd: usize = 0,
    vex_vpshufd: usize = 0,
    evex_vpshufd_hi: usize = 0,
    sse_palignr: usize = 0,
    vex_vpalignr: usize = 0,
    evex_vpalignr: usize = 0,
    evex_vpalignr_hi: usize = 0,
    sse2_psrldq: usize = 0,
};

fn scanShuffleWindowInsns(bytes: []const u8) !ShuffleCounts {
    const x86_decode = x_decode;
    const FP = @import("../regalloc_check.zig").FP;
    const dec = x86_decode.Decoder{ .code = bytes };
    var out: ShuffleCounts = .{};
    var pos: u32 = 0;
    while (pos < bytes.len) {
        const s = dec.decode(pos) orelse return error.UndecodableInstruction;
        const insn = bytes[pos..s.next];
        const uses_hi = (s.rd >= FP + 16 and s.rd < FP + 32) or
            (s.a >= FP + 16 and s.a < FP + 32) or
            (s.b >= FP + 16 and s.b < FP + 32);
        if (insn[0] == 0x62 and insn.len >= 6) {
            const map = insn[1] & 3;
            const pp = insn[2] & 3;
            const op = insn[4];
            if (map == 1 and pp == 1 and op == 0x70 and uses_hi) out.evex_vpshufd_hi += 1;
            if (map == 3 and pp == 1 and op == 0x0f) {
                out.evex_vpalignr += 1;
                if (uses_hi) out.evex_vpalignr_hi += 1;
            }
        } else if (insn[0] == 0xc4 and insn.len >= 5) {
            const map = insn[1] & 0x1f;
            const pp = insn[2] & 3;
            const op = insn[3];
            if (map == 1 and pp == 1 and op == 0x70) out.vex_vpshufd += 1;
            if (map == 3 and pp == 1 and op == 0x0f) out.vex_vpalignr += 1;
        } else if (insn[0] == 0xc5 and insn.len >= 4) {
            if ((insn[1] & 3) == 1 and insn[2] == 0x70) out.vex_vpshufd += 1;
        } else if (insn[0] == 0x66 and insn.len >= 4) {
            const off: usize = if ((insn[1] & 0xf0) == 0x40) 2 else 1;
            if (off + 2 <= insn.len and insn[off] == 0x0f) {
                if (insn[off + 1] == 0x70) out.sse_pshufd += 1;
                if (insn[off + 1] == 0x73 and off + 3 <= insn.len and ((insn[off + 2] >> 3) & 7) == 3) {
                    out.sse2_psrldq += 1;
                }
                if (insn[off + 1] == 0x3a and off + 3 <= insn.len and insn[off + 2] == 0x0f) out.sse_palignr += 1;
            }
        }
        pos = s.next;
    }
    return out;
}

test "x86 vshuf_u32x4 and vwindow validate immediates and lower across SSE2/SSSE3/AVX2/AVX-512" {
    const CpuFeatures = @import("../../cpu_features.zig").CpuFeatures;

    // Reject malformed `vwindow` width (!= 16) and dynamic or out-of-range `vshuf_u32x4` immediates.
    try testing.expectEqual(
        @as(?ssa.VectorOp, null),
        ssa.VectorOp.decode((ssa.VectorOp.Turn{ .width = 32, .by = 17 }).encode(.vwindow)),
    );
    {
        var b = try Builder.init(a, "bad_imm", &.{ .ptr, .u64 }, .void);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const v = try b.load128(.u8x16, try b.param(0), 0);
        try testing.expectError(error.InvalidNeonOperands, b.v128(.vshuf_u32x4, v, try b.param(1)));
        try testing.expectError(error.InvalidNeonOperands, b.v128(.vshuf_u32x4, v, try b.constU64(256)));
    }
    {
        // Construct malformed IR directly and verify `validateFunc` rejects dynamic / >255 `vshuf_u32x4` immediates.
        var b = try Builder.init(a, "bad_val", &.{ .ptr, .u64 }, .void);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const p = try b.param(0);
        const dyn = try b.param(1);
        const v = try b.load128(.u8x16, p, 0);
        const s = try b.v128(.vshuf_u32x4, v, try b.constU64(0x0e));
        try b.store128(p, s, 0);
        try b.ret(null);
        var f = try b.finish();
        defer f.deinit(a);
        f.insts.items(.rhs)[s] = dyn;
        try testing.expectError(error.TypeMismatch, ssa.validateFunc(a, &f, null));
    }

    const cpus = [_]CpuFeatures{
        .{}, // baseline SSE2
        .{ .ssse3 = true }, // SSSE3 only (legacy palignr + pshufd)
        .{ .ssse3 = true, .sse4_1 = true, .avx = true, .avx2 = true }, // AVX2 (VEX vpalignr + vpshufd)
        .{ .ssse3 = true, .sse4_1 = true, .avx = true, .avx2 = true, .avx512f = true, .avx512vl = true }, // EVEX no BW
        .{
            .ssse3 = true,
            .sse4_1 = true,
            .avx = true,
            .avx2 = true,
            .avx512f = true,
            .avx512bw = true,
            .avx512vl = true,
        }, // EVEX + BW
    };
    for (cpus) |cpu| {
        for ([_]x.CodegenMode{ .native, .native_windows }) |mode| {
            var m: ssa.Module = .{};
            defer m.deinit(a);
            var nop_fn = try Builder.init(a, "clobber", &.{}, .void);
            defer nop_fn.deinit();
            nop_fn.switchToBlock(try nop_fn.createBlock());
            try nop_fn.ret(null);
            const clobber_id = try m.addFunction(a, try nop_fn.finish());

            var b = try Builder.init(a, "shuf_win_all", &.{ .ptr, .ptr }, .void);
            defer b.deinit();
            b.switchToBlock(try b.createBlock());
            const sp = try b.param(0);
            const dp = try b.param(1);
            var vs: [18]ssa.ValueId = undefined;
            for (&vs, 0..) |*v, idx| v.* = try b.load128(.u8x16, sp, @intCast(idx * 16));
            var sh: [18]ssa.ValueId = undefined;
            for (&sh, 0..) |*s, idx| {
                const imm: u64 = if (idx == 0) 0x0e else (@as(u64, idx * 17) & 0xff);
                s.* = try b.v128(.vshuf_u32x4, vs[idx], try b.constU64(imm));
            }
            var acc = try b.window(sh[0], sh[1], 4);
            acc = try b.window(acc, acc, 8);
            for (2..18) |idx| {
                acc = try b.window(acc, sh[idx], @intCast((idx % 15) + 1));
            }
            try b.store128(dp, acc, 0);
            try b.ret(null);
            const fn_id = try m.addFunction(a, try b.finish());

            // Spilled operands live across a call.
            var sb = try Builder.init(a, "shuf_win_spill", &.{ .ptr, .ptr }, .void);
            defer sb.deinit();
            sb.switchToBlock(try sb.createBlock());
            const ssp = try sb.param(0);
            const sdp = try sb.param(1);
            const sv0 = try sb.load128(.u8x16, ssp, 0);
            const sv1 = try sb.load128(.u8x16, ssp, 16);
            _ = try sb.call(clobber_id, .void, &.{});
            const s0 = try sb.v128(.vshuf_u32x4, sv0, try sb.constU64(0xb1));
            const s1 = try sb.window(s0, sv1, 4);
            try sb.store128(sdp, s1, 0);
            try sb.ret(null);
            _ = try m.addFunction(a, try sb.finish());

            var compiled = try x.compileModuleFor(a, &m, mode, cpu);
            defer compiled.deinit(a);
            const counts = try scanShuffleWindowInsns(compiled.functionBytes(fn_id));
            if (cpu.avx) {
                try testing.expectEqual(@as(usize, 0), counts.sse_palignr);
                try testing.expectEqual(@as(usize, 0), counts.sse_pshufd);
                try testing.expectEqual(@as(usize, 0), counts.sse2_psrldq);
                try expect(counts.vex_vpshufd > 0 or counts.evex_vpshufd_hi > 0);
                if (cpu.avx512vl) {
                    try expect(counts.evex_vpshufd_hi > 0);
                    if (cpu.avx512bw) {
                        try expect(counts.evex_vpalignr_hi > 0);
                    } else {
                        try testing.expectEqual(@as(usize, 0), counts.evex_vpalignr);
                        try expect(counts.vex_vpalignr > 0);
                    }
                } else {
                    try expect(counts.vex_vpalignr > 0);
                }
            } else if (cpu.ssse3) {
                try expect(counts.sse_palignr > 0);
                try expect(counts.sse_pshufd > 0);
                try testing.expectEqual(@as(usize, 0), counts.sse2_psrldq);
            } else {
                try expect(counts.sse_pshufd > 0);
                try expect(counts.sse2_psrldq > 0);
                try testing.expectEqual(@as(usize, 0), counts.sse_palignr);
            }
        }
    }
}

test "x86 vwindow palignr/vpalignr catches swapped lo/hi operands in regalloc_check" {
    const CpuFeatures = @import("../../cpu_features.zig").CpuFeatures;
    const x86_decode = x_decode;
    const regalloc_check = @import("../regalloc_check.zig");

    for ([_]CpuFeatures{ .{ .ssse3 = true }, .{ .ssse3 = true, .avx = true } }) |cpu| {
        const SwapWitness = struct {
            w: x86_decode.Witness = .{ .see = see },
            caught: bool = false,

            fn see(w: *x86_decode.Witness, in: regalloc_check.Input, isa: x86_decode.Decoder) void {
                const self: *@This() = @fieldParentPtr("w", w);
                const Mut = struct {
                    base: x86_decode.Decoder,

                    pub fn decode(d: @This(), pos: u32) ?regalloc_check.Step {
                        var s = d.base.decode(pos) orelse return null;
                        if (s.order == .arith and s.a >= regalloc_check.FP and s.b >= regalloc_check.FP) {
                            mem.swap(u8, &s.a, &s.b);
                        }
                        return s;
                    }
                };
                var arena = std.heap.ArenaAllocator.init(a);
                defer arena.deinit();
                const res = regalloc_check.For(Mut).prove(arena.allocator(), in, .{ .base = isa });
                if (res == error.WrongAllocation) self.caught = true;
            }
        };
        var m: ssa.Module = .{};
        defer m.deinit(a);
        var b = try Builder.init(a, "win_swap", &.{ .ptr, .ptr }, .void);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const sp = try b.param(0);
        const dp = try b.param(1);
        const v0 = try b.load128(.u8x16, sp, 0);
        const v1 = try b.load128(.u8x16, sp, 16);
        try b.store128(dp, try b.window(v0, v1, 4), 0);
        try b.ret(null);
        _ = try m.addFunction(a, try b.finish());

        var sw: SwapWitness = .{};
        x86_decode.witness = &sw.w;
        defer x86_decode.witness = null;
        var compiled = try x.compileModuleFor(a, &m, .native, cpu);
        compiled.deinit(a);
        try expect(sw.caught);
    }
}

test "x86 vshuf_u32x4 and vwindow live JIT execution matches reference semantics" {
    const CpuFeatures = @import("../../cpu_features.zig").CpuFeatures;
    const builtin = @import("builtin");
    if (comptime builtin.cpu.arch != .x86_64 or builtin.os.tag != .linux) return;

    const host = CpuFeatures.native();
    const shuf_imms = [_]u8{ 0x00, 0x0e, 0x1b, 0x4e, 0xb1, 0xe4, 0xee, 0xff };
    const win_bys = [_]u4{ 1, 4, 8, 12, 15 };
    var exec_cpus_buf: [3]CpuFeatures = undefined;
    var n_cpus: usize = 0;
    exec_cpus_buf[n_cpus] = .{};
    n_cpus += 1;
    if (host.ssse3) {
        exec_cpus_buf[n_cpus] = .{ .ssse3 = true };
        n_cpus += 1;
    }
    if (host.avx) {
        exec_cpus_buf[n_cpus] = host;
        n_cpus += 1;
    }

    const in_x = [2]u64{ 0x0706_0504_0302_0100, 0x0f0e_0d0c_0b0a_0908 };
    const in_y = [2]u64{ 0x1716_1514_1312_1110, 0x1f1e_1d1c_1b1a_1918 };
    for (exec_cpus_buf[0..n_cpus]) |cpu| {
        var m: ssa.Module = .{};
        defer m.deinit(a);
        var b = try Builder.init(a, "exec_shuf_win", &.{ .ptr, .ptr, .ptr }, .void);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const px = try b.param(0);
        const py = try b.param(1);
        const po = try b.param(2);
        const vx = try b.load128(.u8x16, px, 0);
        const vy = try b.load128(.u8x16, py, 0);
        var off: u32 = 0;
        for (shuf_imms) |imm| {
            const r = try b.v128(.vshuf_u32x4, vx, try b.constU64(imm));
            try b.store128(po, r, off);
            off += 16;
        }
        for (win_bys) |by| {
            const r = try b.window(vx, vy, by);
            try b.store128(po, r, off);
            off += 16;
        }
        try b.store128(po, try b.window(vx, vx, 4), off);
        try b.ret(null);
        const exec_id = try m.addFunction(a, try b.finish());

        var compiled = try x.compileModuleFor(a, &m, .native, cpu);
        defer compiled.deinit(a);
        var arena = try JitArena.load(a, &compiled);
        defer arena.deinit();
        const run = try arena.getFn(*const fn ([*]const u8, [*]const u8, [*]u8) callconv(.c) void, exec_id);

        var out_buf: [(shuf_imms.len + win_bys.len + 1) * 16]u8 align(16) = @splat(0);
        run(mem.asBytes(&in_x), mem.asBytes(&in_y), &out_buf);
        var slot: usize = 0;
        for (shuf_imms) |imm| {
            const want = ssa.meaning.packet(ssa.VectorOp.vshuf_u32x4.encode(), in_x, .{ imm, 0 }).?;
            try testing.expectEqualSlices(u8, mem.asBytes(&want), out_buf[slot .. slot + 16]);
            slot += 16;
        }
        for (win_bys) |by| {
            const aux = (ssa.VectorOp.Turn{ .width = 16, .by = by }).encode(.vwindow);
            const want = ssa.meaning.packet(aux, in_x, in_y).?;
            try testing.expectEqualSlices(u8, mem.asBytes(&want), out_buf[slot .. slot + 16]);
            slot += 16;
        }
        const self_aux = (ssa.VectorOp.Turn{ .width = 16, .by = 4 }).encode(.vwindow);
        const want_self = ssa.meaning.packet(self_aux, in_x, in_x).?;
        try testing.expectEqualSlices(u8, mem.asBytes(&want_self), out_buf[slot .. slot + 16]);
    }
}

test "x86 native allocates rbp, rcx, and rdx when unused by frame pointer, shifts, or div" {
    const decode = x_decode;
    const Kind = enum { leaf_full, var_shift, has_div };
    for (std.enums.values(Kind)) |kind| {
        var m: ssa.Module = .{};
        defer m.deinit(a);
        var b = try Builder.init(a, "gpr12", &.{ .u64, .u64 }, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const p0 = try b.param(0);
        const p1 = try b.param(1);
        const seed = switch (kind) {
            .leaf_full => try b.binop(.ror32, .u64, p0, try b.constU64(7)),
            .var_shift => try b.shl(p0, p1),
            .has_div => try b.udiv(p0, try b.bitOr(p1, try b.constU64(1))),
        };
        // Materialize 12 simultaneously-live computed values from 2 params so rbp, rcx, and rdx must
        // be allocated as real computed destinations rather than mere incoming ABI argument reads.
        var vs: [12]ssa.ValueId = undefined;
        for (&vs, 0..) |*v, idx| v.* = try b.add(seed, try b.constU64(@as(u64, idx) * 13 + 3));
        var acc = seed;
        for (vs) |v| acc = try b.add(acc, v);
        for (vs) |v| acc = try b.bitXor(acc, v);
        try b.ret(acc);
        const f = try b.finish();
        try testing.expectEqual(true, decode.canUseRbp(&f));
        try testing.expectEqual(kind != .var_shift, decode.canUseRcx(&f, false));
        try testing.expectEqual(true, decode.canUseRcx(&f, true));
        try testing.expectEqual(kind != .has_div, decode.canUseRdx(&f));
        const id = try m.addFunction(a, f);

        inline for ([_]x.CodegenMode{ .native, .native_windows }) |mode| {
            var code = try x.compileModule(a, &m, mode);
            defer code.deinit(a);
            const bytes = code.functionBytes(id);
            const dec = decode.Decoder{ .code = bytes };
            var written_regs: u16 = 0;
            var pos: u32 = 0;
            while (pos < bytes.len) {
                const s = dec.decode(pos).?;
                if (s.rd < 16) written_regs |= @as(u16, 1) << @intCast(s.rd);
                pos = s.next;
            }
            // Frameless leaf under 12-value pressure allocates rbp (5), rcx (1), and rdx (2) as destinations.
            if (kind == .leaf_full) {
                try expect((written_regs & (@as(u16, 1) << 5)) != 0);
                try expect((written_regs & (@as(u16, 1) << 1)) != 0);
                try expect((written_regs & (@as(u16, 1) << 2)) != 0);
            }
            if (kind == .var_shift) {
                // With BMI2, variable shifts use `shlx`/`shrx`/`sarx` and unlock `rcx` as a 12th GPR.
                var bmi2_code = try x.compileModuleFor(a, &m, mode, .{ .bmi2 = true });
                defer bmi2_code.deinit(a);
                const bmi2_bytes = bmi2_code.functionBytes(id);
                const bmi2_dec = decode.Decoder{ .code = bmi2_bytes };
                var bmi2_written: u16 = 0;
                var bmi2_pos: u32 = 0;
                while (bmi2_pos < bmi2_bytes.len) {
                    const s = bmi2_dec.decode(bmi2_pos).?;
                    if (s.rd < 16) bmi2_written |= @as(u16, 1) << @intCast(s.rd);
                    bmi2_pos = s.next;
                }
                try expect((bmi2_written & (@as(u16, 1) << 1)) != 0);
                if (comptime live_x86) {
                    if (@import("../../cpu_features.zig").CpuFeatures.native().bmi2) {
                        var jit = try JitArena.load(a, &bmi2_code);
                        defer jit.deinit();
                        const abi: lang.CallingConvention = if (mode == .native)
                            .{ .x86_64_sysv = .{} }
                        else
                            .{ .x86_64_win = .{} };
                        const run = try jit.getFn(*const fn (u64, u64) callconv(abi) u64, id);
                        const s_val: u64 = 0x1234_5678 << 3;
                        var want = s_val;
                        for (0..12) |idx| want +%= s_val +% (@as(u64, idx) * 13 + 3);
                        for (0..12) |idx| want ^= s_val +% (@as(u64, idx) * 13 + 3);
                        try testing.expectEqual(want, run(0x1234_5678, 3));
                    }
                }
            }
            if (comptime live_x86) {
                var jit = try JitArena.load(a, &code);
                defer jit.deinit();
                const abi: lang.CallingConvention = if (mode == .native)
                    .{ .x86_64_sysv = .{} }
                else
                    .{ .x86_64_win = .{} };
                const Fn = *const fn (u64, u64) callconv(abi) u64;
                const run = try jit.getFn(Fn, id);
                const arg0: u64 = 0x1234_5678;
                const arg1: u64 = 3;
                const s_val: u64 = switch (kind) {
                    .leaf_full => math.rotr(u32, @truncate(arg0), 7),
                    .var_shift => arg0 << @intCast(arg1 & 63),
                    .has_div => arg0 / (arg1 | 1),
                };
                var want = s_val;
                for (0..12) |idx| want +%= s_val +% (@as(u64, idx) * 13 + 3);
                for (0..12) |idx| want ^= s_val +% (@as(u64, idx) * 13 + 3);
                try testing.expectEqual(want, run(arg0, arg1));
            }
        }
    }

    // Negative controls: variable rotates and `.u16` variable shifts still reserve `rcx` even with BMI2.
    for ([_]struct { op: ssa.Op, ty: ssa.IrType }{
        .{ .op = .ror, .ty = .u64 },
        .{ .op = .ror32, .ty = .u64 },
        .{ .op = .shl, .ty = .u16 },
        .{ .op = .asr, .ty = .u16 },
    }) |neg| {
        var b = try Builder.init(a, "keep_rcx", &.{ neg.ty, .u64 }, neg.ty);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        try b.ret(try b.binop(neg.op, neg.ty, try b.param(0), try b.param(1)));
        var f = try b.finish();
        defer f.deinit(a);
        try testing.expectEqual(false, decode.canUseRcx(&f, false));
        try testing.expectEqual(false, decode.canUseRcx(&f, true));
    }
}

test "x86 instruction folding does not defer an expired spilled operand across a clobbering call save" {
    const regalloc = @import("../regalloc.zig");
    var m: ssa.Module = .{};
    defer m.deinit(a);
    const callee = blk: {
        var cb = try Builder.init(a, "callee", &.{.u64}, .void);
        defer cb.deinit();
        cb.switchToBlock(try cb.createBlock());
        try cb.ret(ssa.NONE);
        break :blk try m.addFunction(a, try cb.finish());
    };
    const id = blk: {
        var b = try Builder.init(a, "fold_call_save", &.{ .u64, .u64, .u64 }, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const base = try b.param(0);
        const idx = try b.param(1);
        const seed = try b.param(2);
        const target = try b.fnPtr(callee);
        // Occupy both allocatable registers (`rcx`, `r8`) across `cmp` so `idx` must spill to a
        // slot that expires at `cmp`. `cmp` (`readsFirst == false`) cannot reuse `idx`'s slot.
        // Then `keep` claims `rcx` (freed after `cmp`) and call-saves into `idx`'s expired slot
        // across `call_indirect` before `sel` consumes `cmp`.
        const x0 = try b.add(seed, try b.constU64(1));
        const x1 = try b.add(base, try b.constU64(2));
        const cmp = try b.cmp(.cmp_ne, idx, try b.constU64(0));
        const keep = try b.add(x0, x1);
        _ = try b.callIndirect(target, .void, &.{base});
        const sel = try b.select(.u64, cmp, base, try b.constU64(7));
        const a0 = try b.add(sel, keep);
        const a1 = try b.bitXor(a0, keep);
        const a2 = try b.add(a1, keep);
        const a3 = try b.bitXor(a2, keep);
        try b.ret(try b.add(a3, keep));
        break :blk try m.addFunction(a, try b.finish());
    };

    const prev = regalloc.withheld;
    defer regalloc.withheld = prev;
    // Leave only caller-saved `rcx` (1) and `r8` (8) allocatable so `keep` takes one and
    // call-saves into `idx`'s expired spill slot across `call_indirect`.
    regalloc.withheld = ~((@as(u32, 1) << 1) | (@as(u32, 1) << 8));

    inline for ([_]x.CodegenMode{ .native, .native_windows }) |mode| {
        var code = try x.compileModule(a, &m, mode);
        defer code.deinit(a);
        if (comptime live_x86) {
            var jit = try JitArena.load(a, &code);
            defer jit.deinit();
            const abi: lang.CallingConvention = if (mode == .native)
                .{ .x86_64_sysv = .{} }
            else
                .{ .x86_64_win = .{} };
            const Fn = *const fn (u64, u64, u64) callconv(abi) u64;
            const run = try jit.getFn(Fn, id);
            const x0: u64 = 5 +% 1;
            const x1: u64 = 99 +% 2;
            const keep: u64 = x0 +% x1;
            const want1 = ((((99 +% keep) ^ keep) +% keep) ^ keep) +% keep;
            const want0 = ((((7 +% keep) ^ keep) +% keep) ^ keep) +% keep;
            try testing.expectEqual(want1, run(99, 1, 5));
            try testing.expectEqual(want0, run(99, 0, 5));
        }
    }
}

test "x86 native allows out-of-bounds stack_alloc accesses in dynamically unreachable branches" {
    const regalloc = @import("../regalloc.zig");
    var m: ssa.Module = .{};
    defer m.deinit(a);
    const id = blk: {
        var b = try Builder.init(a, "oob_stack_branch", &.{ .u64, .u64, .u64 }, .u64);
        defer b.deinit();
        const entry = try b.createBlock();
        const dead_blk = try b.createBlock();
        const live_blk = try b.createBlock();
        const merge = try b.createBlock();
        b.switchToBlock(entry);
        try b.sealBlock(entry);
        const flag = try b.param(0);
        const v0 = try b.param(1);
        const v1 = try b.param(2);
        const slot = try b.stackAlloc(24, 8);
        const neighbor = try b.stackAlloc(8, 8);
        const saved = try b.add(v0, v1);
        try b.store64(neighbor, v1, 0);
        try b.branch(try b.cmp(.cmp_ne, flag, try b.constU64(0)), dead_blk, live_blk);

        b.switchToBlock(dead_blk);
        try b.sealBlock(dead_blk);
        try b.store64(slot, try b.constU64(0x1122_3344_5566_7788), 4);
        try b.store64(slot, try b.constU64(0x2233_4455_6677_8899), 12);
        // Unaligned out-of-bounds register store, immediate store, spill-aligned stores, and load.
        try b.store64(slot, try b.constU64(0x3344_5566_7788_99aa), 20);
        try b.store16(slot, try b.constU64(0xbeef), 28);
        try b.store64(slot, v0, 32);
        try b.store64(slot, v0, 56);
        _ = try b.load64(slot, 20);
        try b.jump(merge);

        b.switchToBlock(live_blk);
        try b.sealBlock(live_blk);
        try b.store64(slot, v0, 0);
        try b.jump(merge);

        b.switchToBlock(merge);
        try b.sealBlock(merge);
        const a0 = try b.load64(slot, 0);
        const a1 = try b.load64(neighbor, 0);
        try b.ret(try b.add(try b.add(a0, a1), saved));
        break :blk try m.addFunction(a, try b.finish());
    };

    const prev = regalloc.withheld;
    defer regalloc.withheld = prev;
    // Force `saved` into spill slot at offset 32 (right past the 24 + 8 byte stack objects)
    // to verify the out-of-bounds store at +32 neither triggers `frame_overlap` nor clobbers spill state.
    regalloc.withheld = math.maxInt(u32);

    inline for ([_]x.CodegenMode{ .native, .native_windows }) |mode| {
        var code = try x.compileModule(a, &m, mode);
        defer code.deinit(a);
        if (comptime live_x86) {
            var jit = try JitArena.load(a, &code);
            defer jit.deinit();
            const abi: lang.CallingConvention = if (mode == .native)
                .{ .x86_64_sysv = .{} }
            else
                .{ .x86_64_win = .{} };
            const Fn = *const fn (u64, u64, u64) callconv(abi) u64;
            const run = try jit.getFn(Fn, id);
            try testing.expectEqual(@as(u64, 10 +% 25 +% (10 +% 25)), run(0, 10, 25));
        }
    }
}

test "x86 instruction folding does not defer an operand across a carry chain writing its register" {
    var m: ssa.Module = .{};
    defer m.deinit(a);
    const id = blk: {
        var b = try Builder.init(a, "fold_across_carry", &.{ .u64, .u64 }, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const x_lo = try b.param(0);
        const x_hi = try b.param(1);
        const all_ones = try b.constU64(math.maxInt(u64));
        // `not_lo` has a single user after the 128-bit borrow chain whose high result reuses
        // `x_lo`'s register.
        const not_lo = try b.bitXor(x_lo, all_ones);
        const not_hi = try b.bitXor(x_hi, all_ones);
        const one = try b.constU64(1);
        const zero = try b.constU64(0);
        const borrow = try b.cmp(.cmp_ult, x_lo, one);
        const sub_lo = try b.sub(x_lo, one);
        const sub_hi0 = try b.sub(x_hi, zero);
        const sub_hi = try b.sub(sub_hi0, borrow);
        const lo_bits = try b.bitAnd(not_lo, sub_lo);
        const hi_bits = try b.bitAnd(not_hi, sub_hi);
        try b.ret(try b.bitXor(lo_bits, hi_bits));
        break :blk try m.addFunction(a, try b.finish());
    };

    const bmi_cpu = @import("../../cpu_features.zig").CpuFeatures{ .bmi1 = true, .bmi2 = true };
    const host_cpu = @import("../../cpu_features.zig").CpuFeatures.native();
    inline for ([_]x.CodegenMode{ .native, .native_windows }) |mode| {
        var code = try x.compileModuleFor(a, &m, mode, bmi_cpu);
        defer code.deinit(a);
        if (comptime live_x86) {
            if (host_cpu.bmi1 and host_cpu.bmi2) {
                var jit = try JitArena.load(a, &code);
                defer jit.deinit();
                const abi: lang.CallingConvention = if (mode == .native)
                    .{ .x86_64_sysv = .{} }
                else
                    .{ .x86_64_win = .{} };
                const run = try jit.getFn(*const fn (u64, u64) callconv(abi) u64, id);
                for ([_][2]u64{
                    .{ 0, 0 },
                    .{ 0, 1 },
                    .{ 1, 0 },
                    .{ 0x1234_5678_9abc_def0, 0xfedc_ba98_7654_3210 },
                }) |pair| {
                    const x128: u128 = @as(u128, pair[0]) | (@as(u128, pair[1]) << 64);
                    const y128: u128 = (~x128) & (x128 -% 1);
                    const want: u64 = @as(u64, @truncate(y128)) ^ @as(u64, @truncate(y128 >> 64));
                    try testing.expectEqual(want, run(pair[0], pair[1]));
                }
            }
        }
    }
}

test "x86 lowers 64-bit 0-x to neg, folds negative disp and dual indexed mem ops, and fuses multi-select compares" {
    // 1. 64-bit `0 - x` emits `neg` (`0xf7 /3`) without `xor; sub`.
    {
        var m: ssa.Module = .{};
        defer m.deinit(a);
        const id = blk: {
            var b = try Builder.init(a, "neg64_fn", &.{.u64}, .u64);
            defer b.deinit();
            b.switchToBlock(try b.createBlock());
            try b.ret(try b.sub(try b.constU64(0), try b.param(0)));
            break :blk try m.addFunction(a, try b.finish());
        };
        inline for ([_]x.CodegenMode{ .native, .native_windows }) |mode| {
            var code = try x.compileModule(a, &m, mode);
            defer code.deinit(a);
            const bytes = code.functionBytes(id);
            const dec: x_decode.Decoder = .{ .code = bytes };
            var pos: u32 = 0;
            var has_neg = false;
            while (pos < bytes.len) {
                const step = dec.decode(pos) orelse return error.InvalidInstruction;
                const insn = bytes[pos..step.next];
                if (insn.len >= 3 and (insn[0] == 0x48 or insn[0] == 0x49) and
                    insn[1] == 0xf7 and (insn[2] & 0xf8) == 0xd8)
                {
                    has_neg = true;
                }
                pos = step.next;
            }
            try testing.expectEqual(@as(u32, @intCast(bytes.len)), pos);
            try testing.expect(has_neg);
            if (comptime live_x86) {
                var jit = try JitArena.load(a, &code);
                defer jit.deinit();
                const abi: lang.CallingConvention = if (mode == .native)
                    .{ .x86_64_sysv = .{} }
                else
                    .{ .x86_64_win = .{} };
                const run = try jit.getFn(*const fn (u64) callconv(abi) u64, id);
                for ([_]u64{ 0, 1, 42, 0x8000_0000_0000_0000, math.maxInt(u64) }) |v| {
                    try testing.expectEqual(@as(u64, 0) -% v, run(v));
                }
            }
        }
    }

    // 2. Signed negative displacement `add(base, -8)` and 2-use indexed `base + idx*8` fold into load+store
    //    without `lea` when base/index stay live past the second user, and keep `lea` when they die early.
    for ([_]bool{ true, false }) |keep_live| {
        var m: ssa.Module = .{};
        defer m.deinit(a);
        const id = blk: {
            var b = try Builder.init(a, "dual_idx_neg_disp", &.{ .ptr, .ptr, .u64 }, .u64);
            defer b.deinit();
            b.switchToBlock(try b.createBlock());
            const right = try b.param(0);
            const arr = try b.param(1);
            const idx = try b.param(2);
            const cur = try b.load64(right, 0);
            const elem_ptr = try b.add(arr, try b.shl(idx, try b.constU64(3)));
            const old = try b.load64(elem_ptr, 0);
            const prev_ptr = try b.add(right, try b.constU64(@bitCast(@as(i64, -8))));
            try b.store64(prev_ptr, old, 0);
            try b.store64(elem_ptr, cur, 0);
            if (keep_live) {
                const head = try b.load64(arr, 0);
                try b.ret(try b.add(try b.add(old, head), idx));
            } else {
                try b.ret(old);
            }
            break :blk try m.addFunction(a, try b.finish());
        };
        inline for ([_]x.CodegenMode{ .native, .native_windows }) |mode| {
            var code = try x.compileModule(a, &m, mode);
            defer code.deinit(a);
            const bytes = code.functionBytes(id);
            if (keep_live) {
                // Decode every instruction completely and verify zero `lea` (`[REX] 0x8d`) emitted.
                const dec: x_decode.Decoder = .{ .code = bytes };
                var pos: u32 = 0;
                var lea_count: usize = 0;
                while (pos < bytes.len) {
                    const step = dec.decode(pos) orelse return error.InvalidInstruction;
                    const insn = bytes[pos..step.next];
                    const op_idx: usize = if (insn.len > 1 and (insn[0] & 0xf0) == 0x40) 1 else 0;
                    if (op_idx < insn.len and insn[op_idx] == 0x8d) lea_count += 1;
                    pos = step.next;
                }
                try testing.expectEqual(@as(u32, @intCast(bytes.len)), pos);
                try testing.expectEqual(@as(usize, 0), lea_count);
            }
            if (comptime live_x86) {
                var jit = try JitArena.load(a, &code);
                defer jit.deinit();
                const abi: lang.CallingConvention = if (mode == .native)
                    .{ .x86_64_sysv = .{} }
                else
                    .{ .x86_64_win = .{} };
                const run = try jit.getFn(*const fn ([*]u64, [*]u64, u64) callconv(abi) u64, id);
                var right_buf = [_]u64{ 0x1111, 0x2222 };
                var arr_buf = [_]u64{ 10, 20, 30, 40 };
                const got = run(right_buf[1..].ptr, &arr_buf, 2);
                const want: u64 = if (keep_live) 30 + 10 + 2 else 30;
                try testing.expectEqual(want, got);
                try testing.expectEqual(@as(u64, 30), right_buf[0]);
                try testing.expectEqual(@as(u64, 0x2222), arr_buf[2]);
            }
        }
    }

    // 3. Multi-select integer compare fusion (both all-select and mixed select+boolean, signed & unsigned corners).
    const CmpCase = struct { op: ssa.Op, extra_bool_use: bool };
    const cmp_cases = [_]CmpCase{
        .{ .op = .cmp_ult, .extra_bool_use = false },
        .{ .op = .cmp_ult, .extra_bool_use = true },
        .{ .op = .cmp_lt, .extra_bool_use = false },
        .{ .op = .cmp_le, .extra_bool_use = true },
    };
    const corners = [_]u64{
        0,
        1,
        0x7fff_ffff,
        0x8000_0000,
        0x7fff_ffff_ffff_ffff,
        0x8000_0000_0000_0000,
        math.maxInt(u64),
    };
    for (cmp_cases) |tc| {
        var m: ssa.Module = .{};
        defer m.deinit(a);
        const id = blk: {
            var b = try Builder.init(a, "multi_sel_cmp", &.{ .u64, .u64, .ptr }, .u64);
            defer b.deinit();
            b.switchToBlock(try b.createBlock());
            const lhs = try b.param(0);
            const rhs = try b.param(1);
            const out = try b.param(2);
            const c = try b.cmp(tc.op, lhs, rhs);
            const lo = try b.select(.u64, c, lhs, rhs);
            const hi = try b.select(.u64, c, rhs, lhs);
            try b.store64(out, lo, 0);
            try b.store64(out, hi, 8);
            const sum = try b.add(lo, hi);
            try b.ret(if (tc.extra_bool_use) try b.add(sum, c) else sum);
            break :blk try m.addFunction(a, try b.finish());
        };
        inline for ([_]x.CodegenMode{ .native, .native_windows }) |mode| {
            var code = try x.compileModule(a, &m, mode);
            defer code.deinit(a);
            const bytes = code.functionBytes(id);
            const dec: x_decode.Decoder = .{ .code = bytes };
            var pos: u32 = 0;
            var cmov_count: usize = 0;
            var setcc_count: usize = 0;
            var test_count: usize = 0;
            while (pos < bytes.len) {
                const step = dec.decode(pos) orelse return error.InvalidInstruction;
                const insn = bytes[pos..step.next];
                const op_idx: usize = if (insn.len > 1 and (insn[0] & 0xf0) == 0x40) 1 else 0;
                if (op_idx + 1 < insn.len and insn[op_idx] == 0x0f) {
                    if ((insn[op_idx + 1] & 0xf0) == 0x40) cmov_count += 1;
                    if ((insn[op_idx + 1] & 0xf0) == 0x90) setcc_count += 1;
                } else if (op_idx < insn.len and insn[op_idx] == 0x85) {
                    test_count += 1;
                }
                pos = step.next;
            }
            try testing.expectEqual(@as(u32, @intCast(bytes.len)), pos);
            // Both selects consume RFLAGS directly via `cmovcc` without re-testing the materialized boolean.
            try testing.expectEqual(@as(usize, 2), cmov_count);
            try testing.expectEqual(@as(usize, 0), test_count);
            try testing.expectEqual(@as(usize, if (tc.extra_bool_use) 1 else 0), setcc_count);
            if (comptime live_x86) {
                var jit = try JitArena.load(a, &code);
                defer jit.deinit();
                const abi: lang.CallingConvention = if (mode == .native)
                    .{ .x86_64_sysv = .{} }
                else
                    .{ .x86_64_win = .{} };
                const run = try jit.getFn(*const fn (u64, u64, *[2]u64) callconv(abi) u64, id);
                for (corners) |vx| {
                    for (corners) |vy| {
                        var out_pair = [_]u64{ 0, 0 };
                        const got = run(vx, vy, &out_pair);
                        const pred: bool = switch (tc.op) {
                            .cmp_ult => vx < vy,
                            .cmp_lt => @as(i64, @bitCast(vx)) < @as(i64, @bitCast(vy)),
                            .cmp_le => @as(i64, @bitCast(vx)) <= @as(i64, @bitCast(vy)),
                            else => unreachable,
                        };
                        const want_lo = if (pred) vx else vy;
                        const want_hi = if (pred) vy else vx;
                        try testing.expectEqual(want_lo, out_pair[0]);
                        try testing.expectEqual(want_hi, out_pair[1]);
                        try testing.expectEqual(
                            want_lo +% want_hi +% @as(u64, if (tc.extra_bool_use and pred) 1 else 0),
                            got,
                        );
                    }
                }
            }
        }
    }

    // 4. `load64 -> cmp_ult -> select + bool` must pass `regalloc_check` without stale-scratch errors.
    {
        var m: ssa.Module = .{};
        defer m.deinit(a);
        const id = blk: {
            var b = try Builder.init(a, "load_cmp_select_and_bool", &.{ .ptr, .u64, .u64, .u64 }, .u64);
            defer b.deinit();
            b.switchToBlock(try b.createBlock());
            const v = try b.load64(try b.param(0), 0);
            const c = try b.cmp(.cmp_ult, v, try b.param(1));
            const s = try b.select(.u64, c, try b.param(2), try b.param(3));
            try b.ret(try b.add(s, c));
            break :blk try m.addFunction(a, try b.finish());
        };
        inline for ([_]x.CodegenMode{ .native, .native_windows }) |mode| {
            var code = try x.compileModule(a, &m, mode);
            defer code.deinit(a);
            if (comptime live_x86) {
                var jit = try JitArena.load(a, &code);
                defer jit.deinit();
                const abi: lang.CallingConvention = if (mode == .native)
                    .{ .x86_64_sysv = .{} }
                else
                    .{ .x86_64_win = .{} };
                const run = try jit.getFn(*const fn (*const u64, u64, u64, u64) callconv(abi) u64, id);
                var val: u64 = 5;
                try testing.expectEqual(@as(u64, 101), run(&val, 10, 100, 200));
                try testing.expectEqual(@as(u64, 200), run(&val, 5, 100, 200));
            }
        }
    }

    // 5. Narrowing `load32.u16(base - 4) -> reinterpret.f32` must NOT skip 16-bit narrowing via direct XMM load.
    {
        var m: ssa.Module = .{};
        defer m.deinit(a);
        const id = blk: {
            var b = try Builder.init(a, "narrow_load32_u16_f32", &.{.ptr}, .f32);
            defer b.deinit();
            b.switchToBlock(try b.createBlock());
            const prev = try b.add(try b.param(0), try b.constU64(@bitCast(@as(i64, -4))));
            const raw = try b.load32(prev, 0);
            b.insts.items(.ty)[raw] = .u16;
            try b.ret(try b.reinterpret(raw, .f32));
            break :blk try m.addFunction(a, try b.finish());
        };
        inline for ([_]x.CodegenMode{ .native, .native_windows }) |mode| {
            var code = try x.compileModule(a, &m, mode);
            defer code.deinit(a);
            if (comptime live_x86) {
                var jit = try JitArena.load(a, &code);
                defer jit.deinit();
                const abi: lang.CallingConvention = if (mode == .native)
                    .{ .x86_64_sysv = .{} }
                else
                    .{ .x86_64_win = .{} };
                const run = try jit.getFn(*const fn ([*]const u32) callconv(abi) f32, id);
                const buf = [_]u32{ 0x3f80_0000, 0 };
                // Low 16 bits of 0x3f80_0000 are 0x0000 -> must return +0.0, NOT 1.0.
                try testing.expectEqual(@as(u32, 0), @as(u32, @bitCast(run(buf[1..].ptr))));
            }
        }
    }
}

test "x86 non-leaf r15 allocates across calls, tail calls, aligned frames, Win64, and respects SFI modules" {
    const decode = x_decode;
    const pe_coff = @import("../pe_coff.zig");

    const buildHighPressure = struct {
        fn make(
            alloc: mem.Allocator,
            m: *ssa.Module,
            with_sfi_sibling: bool,
            align_bytes: u32,
            stack_bytes: u32,
            tail_call: bool,
        ) !ssa.FnId {
            // Plain non-SFI helper callee that clobbers volatile registers.
            var helper = try Builder.init(alloc, "helper", &.{.u64}, .u64);
            defer helper.deinit();
            helper.switchToBlock(try helper.createBlock());
            const hx = try helper.param(0);
            try helper.ret(try helper.add(try helper.mul(hx, try helper.constU64(3)), try helper.constU64(7)));
            const helper_id = try m.addFunction(alloc, try helper.finish());

            if (with_sfi_sibling) {
                var sfi_sib = try Builder.init(alloc, "unrelated_sfi", &.{.u64}, .u64);
                defer sfi_sib.deinit();
                sfi_sib.switchToBlock(try sfi_sib.createBlock());
                try sfi_sib.ret(try sfi_sib.sfiLoad64(try sfi_sib.param(0)));
                _ = try m.addFunction(alloc, try sfi_sib.finish());
            }

            const pts = [6]ssa.IrType{ .u64, .u64, .u64, .u64, .u64, .u64 };
            var b = try Builder.init(alloc, "nonleaf_r15", &pts, .u64);
            defer b.deinit();
            b.switchToBlock(try b.createBlock());
            var ps: [6]ssa.ValueId = undefined;
            for (&ps, 0..) |*p, k| p.* = try b.param(@intCast(k));
            const buf_slot = if (stack_bytes != 0) try b.stackAlloc(stack_bytes, align_bytes) else null;
            if (buf_slot) |slot| try b.store64(slot, 0, ps[0]);
            // Derive 12 distinct values live across an indirect call (unknown clobbers) so all 5
            // callee-saved GPRs (rbx, r12..r15) are occupied when r15 is allocatable.
            const fp = try b.fnPtr(helper_id);
            var live: [12]ssa.ValueId = undefined;
            for (0..6) |k| {
                live[k] = try b.add(ps[k], try b.constU64(k + 11));
                live[k + 6] = try b.bitXor(ps[k], try b.constU64((k + 1) * 0x101));
            }
            const mid = try b.callIndirect(fp, .u64, &.{live[0]});
            var acc = mid;
            for (live) |v| acc = try b.add(acc, v);
            for (live) |v| acc = try b.bitXor(acc, v);
            if (buf_slot) |slot| acc = try b.add(acc, try b.load64(slot, 0));
            if (tail_call) {
                try b.tailRet(try b.call(helper_id, .u64, &.{acc}));
            } else {
                try b.ret(acc);
            }
            return try m.addFunction(alloc, try b.finish());
        }

        fn expected(ps: [6]u64, with_slot: bool, tail_call: bool) u64 {
            var live: [12]u64 = undefined;
            for (0..6) |k| {
                live[k] = ps[k] +% (k + 11);
                live[k + 6] = ps[k] ^ ((k + 1) * 0x101);
            }
            var acc: u64 = live[0] *% 3 +% 7;
            for (live) |v| acc +%= v;
            for (live) |v| acc ^= v;
            if (with_slot) acc +%= ps[0];
            return if (tail_call) acc *% 3 +% 7 else acc;
        }
    };

    const inspectR15 = struct {
        fn scan(code: []const u8) struct {
            writes_r15: bool,
            pushes_r15: bool,
            pops_r15: bool,
            rbp_stores_r15: bool,
            rbp_loads_r15: bool,
            last_pop_r15: u32,
            last_jmp: u32,
        } {
            const dec = decode.Decoder{ .code = code };
            var writes_r15 = false;
            var pushes_r15 = false;
            var pops_r15 = false;
            var rbp_stores_r15 = false;
            var rbp_loads_r15 = false;
            var last_pop_r15: u32 = 0;
            var last_jmp: u32 = 0;
            var pos: u32 = 0;
            while (pos < code.len) {
                const s = dec.decode(pos).?;
                if (s.rd == 15 or s.rd2 == 15) writes_r15 = true;
                if (s.kind == .push and s.a == 15) pushes_r15 = true;
                if (s.kind == .pop and s.rd == 15) {
                    pops_r15 = true;
                    last_pop_r15 = pos;
                }
                if (s.kind == .store and s.base == 5 and s.a == 15) rbp_stores_r15 = true;
                if (s.kind == .load and s.base == 5 and s.rd == 15) rbp_loads_r15 = true;
                if (s.kind == .jump) last_jmp = pos;
                pos = s.next;
            }
            return .{
                .writes_r15 = writes_r15,
                .pushes_r15 = pushes_r15,
                .pops_r15 = pops_r15,
                .rbp_stores_r15 = rbp_stores_r15,
                .rbp_loads_r15 = rbp_loads_r15,
                .last_pop_r15 = last_pop_r15,
                .last_jmp = last_jmp,
            };
        }
    };

    const callCheckR15 = struct {
        fn sysvTramp() callconv(.naked) void {
            if (comptime !live_x86) unreachable;
            asm volatile (
                \\pushq %%r15
                \\pushq %%rbx
                \\subq $8, %%rsp
                \\movq %%rdx, %%rbx
                \\movq %%rdi, %%rax
                \\movq %%rsi, %%r10
                \\movq %%rcx, %%r15
                \\movq 0(%%r10), %%rdi
                \\movq 8(%%r10), %%rsi
                \\movq 16(%%r10), %%rdx
                \\movq 24(%%r10), %%rcx
                \\movq 32(%%r10), %%r8
                \\movq 40(%%r10), %%r9
                \\callq *%%rax
                \\movq %%r15, (%%rbx)
                \\addq $8, %%rsp
                \\popq %%rbx
                \\popq %%r15
                \\retq
            );
        }

        fn win64Tramp() callconv(.naked) void {
            if (comptime !live_x86) unreachable;
            asm volatile (
                \\pushq %%r15
                \\pushq %%rbx
                \\subq $56, %%rsp
                \\movq %%rdx, %%rbx
                \\movq %%rdi, %%rax
                \\movq %%rsi, %%r10
                \\movq %%rcx, %%r15
                \\movq 0(%%r10), %%rcx
                \\movq 8(%%r10), %%rdx
                \\movq 16(%%r10), %%r8
                \\movq 24(%%r10), %%r9
                \\movq 32(%%r10), %%r11
                \\movq %%r11, 32(%%rsp)
                \\movq 40(%%r10), %%r11
                \\movq %%r11, 40(%%rsp)
                \\callq *%%rax
                \\movq %%r15, (%%rbx)
                \\addq $56, %%rsp
                \\popq %%rbx
                \\popq %%r15
                \\retq
            );
        }

        fn run(comptime win: bool, fn_ptr: usize, args: *const [6]u64) struct { res: u64, r15_after: u64 } {
            const TrampFn = *const fn (usize, *const [6]u64, *u64, u64) callconv(.{ .x86_64_sysv = .{} }) u64;
            const tramp: TrampFn = @ptrCast(if (win) &win64Tramp else &sysvTramp);
            var after: u64 = 0;
            const res = tramp(fn_ptr, args, &after, 0x51a5_cafe_babe_1515);
            return .{ .res = res, .r15_after = after };
        }
    };

    const args = [6]u64{ 3, 5, 7, 11, 13, 17 };

    // 1. Non-SFI module: normal non-leaf (SysV + Win64), 32-byte aligned frame, and sibling tail-call all allocate r15.
    const Cases = [_]struct { align_bytes: u32, stack_bytes: u32, tail_call: bool }{
        .{ .align_bytes = 16, .stack_bytes = 0, .tail_call = false },
        .{ .align_bytes = 32, .stack_bytes = 32, .tail_call = false },
        .{ .align_bytes = 16, .stack_bytes = 0, .tail_call = true },
        // Win64 stack probing (>= 4096 bytes) combined with non-leaf r15 push/pop.
        .{ .align_bytes = 16, .stack_bytes = 4112, .tail_call = false },
    };
    for (Cases) |tc| {
        var m: ssa.Module = .{};
        defer m.deinit(a);
        const fn_id = try buildHighPressure.make(a, &m, false, tc.align_bytes, tc.stack_bytes, tc.tail_call);
        const want = buildHighPressure.expected(args, tc.stack_bytes != 0, tc.tail_call);

        inline for ([_]x.CodegenMode{ .native, .native_windows }) |mode| {
            var code = try x.compileModule(a, &m, mode);
            defer code.deinit(a);
            const info = inspectR15.scan(code.functionBytes(fn_id));
            try expect(info.writes_r15);
            if (tc.align_bytes > 16) {
                try expect(info.rbp_stores_r15 and info.rbp_loads_r15);
            } else {
                try expect(info.pushes_r15 and info.pops_r15);
                if (tc.tail_call) try expect(info.last_jmp > info.last_pop_r15);
            }
            if (mode == .native_windows) {
                const pe = try pe_coff.emitExecutable(a, &code, fn_id);
                defer a.free(pe);
                try expect(pe.len > 512);
            }
            if (comptime live_x86) {
                var jit = try JitArena.load(a, &code);
                defer jit.deinit();
                const abi: lang.CallingConvention = if (mode == .native)
                    .{ .x86_64_sysv = .{} }
                else
                    .{ .x86_64_win = .{} };
                const ptr = @intFromPtr(try jit.getFn(
                    *const fn (u64, u64, u64, u64, u64, u64) callconv(abi) u64,
                    fn_id,
                ));
                const got = callCheckR15.run(mode == .native_windows, ptr, &args);
                try testing.expectEqual(want, got.res);
                try testing.expectEqual(@as(u64, 0x51a5_cafe_babe_1515), got.r15_after);
            }
        }
    }

    // 2. Negative control: unrelated SFI sibling in the same module disables non-leaf r15 on both SysV and Win64.
    {
        var m: ssa.Module = .{};
        defer m.deinit(a);
        const fn_id = try buildHighPressure.make(a, &m, true, 16, 0, false);
        inline for ([_]x.CodegenMode{ .native, .native_windows }) |mode| {
            var code = try x.compileModule(a, &m, mode);
            defer code.deinit(a);
            const info = inspectR15.scan(code.functionBytes(fn_id));
            try expect(!info.writes_r15);
            try expect(!info.pushes_r15);
        }
    }
}

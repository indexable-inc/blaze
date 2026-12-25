const std = @import("std");
const ssa = @import("../../ir/ssa/mod.zig");
const x = @import("../x86_64.zig");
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
    _ = try b.strPtr(try m.addRodata(a, "x"), 1);
    _ = try b.globalAddr(24);
    _ = try b.threadAddr(2);
    const sym = try m.internExternSym(a, "symbol");
    _ = try b.externAddr(sym);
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
    _ = try b.memchr(ptr, n, d);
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
        "\x4c\x31\xd0", // negate by toggling the sign bit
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
        "\x0f\x94\xc0\x0f\x9b",             "\x0f\x95\xc0\x0f\x9a", "\x2e\xc8\x0f\x97",
        "\x2e\xc8\x0f\x93",                 "\x48\x0f\xba\xe8\x3f", "\xf2\x0f\x58\xc0",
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
    for ([_]u32{ global.word_idx, ext.word_idx }, [_][]const u8{
        "\x48\x8d\x05\x00\x00\x00\x00",
        "\x48\x8b\x05\x00\x00\x00\x00",
    }) |at, site| {
        try expect(at >= c.fn_byte_offsets.items[id] + 3);
        try testing.expectEqualSlices(u8, site, c.asBytes()[at - 3 ..][0..7]);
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
        try expect(has(c.functionBytes(target), &.{ 0x24, @intCast(c.fn_frame_sizes.items[target] + 16 + last) }));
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
    const decoder = @import("../x86_64/regalloc_decode.zig").Decoder{ .code = loop_bytes };
    const no_reg = @import("../regalloc_check.zig").NO;
    var fused_cmp = false;
    var saw_test = false;
    var pos: u32 = 0;
    while (pos < loop_bytes.len) {
        const step = decoder.decode(pos).?;
        if (step.kind == .op and step.flags_out and step.rd == no_reg) {
            // `test r, r` decodes with `order == .none` and `b != NO`; fused `cmp` has `.compare` or `b == NO`.
            if (step.order == .none and step.b != no_reg) saw_test = true;
            if ((step.order == .compare or step.b == no_reg) and step.next < loop_bytes.len) {
                const next = decoder.decode(step.next).?;
                if (next.kind == .cond and next.flags_in) fused_cmp = true;
            }
        }
        pos = step.next;
    }
    try expect(fused_cmp and !saw_test);
    // Direct ALU + rematerialized constants keep the whole loop well under the old rax/r10-staged size.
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
    try testing.expectEqual(@as(u64, std.math.maxInt(u64)), try arena.call1(scan, @intFromPtr(&bytes)));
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

const std = @import("std");
const ssa = @import("../ssa/mod.zig");
const opt = @import("../opt.zig");
const Module = ssa.Module;
const Op = ssa.Op;
const NONE = ssa.NONE;
const BlockId = ssa.BlockId;

test "pruning walks calls, function pointers and only referenced vtable ranges" {
    const a = std.testing.allocator;
    var m: Module = .{};
    defer m.deinit(a);
    const table = try m.addVtable(a, &.{}, &.{ 0, 4, 5 });
    for (0..6) |i| {
        var b = try ssa.SsaBuilder.init(a, "node", &.{}, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        if (i == 1) _ = try b.call(2, .u64, &.{});
        if (i == 2) _ = try b.fnPtr(3);
        if (i == 3) _ = try b.strPtr(table + 4, 4);
        try b.ret(try b.constU64(i));
        var finished = try b.finish();
        errdefer finished.deinit(a);
        _ = try m.addFunction(a, finished);
    }
    const identity = try opt.pruneUnreachableFunctions(a, &m, &.{});
    defer a.free(identity);
    try std.testing.expectEqualSlices(ssa.FnId, &.{ 0, 1, 2, 3, 4, 5 }, identity);
    const map = try opt.pruneUnreachableFunctions(a, &m, &.{1});
    defer a.free(map);
    try std.testing.expectEqualSlices(ssa.FnId, &.{ NONE, 0, 1, 2, 3, NONE }, map);
    try std.testing.expectEqual(4, m.functions.items.len);
    try std.testing.expectEqual(1, m.functions.items[0].insts.items(.aux)[1]);
    try std.testing.expectEqual(2, m.functions.items[1].insts.items(.aux)[1]);
    try std.testing.expectEqual(1, m.vtable_entries.items.len);
    try std.testing.expectEqual(3, m.vtable_entries.items[0].callee);
    try std.testing.expectEqual(table + 4, m.vtable_entries.items[0].rodata_offset);
}

test "the functions of a vtable whose address is only in data survive pruning" {
    const a = std.testing.allocator;
    var m: Module = .{};
    defer m.deinit(a);
    for (0..4) |i| {
        var b = try ssa.SsaBuilder.init(a, "node", &.{}, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        try b.ret(try b.constU64(i));
        var finished = try b.finish();
        errdefer finished.deinit(a);
        _ = try m.addFunction(a, finished);
    }
    _ = try m.addVtable(a, &.{}, &.{1});
    const table = try m.addVtable(a, &.{}, &.{ 2, 3 });
    const at = try m.addGlobal(a, &@as([8]u8, @splat(0)), 8);
    try m.addDataPointer(a, .{ .at = at, .target = .{ .rodata = table }, .tables = .{ .offset = table, .len = 8 } });
    const map = try opt.pruneUnreachableFunctions(a, &m, &.{0});
    defer a.free(map);
    try std.testing.expectEqualSlices(ssa.FnId, &.{ 0, NONE, 1, 2 }, map);
    try std.testing.expectEqual(2, m.vtable_entries.items.len);
    for (m.vtable_entries.items, 1..) |slot, id| try std.testing.expectEqual(id, slot.callee);
    try opt.validateModule(a, &m);
}

test "a function whose address is only in data survives pruning and folding" {
    const a = std.testing.allocator;
    var m: Module = .{};
    defer m.deinit(a);
    // The last three have the same body, and data names two of them.
    for (0..4) |i| {
        var b = try ssa.SsaBuilder.init(a, "node", &.{}, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        try b.ret(try b.constU64(if (i == 0) 1 else 7));
        var finished = try b.finish();
        errdefer finished.deinit(a);
        _ = try m.addFunction(a, finished);
    }
    const at = try m.addGlobal(a, &@as([16]u8, @splat(0)), 8);
    try m.addDataPointer(a, .{ .at = at, .target = .{ .function = 2 } });
    try m.addDataPointer(a, .{ .at = at + 8, .target = .{ .function = 3 } });
    const map = try opt.pruneUnreachableFunctions(a, &m, &.{0});
    defer a.free(map);
    try std.testing.expectEqualSlices(ssa.FnId, &.{ 0, NONE, 1, 2 }, map);
    for (m.data_pointers.items, 1..) |p, id| try std.testing.expectEqual(id, p.target.function);
    try opt.validateModule(a, &m);
    m.data_pointers.items[1].target.function = 3;
    try std.testing.expectError(error.InvalidCallTarget, opt.validateModule(a, &m));
}

test "dev batch folds arithmetic without inlining" {
    const a = std.testing.allocator;
    var m: Module = .{};
    defer m.deinit(a);
    for (0..2) |i| {
        var b = try ssa.SsaBuilder.init(a, "dev", &.{}, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const result = if (i == 0) try b.add(try b.constU64(40), try b.constU64(2)) else try b.call(0, .u64, &.{});
        try b.ret(result);
        var finished = try b.finish();
        errdefer finished.deinit(a);
        _ = try m.addFunction(a, finished);
    }
    _ = try opt.optimizeModuleWithOptions(a, &m, .{ .level = .dev, .jobs = 2 });
    try opt.validateModule(a, &m);
    const callee = m.functions.items[0].insts;
    try std.testing.expectEqualSlices(Op, &.{ .block, .const_u64, .ret }, callee.items(.op));
    try std.testing.expectEqual(42, callee.get(1).constVal());
    try std.testing.expectEqualSlices(Op, &.{ .block, .call, .ret }, m.functions.items[1].insts.items(.op));
}

test "module optimization reports scratch slab hits" {
    const a = std.testing.allocator;
    var m: Module = .{};
    defer m.deinit(a);
    var b = try ssa.SsaBuilder.init(a, "main", &.{.u64}, .u64);
    defer b.deinit();
    b.switchToBlock(try b.createBlock());
    try b.ret(try b.add(try b.param(0), try b.constU64(1)));
    {
        var f = try b.finish();
        errdefer f.deinit(a);
        _ = try m.addFunction(a, f);
    }
    const stats = try opt.optimizeModule(a, &m);
    try std.testing.expect(stats.l1_slab_hits > 0);
    try opt.validateModule(a, &m);
}

test "inlining two returns creates a continuation phi before the caller's add" {
    const a = std.testing.allocator;
    var m: Module = .{};
    defer m.deinit(a);
    var callee = try ssa.SsaBuilder.init(a, "choose", &.{.u64}, .u64);
    defer callee.deinit();
    const entry = try callee.createBlock();
    const left = try callee.createBlock();
    const right = try callee.createBlock();
    callee.switchToBlock(entry);
    try callee.branch(try callee.param(0), left, right);
    callee.switchToBlock(left);
    try callee.ret(try callee.constU64(11));
    callee.switchToBlock(right);
    try callee.ret(try callee.constU64(22));
    const id = try m.addFunction(a, try callee.finish());
    var caller = try ssa.SsaBuilder.init(a, "caller", &.{.u64}, .u64);
    defer caller.deinit();
    caller.switchToBlock(try caller.createBlock());
    const x = try caller.param(0);
    try caller.ret(try caller.add(try caller.call(id, .u64, &.{x}), x));
    _ = try m.addFunction(a, try caller.finish());
    try std.testing.expectEqual(1, try @import("inliner.zig").inlineSmallFunctions(a, &m, 260));
    try opt.validateModule(a, &m);
    const f = &m.functions.items[1];
    const ops = f.insts.items(.op);
    try std.testing.expect(std.mem.findScalar(Op, ops, .call) == null);
    const add = std.mem.findScalar(Op, ops, .add) orelse return error.MissingAdd;
    const phi = f.insts.items(.lhs)[add];
    try std.testing.expectEqual(Op.phi, ops[phi]);
    try std.testing.expectEqual(2, f.phiArgsOf(phi).len);
}

test "inlining relocates a loop phi and its backedge after a caller jump" {
    const a = std.testing.allocator;
    var m: Module = .{};
    defer m.deinit(a);
    var b = try ssa.SsaBuilder.init(a, "countdown", &.{.u64}, .u64);
    defer b.deinit();
    const entry = try b.createBlock();
    const header = try b.createBlock();
    const body = try b.createBlock();
    const exit = try b.createBlock();
    b.switchToBlock(entry);
    try b.writeVar(0, entry, try b.param(0));
    try b.jump(header);
    b.switchToBlock(header);
    const count = try b.readVar(0, header);
    try b.branch(count, body, exit);
    b.switchToBlock(body);
    try b.writeVar(0, body, try b.sub(count, try b.constU64(1)));
    try b.jump(header);
    b.switchToBlock(exit);
    try b.ret(count);
    const id = try m.addFunction(a, try b.finish());
    var caller = try ssa.SsaBuilder.init(a, "caller", &.{.u64}, .u64);
    defer caller.deinit();
    caller.switchToBlock(try caller.createBlock());
    const x = try caller.param(0);
    const site = try caller.createBlock();
    try caller.jump(site);
    caller.switchToBlock(site);
    try caller.ret(try caller.call(id, .u64, &.{x}));
    _ = try m.addFunction(a, try caller.finish());
    try opt.validateModule(a, &m);
    try std.testing.expectEqual(1, try @import("inliner.zig").inlineSmallFunctions(a, &m, 260));
    try opt.validateModule(a, &m);
    const f = &m.functions.items[1];
    const ops = f.insts.items(.op);
    try std.testing.expect(std.mem.findScalar(Op, ops, .call) == null);
    const phi = std.mem.findScalar(Op, ops, .phi) orelse return error.MissingPhi;
    try std.testing.expectEqualSlices(BlockId, &.{ 1, 3 }, f.predsOf(2));
    for (f.phiArgsOf(phi)) |inc| {
        if (inc.block == 3) {
            try std.testing.expectEqual(Op.sub, ops[inc.value]);
            try std.testing.expectEqual(phi, f.insts.items(.lhs)[inc.value]);
            break;
        }
    } else return error.MissingBackedge;
}

test "specialization folds bool and tag branches, reuses clones and bounds growth" {
    const a = std.testing.allocator;
    var m: Module = .{};
    defer m.deinit(a);
    // System calls keep these graphs out of the ordinary inliner.
    for (0..10) |i| {
        const ty: ssa.IrType = if (i == 0) .i1 else .u64;
        var b = try ssa.SsaBuilder.init(a, "choose", &.{ty}, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const yes = try b.createBlock();
        const no = try b.createBlock();
        const flag = try b.param(0);
        try b.branch(if (i == 0) flag else try b.cmp(.cmp_eq, flag, try b.constU64(1)), yes, no);
        b.switchToBlock(yes);
        try b.ret(try b.syscall(20, &.{}));
        b.switchToBlock(no);
        try b.ret(try b.syscall(24, &.{}));
        const id = try m.addFunction(a, try b.finish());

        var c = try ssa.SsaBuilder.init(a, "calls", &.{ty}, .u64);
        defer c.deinit();
        c.switchToBlock(try c.createBlock());
        for ([_]u64{ 1, 1, 0, 2 }) |v| {
            if (ty == .i1 and v == 2) continue;
            _ = try c.call(id, .u64, &.{try c.constTyped(ty, v)});
        }
        try c.ret(try c.call(id, .u64, &.{try c.param(0)}));
        _ = try m.addFunction(a, try c.finish());
    }
    _ = try opt.optimizeModuleWithOptions(a, &m, .{ .level = .dev });
    try std.testing.expectEqual(20, m.functions.items.len);
    _ = try opt.optimizeModuleWithOptions(a, &m, .{ .jobs = 18 });
    try opt.validateModule(a, &m);
    try std.testing.expectEqual(36, m.functions.items.len);
    for (0..10) |i| {
        const generic = &m.functions.items[2 * i];
        try std.testing.expect(std.mem.findScalar(Op, generic.insts.items(.op), .branch) != null);
        const caller = &m.functions.items[2 * i + 1];
        var calls: usize = 0;
        for (caller.insts.items(.op), caller.insts.items(.aux)) |op, target| {
            if (op != .call) continue;
            const expected = if (i >= 8 or calls >= 3) 2 * i else 20 + 2 * i + @as(usize, @intFromBool(calls == 2));
            try std.testing.expectEqual(expected, target);
            calls += 1;
        }
        try std.testing.expectEqual(@as(usize, if (i == 0) 4 else 5), calls);
    }
    for (m.functions.items[20..], 0..) |*clone, i| {
        try std.testing.expect(clone.insts.len < m.functions.items[i / 2 * 2].insts.len);
        const ops = clone.insts.items(.op);
        try std.testing.expect(std.mem.findScalar(Op, ops, .branch) == null);
        try std.testing.expectEqual(1, std.mem.countScalar(Op, ops, .syscall));
        const call = std.mem.findScalar(Op, ops, .syscall).?;
        try std.testing.expectEqual(@as(u32, if (i % 2 == 0) 20 else 24), clone.insts.items(.aux)[call]);
    }
}

test "specialization binds multiple discriminants and preserves dynamic payload" {
    const a = std.testing.allocator;
    var m: Module = .{};
    defer m.deinit(a);
    var b = try ssa.SsaBuilder.init(a, "dispatch", &.{ .i1, .u64, .u64 }, .u64);
    defer b.deinit();
    b.switchToBlock(try b.createBlock());
    const check = try b.createBlock();
    const yes = try b.createBlock();
    const no = try b.createBlock();
    const flag = try b.param(0);
    const tag = try b.param(1);
    const payload = try b.param(2);
    try b.branch(flag, check, no);
    b.switchToBlock(check);
    try b.branch(try b.cmp(.cmp_eq, tag, try b.constU64(0x100000001)), yes, no);
    b.switchToBlock(yes);
    try b.ret(try b.syscall(20, &.{payload}));
    b.switchToBlock(no);
    try b.ret(try b.syscall(24, &.{}));
    const id = try m.addFunction(a, try b.finish());
    var c = try ssa.SsaBuilder.init(a, "caller", &.{.u64}, .u64);
    defer c.deinit();
    c.switchToBlock(try c.createBlock());
    try c.ret(try c.call(id, .u64, &.{ try c.constTyped(.i1, 1), try c.constU64(0x100000001), try c.param(0) }));
    _ = try m.addFunction(a, try c.finish());
    _ = try opt.optimizeModule(a, &m);
    try opt.validateModule(a, &m);
    try std.testing.expectEqual(3, m.functions.items.len);
    const f = &m.functions.items[2];
    const ops = f.insts.items(.op);
    try std.testing.expect(std.mem.findScalar(Op, ops, .branch) == null);
    const call = std.mem.findScalar(Op, ops, .syscall) orelse return error.MissingCall;
    try std.testing.expectEqual(20, f.insts.items(.aux)[call]);
    const input = f.insts.get(f.callArgsOf(call)[0]);
    try std.testing.expectEqual(Op.param, input.op);
    try std.testing.expectEqual(2, input.aux);
}

test "devirt resolves equal targets, guards a mixed select and leaves opaque parameters alone" {
    const a = std.testing.allocator;
    const Source = enum { known, mixed, unknown };
    for ([_]Source{ .known, .mixed, .unknown }) |source| {
        var m: Module = .{};
        defer m.deinit(a);
        var target = try ssa.SsaBuilder.init(a, "identity", &.{.u64}, .u64);
        defer target.deinit();
        target.switchToBlock(try target.createBlock());
        try target.ret(try target.param(0));
        const id = try m.addFunction(a, try target.finish());
        var b = try ssa.SsaBuilder.init(a, "dispatch", &.{ .i1, .ptr, .u64 }, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const cond = try b.param(0);
        const other = try b.param(1);
        const arg = try b.param(2);
        const expected = try b.fnPtr(id);
        const callee = switch (source) {
            .known => try b.select(.ptr, cond, expected, try b.fnPtr(id)),
            .mixed => try b.select(.ptr, cond, expected, other),
            .unknown => other,
        };
        try b.ret(try b.callIndirect(callee, .u64, &.{arg}));
        const caller = try m.addFunction(a, try b.finish());
        try opt.validateModule(a, &m);
        const changed = try @import("devirt.zig").run(a, &m, caller);
        try std.testing.expectEqual(source != .unknown, changed != 0);
        try opt.validateModule(a, &m);
        const f = &m.functions.items[caller];
        const ops = f.insts.items(.op);
        const direct = std.mem.findScalar(Op, ops, .call);
        try std.testing.expectEqual(source != .unknown, direct != null);
        if (direct) |index| try std.testing.expectEqual(id, f.insts.items(.aux)[index]);
        try std.testing.expectEqual(source != .known, std.mem.findScalar(Op, ops, .call_indirect) != null);
    }
}

test "function edges preserve order across SIMD boundaries and scalar tails" {
    const Edges = @import("remap.zig").Edges;
    var ops: [67]Op = @splat(.nop);
    ops[16] = .fn_ptr;
    ops[31] = .call;
    ops[32] = .call;
    ops[65] = .fn_ptr;
    ops[66] = .call;
    inline for (.{ false, true }) |pointers| {
        for (0..ops.len + 1) |len| {
            var edges = Edges{ .ops = ops[0..len] };
            for (ops[0..len], 0..) |op, i| {
                if (op == .call or (pointers and op == .fn_ptr))
                    try std.testing.expectEqual(@as(?usize, i), edges.next(pointers));
            }
            try std.testing.expectEqual(@as(?usize, null), edges.next(pointers));
        }
    }
}

comptime {
    _ = @import("tests/memory.zig");
    _ = @import("tests/control_flow.zig");
}

test "specialization decides masked tags only when both arguments are known" {
    const a = std.testing.allocator;
    var m: Module = .{};
    defer m.deinit(a);
    var b = try ssa.SsaBuilder.init(a, "mode", &.{ .u64, .u64 }, .u64);
    defer b.deinit();
    b.switchToBlock(try b.createBlock());
    const yes = try b.createBlock();
    const no = try b.createBlock();
    const raw = try b.param(0);
    const expected_tag = try b.param(1);
    const tag = try b.bitAnd(raw, try b.constU64(7));
    try b.branch(try b.cmp(.cmp_eq, tag, expected_tag), yes, no);
    b.switchToBlock(yes);
    try b.ret(try b.syscall(20, &.{}));
    b.switchToBlock(no);
    try b.ret(try b.syscall(24, &.{}));
    const id = try m.addFunction(a, try b.finish());

    var c = try ssa.SsaBuilder.init(a, "calls", &.{.u64}, .u64);
    defer c.deinit();
    c.switchToBlock(try c.createBlock());
    const flags = try c.constU64(10);
    const dynamic = try c.param(0);
    _ = try c.call(id, .u64, &.{ flags, dynamic });
    for ([_]u64{ 2, 3, 2 }) |mode| _ = try c.call(id, .u64, &.{ flags, try c.constU64(mode) });
    try c.ret(try c.call(id, .u64, &.{ dynamic, try c.constU64(2) }));
    _ = try m.addFunction(a, try c.finish());

    _ = try opt.optimizeModule(a, &m);
    try opt.validateModule(a, &m);
    try std.testing.expectEqual(4, m.functions.items.len);
    var targets: std.ArrayList(u32) = .empty;
    defer targets.deinit(a);
    const calls = m.functions.items[1].insts;
    for (calls.items(.op), calls.items(.aux)) |op, target| {
        if (op == .call) try targets.append(a, target);
    }
    try std.testing.expectEqualSlices(u32, &.{ id, 2, 3, 2, id }, targets.items);
    for (m.functions.items[2..], [_]u32{ 20, 24 }) |*clone, expected| {
        const ops = clone.insts.items(.op);
        try std.testing.expect(std.mem.findScalar(Op, ops, .branch) == null);
        const call = std.mem.findScalar(Op, ops, .syscall) orelse return error.MissingCall;
        try std.testing.expectEqual(expected, clone.insts.items(.aux)[call]);
    }
}

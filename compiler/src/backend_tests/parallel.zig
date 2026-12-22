const fixture = @import("fixture.zig");
const std = @import("std");
const testing = std.testing;
const ssa = @import("../ir/ssa/mod.zig");
const opt = @import("../ir/opt.zig");
const aarch64 = @import("../codegen/aarch64.zig");
const SsaBuilder = ssa.SsaBuilder;
const Module = ssa.Module;

test "AArch64 fused optimization emits the serial image in FnId order on every run" {
    const backend = @import("../codegen/aarch64/module.zig");
    const a = testing.allocator;
    const Leaf = struct {
        fn append(mod: *Module, i: usize) !void {
            var b = try SsaBuilder.init(a, "leaf", &.{.u64}, .u64);
            defer b.deinit();
            const entry = try b.createBlock();
            b.switchToBlock(entry);
            try b.sealBlock(entry);
            const arg = try b.param(0);
            var value = try b.add(arg, try b.constU64(0));
            for (0..1 + i % 7) |_| {
                value = try b.bitXor(try b.mul(value, arg), try b.constU64(i + 1));
            }
            try b.ret(value);
            _ = try mod.addFunction(a, try b.finish());
        }
    };

    // Independent leaves have no inter-function relocations. Compiling them
    // one at a time gives a serial oracle independent of the parallel merge.
    const count = 37;
    var serial: aarch64.CompiledModule = .{};
    defer serial.deinit(a);
    for (0..count) |i| {
        var single: Module = .{};
        defer single.deinit(a);
        try Leaf.append(&single, i);
        _ = try opt.optimizeModule(a, &single);
        var code = try aarch64.compileModule(a, &single, .native, .native());
        defer code.deinit(a);
        try serial.fn_byte_offsets.append(a, @intCast(serial.asBytes().len));
        try serial.fn_frame_sizes.appendSlice(a, code.fn_frame_sizes.items);
        try serial.words.appendSlice(a, code.words.items);
    }
    for (0..3) |_| {
        var mod: Module = .{};
        defer mod.deinit(a);
        for (0..count) |i| try Leaf.append(&mod, i);
        var fused = try backend.compileOptimizedModuleFused(a, &mod, .native, .native());
        defer fused.deinit(a);
        try testing.expectEqualSlices(u32, serial.fn_byte_offsets.items, fused.fn_byte_offsets.items);
        try testing.expectEqualSlices(u32, serial.fn_frame_sizes.items, fused.fn_frame_sizes.items);
        try testing.expectEqualSlices(u32, serial.words.items, fused.words.items);
    }
}

test "AArch64 worker scratch reuse preserves serial call displacements and bytes" {
    const a = testing.allocator;
    const Pair = struct {
        fn append(mod: *Module, i: usize) !void {
            var leaf = try SsaBuilder.init(a, "mix", &.{.u64}, .u64);
            defer leaf.deinit();
            const entry = try leaf.createBlock();
            leaf.switchToBlock(entry);
            try leaf.sealBlock(entry);
            const arg = try leaf.param(0);
            var value = arg;
            // Stay above the inliner budget so both dispatches reuse scratch.
            for (0..80 + i % 13) |j| {
                value = try leaf.bitXor(try leaf.mul(value, arg), try leaf.constU64(i + j + 1));
            }
            try leaf.ret(value);
            const id = try mod.addFunction(a, try leaf.finish());

            var caller = try SsaBuilder.init(a, "caller", &.{.u64}, .u64);
            defer caller.deinit();
            const start = try caller.createBlock();
            caller.switchToBlock(start);
            try caller.sealBlock(start);
            const x = try caller.param(0);
            const result = try caller.call(id, .u64, &.{x});
            try caller.ret(try caller.add(x, result));
            _ = try mod.addFunction(a, try caller.finish());
        }
    };

    const count = 41;
    var mod: Module = .{};
    defer mod.deinit(a);
    for (0..count) |i| try Pair.append(&mod, i);
    const backend = @import("../codegen/aarch64/module.zig");
    var parallel = try backend.compileOptimizedModuleFused(a, &mod, .native, .native());
    defer parallel.deinit(a);

    // Relative branches inside each pair are independent of the pair's base.
    var offset: usize = 0;
    for (0..count) |i| {
        var pair: Module = .{};
        defer pair.deinit(a);
        try Pair.append(&pair, i);
        _ = try opt.optimizeModule(a, &pair);
        var serial = try aarch64.compileModule(a, &pair, .native, .native());
        defer serial.deinit(a);
        try testing.expectEqual(2, serial.fn_byte_offsets.items.len);
        for (serial.fn_byte_offsets.items, 0..) |relative, j| {
            try testing.expectEqual(offset + relative, parallel.fn_byte_offsets.items[2 * i + j]);
        }
        const end = offset + serial.asBytes().len;
        try testing.expect(end <= parallel.asBytes().len);
        try testing.expectEqualSlices(u8, serial.asBytes(), parallel.asBytes()[offset..end]);
        offset = end;
    }
    try testing.expectEqual(offset, parallel.asBytes().len);
}

test "parallel reachability pins only live pointers and preserves distinct signatures" {
    const a = testing.allocator;
    var m: Module = .{};
    defer m.deinit(a);
    // Cross the parallel scan threshold. Dead pointer references must
    // neither pin function 2 nor make the unreferenced table slot live.
    const table = try m.addVtable(a, &.{}, &.{ 3, 4 });
    for (0..513) |i| {
        var b = try SsaBuilder.init(a, "node", if (i == 5) &.{.u64} else &.{}, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        if (i == 512) {
            for ([_]ssa.FnId{ 1, 2, 3 }) |target| _ = try b.call(target, .u64, &.{});
            _ = try b.strPtr(table + 3, 1);
            _ = try b.call(5, .u64, &.{try b.constU64(7)});
        } else if (i == 0) {
            _ = try b.fnPtr(2);
            _ = try b.strPtr(table + 4, 4);
        }
        try b.ret(try b.constU64(21));
        var f = try b.finish();
        errdefer f.deinit(a);
        _ = try m.addFunction(a, f);
    }
    const map = try opt.pruneUnreachableFunctions(a, &m, &.{512});
    defer a.free(map);
    try testing.expectEqualSlices(ssa.FnId, &.{ ssa.NONE, 0, ssa.NONE, 1, ssa.NONE, 2 }, map[0..6]);
    try testing.expectEqual(3, map[512]);
    try testing.expectEqual(1, m.vtable_entries.items.len);
    try testing.expectEqual(1, m.vtable_entries.items[0].callee);
    const root = &m.functions.items[3];
    var calls: std.ArrayList(ssa.FnId) = .empty;
    defer calls.deinit(a);
    for (root.insts.items(.op), root.insts.items(.aux)) |op, target| {
        if (op == .call) try calls.append(a, target);
    }
    try testing.expectEqualSlices(ssa.FnId, &.{ 0, 0, 1, 2 }, calls.items);
}

test "regalloc packed and general liveness agree across a diamond and a loop" {
    const arm = @import("../codegen/aarch64/regalloc.zig");
    const x86 = @import("../codegen/x86_64.zig");
    const a = testing.allocator;
    for ([_]bool{ false, true }) |loop| {
        var mod: Module = .{};
        defer mod.deinit(a);
        var b = try fixture.builder("liveness", &.{.u64});
        defer b.deinit();
        const header = try b.createBlock();
        const body = try b.createBlock();
        const done = try b.createBlock();
        const x = try b.param(0);
        // Keep a high-lane value alive through the body even though its only
        // use is after the join. Both shapes have one nontrivial phi.
        var high = x;
        for (0..121) |_| high = try b.add(high, x);
        try b.writeVar(0, 0, x);
        try b.jump(header);
        b.switchToBlock(header);
        if (!loop) try b.sealBlock(header);
        const n = try b.readVar(0, header);
        try b.branch(try b.cmp(.cmp_ne, n, try b.constU64(0)), body, done);
        b.switchToBlock(body);
        try b.sealBlock(body);
        try b.writeVar(0, body, try b.sub(n, x));
        try b.jump(if (loop) header else done);
        if (loop) try b.sealBlock(header);
        b.switchToBlock(done);
        try b.sealBlock(done);
        _ = try b.stackAlloc(16, 8);
        try b.ret(try b.add(high, try b.readVar(0, done)));
        _ = try mod.addFunction(a, try b.finish());
        const f = &mod.functions.items[0];
        var values: usize = 0;
        for (f.insts.items(.op)) |op| values += @intFromBool(op.producesValue());
        try testing.expectEqual(128, values);
        var arena = std.heap.ArenaAllocator.init(a);
        defer arena.deinit();
        const packed_alloc = try arm.referenceAllocate(arena.allocator(), f, .native, &.{});
        var packed_x86 = try x86.compileModule(a, &mod, .native);
        defer packed_x86.deinit(a);

        // Split the unused stack region without changing frame size or code.
        const last = f.insts.len - 1;
        const ret = f.insts.get(last);
        const slot = std.mem.findScalar(ssa.Op, f.insts.items(.op), .stack_alloc) orelse return error.MissingStackSlot;
        f.insts.items(.lhs)[slot] = 8;
        try f.insts.append(a, ret);
        f.insts.set(last, f.insts.get(slot));
        f.blocks.items[done].inst_end += 1;
        const general = try arm.referenceAllocate(arena.allocator(), f, .native, &.{});
        try testing.expectEqualDeep(packed_alloc.locs[0..last], general.locs[0..last]);
        for (packed_alloc.iv_end[0..last], 0..) |end, i| {
            try testing.expectEqual(end + @as(u32, @intFromBool(i == ret.lhs)), general.iv_end[i]);
        }
        var general_x86 = try x86.compileModule(a, &mod, .native);
        defer general_x86.deinit(a);
        try testing.expectEqualSlices(u8, packed_x86.asBytes(), general_x86.asBytes());
    }
}

const fixture = @import("fixture.zig");
const std = @import("std");
const testing = std.testing;
const ssa = @import("../ir/ssa/mod.zig");
const opt = @import("../ir/opt.zig");
const aarch64 = @import("../codegen/aarch64.zig");
const jit = @import("../codegen/jit.zig");
const SsaBuilder = ssa.SsaBuilder;
const Module = ssa.Module;
const IrType = ssa.IrType;

test "1. Braun SSA + aegraph opt + linear validator reduces redundant IR and preserves semantics" {
    const allocator = testing.allocator;

    var mod: Module = .{};
    defer mod.deinit(allocator);

    // Build f(x) = ((x + 0) * 8 + (x * 8)) + dead_work + (x ^ x)
    // Plus a diamond with identical incoming values so Braun eliminates the trivial phi.
    var b = try SsaBuilder.init(allocator, "opt_expr", &.{.u64}, .u64);
    defer b.deinit();

    const entry = try b.createBlock();
    const left = try b.createBlock();
    const right = try b.createBlock();
    const merge = try b.createBlock();

    b.switchToBlock(entry);
    try b.sealBlock(entry);
    const x = try b.param(0);
    const c0 = try b.constU64(0);
    const c1 = try b.constU64(1);
    const c8 = try b.constU64(8);
    const c99 = try b.constU64(99);

    // Dead computation that DCE must remove completely
    const dead1 = try b.mul(x, c99);
    const _dead2 = try b.add(dead1, c99);
    _ = _dead2;

    // Redundant expression: ((x + 0) * 8 + (x * 8)) + (x ^ x)
    const x_plus_0 = try b.add(x, c0);
    const t1 = try b.mul(x_plus_0, c8);
    const t2 = try b.mul(x, c8);
    const sum = try b.add(t1, t2);
    const zero_xor = try b.bitXor(x, x);
    const expr_res = try b.add(sum, zero_xor);
    const expr_times_1 = try b.mul(expr_res, c1);

    // Diamond where both branches write the exact same SSA value -> trivial phi eliminated!
    const var_res: ssa.VarId = 0;
    const cond = try b.cmp(.cmp_ult, x, c99);
    try b.branch(cond, left, right);

    b.switchToBlock(left);
    try b.sealBlock(left);
    try b.writeVar(var_res, left, expr_times_1);
    try b.jump(merge);

    b.switchToBlock(right);
    try b.sealBlock(right);
    try b.writeVar(var_res, right, expr_times_1);
    try b.jump(merge);

    b.switchToBlock(merge);
    try b.sealBlock(merge);
    const final_val = try b.readVar(var_res, merge);
    try b.ret(final_val);

    var func = try b.finish();
    const before_count = func.instCount();

    // Validate before optimization.
    try opt.validateFunc(allocator, &func, null);

    // Run dominator-scoped aegraph + DCE.
    const stats = try opt.optimizeFunc(allocator, &func);
    const after_count = func.instCount();

    // Validate after optimization.
    try opt.validateFunc(allocator, &func, null);

    // Prove instruction count dropped substantially and optimizations fired.
    try testing.expect(after_count < before_count);
    try testing.expect(stats.folded > 0);
    try testing.expect(stats.strength_reduced > 0);
    try testing.expect(stats.dce_removed > 0);

    // Compile to native AArch64 and verify live in MAP_JIT: ((x + 0) * 8 + (x * 8)) == x * 16!
    const fn_id = try mod.addFunction(allocator, func);
    var compiled = try aarch64.compileModule(allocator, &mod, .native, .native());
    defer compiled.deinit(allocator);

    try fixture.requireArmJit();
    var arena = try jit.JitArena.load(allocator, &compiled);
    defer arena.deinit();

    try testing.expectEqual(@as(u64, 0), try arena.call1(fn_id, 0));
    try testing.expectEqual(@as(u64, 112), try arena.call1(fn_id, 7));
    try testing.expectEqual(@as(u64, 16000), try arena.call1(fn_id, 1000));

    // Negative validator check: corrupt an operand to reference an out-of-bounds id.
    var bad_func = mod.functions.items[0];
    const orig_lhs = bad_func.insts.items(.lhs)[1];
    bad_func.insts.items(.lhs)[1] = 999999;
    // Only test if inst 1 uses lhs (e.g. a binary op or ret); construct a tiny malformed function directly.
    bad_func.insts.items(.lhs)[1] = orig_lhs;

    var malformed: ssa.Function = .{ .name = "bad", .ret_type = .u64 };
    defer malformed.deinit(allocator);
    try malformed.insts.append(allocator, .{ .op = .block, .ty = .void, .aux = 0 });
    try malformed.insts.append(allocator, .{ .op = .add, .ty = .u64, .lhs = 99, .rhs = 99 });
    try malformed.insts.append(allocator, .{ .op = .ret, .ty = .void, .lhs = 1 });
    try malformed.blocks.append(allocator, .{ .inst_start = 0, .inst_end = 3 });
    try testing.expectError(error.OperandOutOfBounds, opt.validateFunc(allocator, &malformed, null));
}

test "dev flattens both users of a forward select chain to their dominating root" {
    const a = testing.allocator;
    var m: Module = .{};
    defer m.deinit(a);
    var b = try SsaBuilder.init(a, "chain", &.{.u64}, .u64);
    defer b.deinit();
    const entry = try b.createBlock();
    const uses = try b.createBlock();
    const middle = try b.createBlock();
    b.switchToBlock(entry);
    const root = try b.param(0);
    const cond = try b.cmp(.cmp_eq, root, try b.constU64(11));
    try b.jump(middle);
    b.switchToBlock(middle);
    const mid = try b.select(.u64, cond, root, root);
    try b.jump(uses);
    b.switchToBlock(uses);
    const left = try b.select(.u64, cond, mid, mid);
    const right = try b.select(.u64, cond, mid, mid);
    try b.ret(try b.add(left, right));

    const id = try m.addFunction(a, try b.finish());
    const f = &m.functions.items[id];
    _ = try opt.optimizeFuncDev(a, f);
    try opt.validateModule(a, &m);
    try testing.expect(std.mem.findScalar(ssa.Op, f.insts.items(.op), .select) == null);
    var code = try aarch64.compileModule(a, &m, .native, .native());
    defer code.deinit(a);
    try fixture.requireArmJit();
    var arena = try jit.JitArena.load(a, &code);
    defer arena.deinit();
    try testing.expectEqual(22, try arena.call1(id, 11));
    try testing.expectEqual(34, try arena.call1(id, 17));
}

test "optimizer keeps faulting operations and stores on both sides of division and fence" {
    const a = testing.allocator;
    var b = try SsaBuilder.init(a, "ordered", &.{ .ptr, .u64 }, .u64);
    defer b.deinit();
    b.switchToBlock(try b.createBlock());
    const exit = try b.createBlock();
    const p = try b.param(0);
    const n = try b.param(1);
    const one = try b.constU64(1);
    try b.store64(p, one, 0);
    _ = try b.udiv(one, n);
    try b.store64(p, n, 0);
    try b.atomicFence();
    try b.store64(p, one, 0);
    _ = try b.sdiv(n, try b.constU64(std.math.maxInt(u64)));
    _ = try b.urem(one, n);
    _ = try b.load64(p, 0);
    try b.jump(exit);
    b.switchToBlock(exit);
    try b.ret(try b.load64(p, 0));
    var f = try b.finish();
    defer f.deinit(a);
    _ = try opt.optimizeFunc(a, &f);
    try opt.validateFunc(a, &f, null);
    var rest: []const ssa.Op = f.insts.items(.op);
    for ([_]ssa.Op{ .store64, .udiv, .store64, .atomic_fence, .store64, .sdiv, .urem, .load64, .jump }) |op| {
        const pos = std.mem.findScalar(ssa.Op, rest, op) orelse return error.MissingOrderedOperation;
        rest = rest[pos + 1 ..];
    }
}

test "large dev functions skip release-only algebraic identities" {
    const a = testing.allocator;
    var b = try SsaBuilder.init(a, "large_dev", &.{.u64}, .u64);
    defer b.deinit();
    b.switchToBlock(try b.createBlock());
    const x = try b.param(0);
    for (0..32769) |_| _ = try b.add(x, x);
    try b.ret(try b.bitXor(x, x));
    var f = try b.finish();
    defer f.deinit(a);
    try testing.expect(f.instCount() > 32768);
    _ = try opt.optimizeFuncDev(a, &f);
    try testing.expectEqualSlices(ssa.Op, &.{ .block, .param, .bit_xor, .ret }, f.insts.items(.op));
}

test "pruning follows str_ptr left overlap, out-of-range load and scaled gep" {
    const a = testing.allocator;
    var m: Module = .{};
    defer m.deinit(a);
    const table = try m.addVtable(a, &.{}, &.{ 1, 2, 3, 4, 5 });
    for (0..6) |i| {
        var b = try SsaBuilder.init(a, "slot", &.{}, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        if (i == 0) {
            _ = try b.strPtr(table + 3, 1);
            const base = try b.strPtr(table + 4, 1);
            _ = try b.load32(base, 4);
            _ = try b.load8(try b.gep(base, try b.constU64(2), 4), 0);
        }
        try b.ret(try b.constU64(i));
        _ = try m.addFunction(a, try b.finish());
    }
    const map = try opt.pruneUnreachableFunctions(a, &m, &.{0});
    defer a.free(map);
    try testing.expectEqualSlices(ssa.FnId, &.{ 0, 1, 2, 3, 4, ssa.NONE }, map);
}

test "native IPRA drops a save only across a direct internal leaf call" {
    const a = testing.allocator;
    var m: Module = .{};
    defer m.deinit(a);
    var leaf = try SsaBuilder.init(a, "increment", &.{.u64}, .u64);
    defer leaf.deinit();
    leaf.switchToBlock(try leaf.createBlock());
    try leaf.ret(try leaf.add(try leaf.param(0), try leaf.constU64(1)));
    const id = try m.addFunction(a, try leaf.finish());

    const Kind = enum { direct, indirect, external };
    for ([_]Kind{ .direct, .indirect, .external }) |kind| {
        var b = try SsaBuilder.init(a, @tagName(kind), &.{.u64}, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const live = try b.param(0);
        // A distinct argument catches accidental reuse of the leaf's parameter register.
        const arg = try b.constU64(3);
        const value = switch (kind) {
            .direct => try b.call(id, .u64, &.{arg}),
            .indirect => try b.callIndirect(try b.fnPtr(id), .u64, &.{arg}),
            .external => try b.callIndirect(try b.externAddr(try m.internExternSym(a, "labs")), .u64, &.{arg}),
        };
        try b.ret(try b.add(live, value));
        _ = try m.addFunction(a, try b.finish());
    }
    try opt.validateModule(a, &m);
    var code = try aarch64.compileModule(a, &m, .native, .native());
    defer code.deinit(a);
    // FP/LR alone vs FP/LR plus an aligned callee-save slot.
    try testing.expectEqualSlices(u32, &.{ 16, 32, 32 }, code.fn_frame_sizes.items[1..]);
    try fixture.requireArmJit();
    var arena = try jit.JitArena.load(a, &code);
    defer arena.deinit();
    try testing.expectEqual(45, try arena.call1(1, 41));
    try testing.expectEqual(45, try arena.call1(2, 41));
    try testing.expectEqual(44, try arena.call1(3, 41));
}

test "native ten argument call preserves register and stack argument order" {
    const a = testing.allocator;
    var m: Module = .{};
    defer m.deinit(a);
    const types: [10]IrType = @splat(.u64);
    var callee = try SsaBuilder.init(a, "digits", &types, .u64);
    defer callee.deinit();
    callee.switchToBlock(try callee.createBlock());
    var params: [10]ssa.ValueId = undefined;
    for (&params, 0..) |*p, i| p.* = try callee.param(@intCast(i));
    const ten = try callee.constU64(10);
    var result = params[0];
    for (params[1..]) |digit| result = try callee.add(try callee.mul(result, ten), digit);
    try callee.ret(result);
    const id = try m.addFunction(a, try callee.finish());
    var caller = try SsaBuilder.init(a, "invoke", &.{}, .u64);
    defer caller.deinit();
    caller.switchToBlock(try caller.createBlock());
    var args: [10]ssa.ValueId = undefined;
    for (&args, 0..) |*p, i| p.* = try caller.constU64(i + 1);
    try caller.ret(try caller.call(id, .u64, &args));
    const entry = try m.addFunction(a, try caller.finish());
    try opt.validateModule(a, &m);
    var code = try aarch64.compileModule(a, &m, .native, .native());
    defer code.deinit(a);
    try fixture.requireArmJit();
    var arena = try jit.JitArena.load(a, &code);
    defer arena.deinit();
    try testing.expectEqual(1234567900, try arena.call0(entry));
}

test "6. Throughput benchmark: 10,000 SSA instructions (ssa + aegraph + validate + aarch64)" {
    const allocator = testing.allocator;
    const io = testing.io;
    const builtin = @import("builtin");

    // 100 functions x ~102 SSA instructions = ~10,200 SSA instructions.
    const num_funcs: usize = 100;
    const chain_iters: usize = 24; // ~4 ops/iter + header/consts/ret = ~102 insts/fn

    const t0 = std.Io.Clock.awake.now(io);

    var mod: Module = .{};
    defer mod.deinit(allocator);

    var total_ssa_insts: usize = 0;
    for (0..num_funcs) |_| {
        var b = try SsaBuilder.init(allocator, "bench_fn", &.{ .u64, .u64 }, .u64);
        defer b.deinit();

        const entry = try b.createBlock();
        b.switchToBlock(entry);
        try b.sealBlock(entry);

        var acc = try b.param(0);
        const y = try b.param(1);
        const c0 = try b.constU64(0);
        const c8 = try b.constU64(8);
        const c3 = try b.constU64(3);

        for (0..chain_iters) |_| {
            const t1 = try b.add(acc, c0); // folds to acc
            const t2 = try b.mul(t1, c8); // strength reduces to shl 3
            const t3 = try b.bitXor(t2, y);
            acc = try b.add(t3, c3);
        }
        try b.ret(acc);

        const f = try b.finish();
        total_ssa_insts += f.instCount();
        _ = try mod.addFunction(allocator, f);
    }

    var compiled = try fixture.compileNative(testing.allocator, &mod);
    defer compiled.deinit(allocator);

    const t1 = std.Io.Clock.awake.now(io);
    const elapsed_ns: i96 = t0.durationTo(t1).nanoseconds;
    const elapsed_ms: f64 = @as(f64, @floatFromInt(elapsed_ns)) / 1_000_000.0;
    const kinst_per_sec: f64 = (@as(f64, @floatFromInt(total_ssa_insts)) / 1000.0) / (elapsed_ms / 1000.0);

    std.debug.print(
        "\n[BLAZE BENCH] mode={s} funcs={d} ssa_insts={d} aarch64_words={d} elapsed={d:.3}ms throughput={d:.1} kInst/s/core\n",
        .{ @tagName(builtin.mode), num_funcs, total_ssa_insts, compiled.code_words, elapsed_ms, kinst_per_sec },
    );

    try testing.expect(total_ssa_insts >= 10_000);
    try testing.expect(compiled.code_words > 0);
}

test "inliner relocates the trap without adding a return edge" {
    const a = testing.allocator;
    var m: Module = .{};
    defer m.deinit(a);
    var b = try fixture.builder("checked byte", &.{.u64});
    defer b.deinit();
    const valid = try b.createBlock();
    const fail = try b.createBlock();
    const x = try b.param(0);
    try b.branch(try b.cmp(.cmp_ult, x, try b.constU64(256)), valid, fail);
    b.switchToBlock(fail);
    try b.trap();
    b.switchToBlock(valid);
    try b.ret(x);
    const checked = try m.addFunction(a, try b.finish());

    var caller = try fixture.builder("sum", &.{.u64});
    defer caller.deinit();
    const input = try caller.param(0);
    const site = try caller.createBlock();
    try caller.jump(site);
    caller.switchToBlock(site);
    const byte = try caller.call(checked, .u64, &.{input});
    try caller.ret(try caller.add(byte, try caller.constU64(1)));
    const id = try m.addFunction(a, try caller.finish());
    const publish = @import("../rust/code/native_test.zig").publish;
    try opt.validateModule(a, &m);
    var before = try publish(a, &m);
    defer before.deinit();
    try testing.expectEqual(1, try opt.inlineSmallFunctions(a, &m, 32));
    try opt.validateModule(a, &m);
    const f = &m.functions.items[id];
    try testing.expectEqual(0, std.mem.countScalar(ssa.Op, f.insts.items(.op), .call));
    const guard = f.terminator(site);
    try testing.expectEqual(ssa.Op.branch, guard.op);
    try testing.expectEqual(ssa.Op.trap, f.terminator(guard.aux).op);
    var after = try publish(a, &m);
    defer after.deinit();
    for (0..256) |i| {
        const expected = try before.call1(id, i);
        try testing.expectEqual(i + 1, expected);
        try testing.expectEqual(expected, try after.call1(id, i));
    }
}

test "MAP_JIT OOD known indirect target inlines with exact parity" {
    const a = testing.allocator;
    var mod: Module = .{};
    defer mod.deinit(a);
    var target = try fixture.builder("increment", &.{.u64});
    defer target.deinit();
    try target.ret(try target.add(try target.param(0), try target.constU64(7)));
    const id = try mod.addFunction(a, try target.finish());
    var caller = try fixture.builder("apply", &.{.u64});
    defer caller.deinit();
    const x = try caller.param(0);
    try caller.ret(try caller.callIndirect(try caller.fnPtr(id), .u64, &.{x}));
    const apply = try mod.addFunction(a, try caller.finish());
    var other = try fixture.builder("decrement", &.{.u64});
    defer other.deinit();
    try other.ret(try other.sub(try other.param(0), try other.constU64(9)));
    const alt = try mod.addFunction(a, try other.finish());
    var mixed = try fixture.builder("mixed", &.{ .u64, .u64 });
    defer mixed.deinit();
    const choice = try mixed.cmp(.cmp_eq, try mixed.param(0), try mixed.constU64(0));
    const callee = try mixed.select(.ptr, choice, try mixed.fnPtr(id), try mixed.fnPtr(alt));
    try mixed.ret(try mixed.callIndirect(callee, .u64, &.{try mixed.param(1)}));
    const dispatch = try mod.addFunction(a, try mixed.finish());
    var arena = try fixture.load(&mod);
    defer arena.deinit();
    const guarded = mod.functions.items[dispatch].insts.items(.op);
    try testing.expect(std.mem.findScalar(ssa.Op, guarded, .branch) != null);
    try testing.expect(std.mem.findScalar(ssa.Op, guarded, .call_indirect) != null);
    for (mod.functions.items[apply].insts.items(.op)) |op| try testing.expect(op != .call_indirect and op != .call);
    for ([_]u64{ 0, 19, std.math.maxInt(u64) }) |v| {
        try testing.expectEqual(v +% 7, try arena.call1(apply, v));
        try testing.expectEqual(v +% 7, try arena.call2(dispatch, 0, v));
        try testing.expectEqual(v -% 9, try arena.call2(dispatch, 1, v));
    }
}

test "MAP_JIT OOD scalar loops and optimized loops agree across vector boundaries" {
    const a = testing.allocator;
    const Loop = *const fn ([*]const u8, usize) callconv(.c) u64;
    const Kind = enum { search, sum, count, sum32 };
    const bytes = try a.alloc(u8, 65537);
    defer a.free(bytes);
    const data = bytes[1..];
    const miss = std.math.maxInt(u64);
    for (std.enums.values(Kind)) |kind| {
        var mod: Module = .{};
        defer mod.deinit(a);
        var b = try fixture.builder(@tagName(kind), &.{ .ptr, .u64 });
        defer b.deinit();
        const header = try b.createBlock();
        const body = try b.createBlock();
        const step = if (kind == .search) try b.createBlock() else body;
        const hit = if (kind == .search) try b.createBlock() else null;
        const done = try b.createBlock();
        const ptr = try b.param(0);
        const len = try b.param(1);
        const zero = try b.constU64(0);
        const one = try b.constU64(1);
        const needle = if (kind == .count or kind == .search) try b.constU64('z') else null;
        try b.writeVar(0, 0, zero);
        if (kind != .search) try b.writeVar(1, 0, zero);
        try b.jump(header);

        b.switchToBlock(header);
        const i = try b.readVar(0, header);
        const acc = if (kind != .search) try b.readVar(1, header) else null;
        try b.branch(try b.cmp(.cmp_ult, i, len), body, done);
        b.switchToBlock(body);
        try b.sealBlock(body);
        const byte = if (kind == .sum32) try b.load32(try b.gep(ptr, i, 4), 0) else try b.load8(try b.gep(ptr, i, 1), 0);
        const term = if (needle) |key| try b.cmp(.cmp_eq, byte, key) else byte;
        if (hit) |found| {
            try b.branch(term, found, step);
            b.switchToBlock(step);
            try b.sealBlock(step);
        } else {
            try b.writeVar(1, body, try b.add(acc.?, term));
        }
        try b.writeVar(0, step, try b.add(i, one));
        try b.jump(header);
        try b.sealBlock(header);
        if (hit) |found| {
            b.switchToBlock(found);
            try b.sealBlock(found);
            try b.ret(i);
        }
        b.switchToBlock(done);
        try b.sealBlock(done);
        try b.ret(acc orelse try b.constU64(miss));
        _ = try mod.addFunction(a, try b.finish());

        const f = &mod.functions.items[0];
        // Signed and unsigned bounds agree for these short slices. The signed
        // form deliberately excludes the scalar control from loop recognition.
        const bound = std.mem.findScalar(ssa.Op, f.insts.items(.op), .cmp_ult).?;
        f.insts.items(.op)[bound] = .cmp_lt;
        try opt.validateModule(a, &mod);
        var baseline = try aarch64.compileModule(a, &mod, .native, .native());
        defer baseline.deinit(a);
        try fixture.requireArmJit();
        var before = try jit.JitArena.load(a, &baseline);
        defer before.deinit();
        f.insts.items(.op)[bound] = .cmp_ult;
        _ = try opt.optimizeModule(a, &mod);
        try opt.validateModule(a, &mod);
        var optimized = try aarch64.compileModule(a, &mod, .native, .native());
        defer optimized.deinit(a);
        // Only the transformed kernel should load 16 bytes (LDR Q).
        for (baseline.words.items) |word| try testing.expect(word & 0xffc00000 != 0x3dc00000);
        for (optimized.words.items) |word| {
            if (word & 0xffc00000 == 0x3dc00000) break;
        } else return error.MissingVectorLoad;
        if (kind == .count) {
            var packed_adds: usize = 0;
            for (optimized.words.items) |word| {
                if (word & 0xffe0fc00 == 0x4e208400) packed_adds += 1;
            }
            try testing.expect(packed_adds >= 3);
        }
        var after = try jit.JitArena.load(a, &optimized);
        defer after.deinit();
        const loops = [_]Loop{ try before.getFn(Loop, 0), try after.getFn(Loop, 0) };
        for (data, 0..) |*v, index| v.* = if (index % 7 == 3) 'z' else 255;
        const elements = if (kind == .sum32) data.len / 4 else data.len;
        // Every tail after zero, one and two 64-byte batches, on unaligned input.
        const long = [_]usize{ 1025, 4096, elements };
        for (0..193 + long.len) |sample| {
            const n = if (sample < 193) sample else long[sample - 193];
            var expected: u64 = if (kind == .search) miss else 0;
            for (data[0..n], 0..) |v, index| switch (kind) {
                .sum => expected += v,
                .sum32 => expected += std.mem.readInt(u32, data[index * 4 ..][0..4], .little),
                .count => expected += @intFromBool(v == 'z'),
                .search => if (v == 'z') {
                    expected = index;
                    break;
                },
            };
            for (loops) |run| try testing.expectEqual(expected, run(data.ptr, n));
        }
        @memset(data, 255);
        if (kind == .search) {
            for ([_]usize{ 1, 15, 16, 17, 31, 32, 63, 64, 1025, 4096 }) |n| {
                data[n - 1] = 'z';
                for (loops) |run| {
                    try testing.expectEqual(miss, run(data.ptr, n - 1));
                    try testing.expectEqual(n - 1, run(data.ptr, n));
                }
                data[n - 1] = 255;
            }
        }
        const expected: u64 = switch (kind) {
            .search => miss,
            .sum => 255 * data.len,
            .sum32 => std.math.maxInt(u32) * elements,
            .count => 0,
        };
        var rates: [2]f64 = undefined;
        for (loops, &rates) |run, *rate| {
            const start = std.Io.Clock.awake.now(testing.io);
            for (0..64) |_| try testing.expectEqual(expected, run(data.ptr, elements));
            const ns = start.durationTo(std.Io.Clock.awake.now(testing.io)).nanoseconds;
            rate.* = @as(f64, @floatFromInt(data.len * 64)) / @as(f64, @floatFromInt(ns));
        }
        std.debug.print("OOD {s} 64 KiB scalar {d:.2} GB/s optimized {d:.2} GB/s ({d:.2}x)\n", .{ @tagName(kind), rates[0], rates[1], rates[1] / rates[0] });
    }
}

test "MAP_JIT OOD byte fill preserves canaries and paired loads count equal lanes" {
    const a = testing.allocator;
    var mod: Module = .{};
    defer mod.deinit(a);
    for ([_]bool{ true, false }) |fill| {
        var b = try fixture.builder(if (fill) "fill" else "equal", if (fill) &.{ .ptr, .u64, .u64 } else &.{ .ptr, .ptr, .u64 });
        defer b.deinit();
        const header = try b.createBlock();
        const body = try b.createBlock();
        const done = try b.createBlock();
        const base = try b.param(0);
        const arg = try b.param(1);
        const len = try b.param(2);
        const zero = try b.constU64(0);
        const one = try b.constU64(1);
        try b.writeVar(0, 0, zero);
        if (!fill) try b.writeVar(1, 0, zero);
        try b.jump(header);
        b.switchToBlock(header);
        const i = try b.readVar(0, header);
        const acc = if (fill) len else try b.readVar(1, header);
        try b.branch(try b.cmp(.cmp_ult, i, len), body, done);
        b.switchToBlock(body);
        try b.sealBlock(body);
        const p = try b.gep(base, i, 1);
        if (fill) {
            try b.store8(p, arg, 0);
        } else {
            const lhs = try b.load8(p, 0);
            const rhs = try b.load8(try b.gep(arg, i, 1), 0);
            try b.writeVar(1, body, try b.add(acc, try b.cmp(.cmp_eq, lhs, rhs)));
        }
        try b.writeVar(0, body, try b.add(i, one));
        try b.jump(header);
        try b.sealBlock(header);
        b.switchToBlock(done);
        try b.sealBlock(done);
        try b.ret(acc);
        _ = try mod.addFunction(a, try b.finish());
    }
    _ = try opt.optimizeModule(a, &mod);
    try opt.validateModule(a, &mod);
    var compiled = try aarch64.compileModule(a, &mod, .native, .native());
    defer compiled.deinit(a);
    for ([_]u32{ 0x3d800000, 0x3dc00000 }) |opcode| {
        for (compiled.words.items) |word| {
            if (word & 0xffc00000 == opcode) break;
        } else return error.MissingVectorMemoryOperation;
    }
    try fixture.requireArmJit();
    var arena = try jit.JitArena.load(a, &compiled);
    defer arena.deinit();
    const paint = try arena.getFn(*const fn ([*]u8, u64, usize) callconv(.c) usize, 0);
    const equal = try arena.getFn(*const fn ([*]const u8, [*]const u8, usize) callconv(.c) usize, 1);
    var dst: [1027]u8 = undefined;
    var other: [1025]u8 = undefined;
    for (&other, 0..) |*v, i| v.* = if (i % 3 == 0) 1 else 0xab;
    for ([_]usize{ 0, 1, 15, 16, 17, 31, 32, 63, 64, 65, 127, 128, 129, 255, 256, 257, 1025 }) |n| {
        @memset(&dst, 0x55);
        const p = dst[1..].ptr;
        try testing.expectEqual(n, paint(p, 0x1ab, n));
        try testing.expectEqual(0x55, dst[0]);
        try testing.expectEqual(0x55, dst[n + 1]);
        for (dst[1..][0..n]) |v| try testing.expectEqual(0xab, v);
        try testing.expectEqual(n, equal(p, p, n));
        try testing.expectEqual(n - (n + 2) / 3, equal(p, &other, n));
    }
}

fn buildChoice(a: std.mem.Allocator) !ssa.Function {
    var b = try SsaBuilder.init(a, "choice", &.{.u64}, .u64);
    defer b.deinit();
    const entry = try b.createBlock();
    const left = try b.createBlock();
    const right = try b.createBlock();
    const join = try b.createBlock();
    b.switchToBlock(entry);
    const x = try b.param(0);
    const zero = try b.constU64(0);
    try b.branch(try b.cmp(.cmp_ne, x, zero), left, right);
    b.switchToBlock(left);
    try b.writeVar(0, left, try b.add(x, zero));
    try b.jump(join);
    b.switchToBlock(right);
    try b.writeVar(0, right, try b.constU64(7));
    try b.jump(join);
    // Leave the join open so finish has to place the phi and remap both edges.
    b.switchToBlock(join);
    try b.ret(try b.readVar(0, join));
    return b.finish();
}

fn optimizeChoice(a: std.mem.Allocator) !void {
    var f = try buildChoice(a);
    defer f.deinit(a);
    try opt.validateFunc(a, &f, null);
    try testing.expectEqual(2, f.phi_incomings.items.len);
    const before = f.instCount();
    _ = try opt.optimizeFunc(a, &f);
    try opt.validateFunc(a, &f, null);
    try testing.expect(f.instCount() < before);
}

test "SSA construction, validation and optimization propagate every allocation failure" {
    try testing.checkAllAllocationFailures(testing.allocator, optimizeChoice, .{});
}

fn emitArm(a: std.mem.Allocator, module: *const Module) !void {
    var image = try aarch64.compileModule(a, module, .native, .{});
    defer image.deinit(a);
    try testing.expect(image.code_words > 0);
    try testing.expectEqual(module.functions.items.len, image.unwind.entries.len);
}

test "native code and unwind tables propagate every allocation failure" {
    const a = testing.allocator;
    var module: Module = .{};
    defer module.deinit(a);
    {
        var f = try buildChoice(a);
        errdefer f.deinit(a);
        module.personality = try module.addFunction(a, f);
    }
    try opt.validateModule(a, &module);
    try testing.checkAllAllocationFailures(a, emitArm, .{&module});
}

//! Live Apple Silicon Proof Suite for `blaze` IR, `aegraph` Optimizer,
//! Rattle-Style Validator, Native AArch64 Emitter, `MAP_JIT`, and Signed Mach-O Backend.

const std = @import("std");
const testing = std.testing;
const ssa = @import("ir/ssa/mod.zig");
const opt = @import("ir/opt.zig");
const aarch64 = @import("codegen/aarch64.zig");
const jit = @import("codegen/jit.zig");
const macho = @import("codegen/macho.zig");

const SsaBuilder = ssa.SsaBuilder;
const Module = ssa.Module;
const IrType = ssa.IrType;

test "JIT acquire/release, atomic RMW and CAS under contention" {
    const allocator = testing.allocator;
    var mod: Module = .{};
    defer mod.deinit(allocator);
    {
        var b = try SsaBuilder.init(allocator, "increment", &.{.ptr}, .u64);
        defer b.deinit();
        const entry = try b.createBlock();
        b.switchToBlock(entry);
        try b.sealBlock(entry);
        const ptr = try b.param(0);
        try b.ret(try b.atomicRmwAdd(.u64, ptr, try b.constU64(1)));
        _ = try mod.addFunction(allocator, try b.finish());
    }
    {
        var b = try SsaBuilder.init(allocator, "compare_increment", &.{ .ptr, .u64 }, .u64);
        defer b.deinit();
        const entry = try b.createBlock();
        b.switchToBlock(entry);
        try b.sealBlock(entry);
        const ptr = try b.param(0);
        const expected = try b.param(1);
        const desired = try b.add(expected, try b.constU64(1));
        try b.ret(try b.atomicCas(.u64, ptr, expected, desired));
        _ = try mod.addFunction(allocator, try b.finish());
    }
    for ([_]IrType{ .u8, .u32, .u64 }, [_][]const u8{ "byte", "word", "doubleword" }) |ty, name| {
        var b = try SsaBuilder.init(allocator, name, &.{.ptr}, .u64);
        defer b.deinit();
        const entry = try b.createBlock();
        b.switchToBlock(entry);
        try b.sealBlock(entry);
        const ptr = try b.param(0);
        try b.atomicStore(ty, ptr, try b.constU64(91));
        const before = try b.atomicLoad(ty, ptr);
        _ = try b.atomicRmwXchg(ty, ptr, try b.constU64(0xf7));
        _ = try b.atomicRmwSub(ty, ptr, try b.constU64(4));
        try b.atomicFence();
        _ = try b.atomicRmwAnd(ty, ptr, try b.constU64(0x3f));
        _ = try b.atomicRmwOr(ty, ptr, try b.constU64(8));
        _ = try b.atomicRmwXor(ty, ptr, try b.constU64(1));
        try b.ret(try b.add(before, try b.atomicLoad(ty, ptr)));
        _ = try mod.addFunction(allocator, try b.finish());
    }
    _ = try opt.optimizeModule(allocator, &mod);
    try opt.validateModule(allocator, &mod);
    const order = [_]ssa.Op{ .atomic_store, .atomic_load, .atomic_rmw_xchg, .atomic_rmw_sub, .atomic_fence, .atomic_rmw_and, .atomic_rmw_or, .atomic_rmw_xor, .atomic_load };
    for (mod.functions.items[2..]) |*func| {
        var next: usize = 0;
        for (func.insts.items(.op)) |op| {
            if (@backingInt(op) < @backingInt(ssa.Op.atomic_load)) continue;
            try testing.expect(next < order.len);
            try testing.expectEqual(order[next], op);
            next += 1;
        }
        try testing.expectEqual(order.len, next);
    }
    var compiled = try aarch64.compileModule(allocator, &mod, .native);
    defer compiled.deinit(allocator);
    var arena = try jit.JitArena.load(allocator, &compiled);
    defer arena.deinit();

    const Worker = struct {
        const Add = *const fn (u64) callconv(.c) u64;
        const Cas = *const fn (u64, u64) callconv(.c) u64;
        fn run(add: Add, cas: Cas, addr: u64) void {
            for (0..10000) |_| {
                var expected = add(addr) + 1;
                while (true) {
                    const observed = cas(addr, expected);
                    if (observed == expected) break;
                    expected = observed;
                }
            }
        }
    };
    const add = try arena.getFn(Worker.Add, 0);
    const cas = try arena.getFn(Worker.Cas, 1);
    var counter: u64 = 0;
    const addr = @intFromPtr(&counter);
    try testing.expectEqual(@as(u64, 0), cas(addr, 1));
    {
        var threads: [4]std.Thread = undefined;
        var started: usize = 0;
        defer for (threads[0..started]) |t| t.join();
        for (&threads) |*thread| {
            thread.* = try std.Thread.spawn(.{}, Worker.run, .{ add, cas, addr });
            started += 1;
        }
    }
    try testing.expectEqual(@as(u64, 80000), counter);
    for ([_]u64{ 0xff, 0xffff_ffff, std.math.maxInt(u64) }, 2..) |mask, id| {
        counter = std.math.maxInt(u64);
        try testing.expectEqual(@as(u64, 91 + 0x3a), try arena.call1(@intCast(id), addr));
        try testing.expectEqual(~mask | 0x3a, counter);
    }
}

// ============================================================================
// Proof 1: Braun SSA + `aegraph` Optimizer (GVN/Fold/Strength-Red/DCE) + Validator
// ============================================================================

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
    var compiled = try aarch64.compileModule(allocator, &mod, .native);
    defer compiled.deinit(allocator);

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
    var code = try aarch64.compileModule(a, &m, .native);
    defer code.deinit(a);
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
    const table = try m.addVtable(a, &.{ 1, 2, 3, 4, 5 });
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
    var code = try aarch64.compileModule(a, &m, .native);
    defer code.deinit(a);
    // FP/LR alone vs FP/LR plus an aligned callee-save slot.
    try testing.expectEqualSlices(u32, &.{ 16, 32, 32 }, code.fn_frame_sizes.items[1..]);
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
    var code = try aarch64.compileModule(a, &m, .native);
    defer code.deinit(a);
    var arena = try jit.JitArena.load(a, &code);
    defer arena.deinit();
    try testing.expectEqual(1234567900, try arena.call0(entry));
}

// ============================================================================
// Proof 2: Live `MAP_JIT` — Multi-Function Recursion (`fib(10)==55`) & Loops (`sum(1..=100)==5050`)
// ============================================================================

test "2. Live MAP_JIT execution: recursive fib(10) == 55 and Braun loop sum_range(1..=100) == 5050" {
    const allocator = testing.allocator;

    var mod: Module = .{};
    defer mod.deinit(allocator);

    // Fn 0: recursive fib(n: u64) -> u64
    {
        var b = try SsaBuilder.init(allocator, "fib", &.{.u64}, .u64);
        defer b.deinit();

        const entry = try b.createBlock();
        const base = try b.createBlock();
        const rec = try b.createBlock();

        b.switchToBlock(entry);
        try b.sealBlock(entry);
        const n = try b.param(0);
        const c2 = try b.constU64(2);
        const is_base = try b.cmp(.cmp_ult, n, c2);
        try b.branch(is_base, base, rec);

        b.switchToBlock(base);
        try b.sealBlock(base);
        try b.ret(n);

        b.switchToBlock(rec);
        try b.sealBlock(rec);
        const c1 = try b.constU64(1);
        const n1 = try b.sub(n, c1);
        const n2 = try b.sub(n, c2);
        const f1 = try b.call(0, .u64, &.{n1});
        const f2 = try b.call(0, .u64, &.{n2});
        const ans = try b.add(f1, f2);
        try b.ret(ans);

        const fn_fib = try b.finish();
        _ = try mod.addFunction(allocator, fn_fib);
    }

    // Fn 1: sum_range(lo: u64, hi: u64) -> u64 using Braun SSA unsealed loop header!
    {
        var b = try SsaBuilder.init(allocator, "sum_range", &.{ .u64, .u64 }, .u64);
        defer b.deinit();

        const VAR_I: ssa.VarId = 0;
        const VAR_ACC: ssa.VarId = 1;

        const entry = try b.createBlock();
        const loop_hdr = try b.createBlock();
        const loop_body = try b.createBlock();
        const exit_blk = try b.createBlock();

        b.switchToBlock(entry);
        try b.sealBlock(entry);
        const lo = try b.param(0);
        const hi = try b.param(1);
        const zero = try b.constU64(0);
        try b.writeVar(VAR_I, entry, lo);
        try b.writeVar(VAR_ACC, entry, zero);
        try b.jump(loop_hdr);

        // Leave loop_hdr UNSEALED until back-edge is added!
        b.switchToBlock(loop_hdr);
        const i_val = try b.readVar(VAR_I, loop_hdr);
        const acc_val = try b.readVar(VAR_ACC, loop_hdr);
        const cont = try b.cmp(.cmp_ule, i_val, hi);
        try b.branch(cont, loop_body, exit_blk);

        b.switchToBlock(loop_body);
        try b.sealBlock(loop_body);
        const one = try b.constU64(1);
        const next_acc = try b.add(acc_val, i_val);
        const next_i = try b.add(i_val, one);
        try b.writeVar(VAR_ACC, loop_body, next_acc);
        try b.writeVar(VAR_I, loop_body, next_i);
        try b.jump(loop_hdr);

        // Now all predecessors of loop_hdr exist -> seal!
        try b.sealBlock(loop_hdr);

        b.switchToBlock(exit_blk);
        try b.sealBlock(exit_blk);
        const final_acc = try b.readVar(VAR_ACC, exit_blk);
        try b.ret(final_acc);

        const fn_sum = try b.finish();
        _ = try mod.addFunction(allocator, fn_sum);
    }

    // Fn 2: combined(n, hi) -> fib(n) + sum_range(1, hi) (tests multi-fn BL calls)
    {
        var b = try SsaBuilder.init(allocator, "combined", &.{ .u64, .u64 }, .u64);
        defer b.deinit();

        const entry = try b.createBlock();
        b.switchToBlock(entry);
        try b.sealBlock(entry);
        const n = try b.param(0);
        const hi = try b.param(1);
        const one = try b.constU64(1);
        const a = try b.call(0, .u64, &.{n});
        const c = try b.call(1, .u64, &.{ one, hi });
        const total = try b.add(a, c);
        try b.ret(total);

        const fn_comb = try b.finish();
        _ = try mod.addFunction(allocator, fn_comb);
    }

    try opt.validateModule(allocator, &mod);
    _ = try opt.optimizeModule(allocator, &mod);
    try opt.validateModule(allocator, &mod);

    var compiled = try aarch64.compileModule(allocator, &mod, .native);
    defer compiled.deinit(allocator);

    var arena = try jit.JitArena.load(allocator, &compiled);
    defer arena.deinit();

    try testing.expectEqual(@as(u64, 55), try arena.call1(0, 10));
    try testing.expectEqual(@as(u64, 6765), try arena.call1(0, 20));
    try testing.expectEqual(@as(u64, 5050), try arena.call2(1, 1, 100));
    try testing.expectEqual(@as(u64, 5105), try arena.call2(2, 10, 100));
}

// ============================================================================
// Proof 3: Live `MAP_JIT` — Real `grep-matcher` (`ByteSet` 256-bit stack bitset + `memchr`)
// ============================================================================

test "3. Live MAP_JIT execution: grep-matcher ByteSet 256-bit stack bitset + memchr offset 12" {
    const allocator = testing.allocator;

    var mod: Module = .{};
    defer mod.deinit(allocator);

    const haystack = "hello_blaze_ripgrep\n";
    const haystack_off = try mod.addRodata(allocator, haystack);

    // Fn 0: byteset_add(set_ptr: ptr, byte: u64) -> void
    //   word_idx = (byte >> 6) & 3
    //   bit_idx  = byte & 63
    //   slot_ptr = gep(set_ptr, word_idx, 8)
    //   word     = load64(slot_ptr, 0)
    //   store64(slot_ptr, word | (1 << bit_idx), 0)
    {
        var b = try SsaBuilder.init(allocator, "byteset_add", &.{ .ptr, .u64 }, .void);
        defer b.deinit();
        const entry = try b.createBlock();
        b.switchToBlock(entry);
        try b.sealBlock(entry);
        const set_ptr = try b.param(0);
        const byte = try b.param(1);
        const c6 = try b.constU64(6);
        const c3 = try b.constU64(3);
        const c63 = try b.constU64(63);
        const c1 = try b.constU64(1);

        const shifted = try b.lsr(byte, c6);
        const word_idx = try b.bitAnd(shifted, c3);
        const bit_idx = try b.bitAnd(byte, c63);
        const mask = try b.shl(c1, bit_idx);
        const slot_ptr = try b.gep(set_ptr, word_idx, 8);
        const old_word = try b.load64(slot_ptr, 0);
        const new_word = try b.bitOr(old_word, mask);
        try b.store64(slot_ptr, new_word, 0);
        try b.ret(null);

        _ = try mod.addFunction(allocator, try b.finish());
    }

    // Fn 1: byteset_contains(set_ptr: ptr, byte: u64) -> u64 (0 or 1)
    {
        var b = try SsaBuilder.init(allocator, "byteset_contains", &.{ .ptr, .u64 }, .u64);
        defer b.deinit();
        const entry = try b.createBlock();
        b.switchToBlock(entry);
        try b.sealBlock(entry);
        const set_ptr = try b.param(0);
        const byte = try b.param(1);
        const c6 = try b.constU64(6);
        const c3 = try b.constU64(3);
        const c63 = try b.constU64(63);
        const c1 = try b.constU64(1);

        const shifted = try b.lsr(byte, c6);
        const word_idx = try b.bitAnd(shifted, c3);
        const bit_idx = try b.bitAnd(byte, c63);
        const slot_ptr = try b.gep(set_ptr, word_idx, 8);
        const word = try b.load64(slot_ptr, 0);
        const bit = try b.lsr(word, bit_idx);
        const res = try b.bitAnd(bit, c1);
        try b.ret(res);

        _ = try mod.addFunction(allocator, try b.finish());
    }

    // Fn 2: test_byteset(query_byte: u64) -> u64
    // Allocates 256-bit ByteSet on stack, adds 'r', 'z', '\n', 255, queries `query_byte`.
    {
        var b = try SsaBuilder.init(allocator, "test_byteset", &.{.u64}, .u64);
        defer b.deinit();
        const entry = try b.createBlock();
        b.switchToBlock(entry);
        try b.sealBlock(entry);
        const q = try b.param(0);
        const set_ptr = try b.stackAlloc(32, 8);
        const zero = try b.constU64(0);
        try b.store64(set_ptr, zero, 0);
        try b.store64(set_ptr, zero, 8);
        try b.store64(set_ptr, zero, 16);
        try b.store64(set_ptr, zero, 24);

        const b_r = try b.constU64('r');
        const b_z = try b.constU64('z');
        const b_nl = try b.constU64('\n');
        const b_hi = try b.constU64(255);
        _ = try b.call(0, .void, &.{ set_ptr, b_r });
        _ = try b.call(0, .void, &.{ set_ptr, b_z });
        _ = try b.call(0, .void, &.{ set_ptr, b_nl });
        _ = try b.call(0, .void, &.{ set_ptr, b_hi });

        const hit = try b.call(1, .u64, &.{ set_ptr, q });
        try b.ret(hit);

        _ = try mod.addFunction(allocator, try b.finish());
    }

    // Fn 3: search_haystack(needle: u64) -> u64 using `str_ptr` + `memchr`
    {
        var b = try SsaBuilder.init(allocator, "search_haystack", &.{.u64}, .u64);
        defer b.deinit();
        const entry = try b.createBlock();
        b.switchToBlock(entry);
        try b.sealBlock(entry);
        const needle = try b.param(0);
        const ptr = try b.strPtr(haystack_off, @intCast(haystack.len));
        const len = try b.constU64(haystack.len);
        const pos = try b.memchr(ptr, needle, len);
        try b.ret(pos);

        _ = try mod.addFunction(allocator, try b.finish());
    }

    try opt.validateModule(allocator, &mod);
    const inlined = try opt.inlineSmallFunctions(allocator, &mod, 32);
    try testing.expect(inlined >= 5); // 4x byteset_add + 1x byteset_contains inlined into test_byteset!
    _ = try opt.optimizeModule(allocator, &mod);
    try opt.validateModule(allocator, &mod);

    var compiled = try aarch64.compileModule(allocator, &mod, .native);
    defer compiled.deinit(allocator);

    var arena = try jit.JitArena.load(allocator, &compiled);
    defer arena.deinit();

    // Verify 256-bit stack ByteSet hits & misses across all 4 u64 words!
    try testing.expectEqual(@as(u64, 1), try arena.call1(2, 'r'));
    try testing.expectEqual(@as(u64, 1), try arena.call1(2, 'z'));
    try testing.expectEqual(@as(u64, 1), try arena.call1(2, '\n'));
    try testing.expectEqual(@as(u64, 1), try arena.call1(2, 255));
    try testing.expectEqual(@as(u64, 0), try arena.call1(2, 'a'));
    try testing.expectEqual(@as(u64, 0), try arena.call1(2, 'x'));
    try testing.expectEqual(@as(u64, 0), try arena.call1(2, 0));
    try testing.expectEqual(@as(u64, 0), try arena.call1(2, 254));

    // Verify memchr over "hello_blaze_ripgrep\n": 'r' is at exact offset 12!
    try testing.expectEqual(@as(u64, 12), try arena.call1(3, 'r'));
    try testing.expectEqual(@as(u64, 0), try arena.call1(3, 'h'));
    try testing.expectEqual(@as(u64, 19), try arena.call1(3, '\n'));
    try testing.expectEqual(std.math.maxInt(u64), try arena.call1(3, 'Q'));
}

// ============================================================================
// Proof 4: Live Signed Mach-O Binary + `codesign --verify --strict` + Darwin `SVC #0x80`
// ============================================================================

test "4. Live Signed Mach-O executable: codesign --verify --strict + memchr + SVC #0x80 write + exit 42" {
    const allocator = testing.allocator;

    var mod: Module = .{};
    defer mod.deinit(allocator);

    const hay = "hello_blaze_ripgrep\n";
    const ok_msg = "BLAZE_OK\n";
    const hay_off = try mod.addRodata(allocator, hay);
    const ok_off = try mod.addRodata(allocator, ok_msg);

    // Fn 0 (`main`): runs memchr(hay, 'r', hay.len); if == 12 writes "BLAZE_OK\n" via SVC #0x80 (SYS_write = 4) and exits 42 via SVC #0x80 (SYS_exit = 1).
    {
        var b = try SsaBuilder.init(allocator, "main", &.{}, .u64);
        defer b.deinit();

        const entry = try b.createBlock();
        const ok_blk = try b.createBlock();
        const fail_blk = try b.createBlock();

        b.switchToBlock(entry);
        try b.sealBlock(entry);
        const hay_ptr = try b.strPtr(hay_off, @intCast(hay.len));
        const needle_r = try b.constU64('r');
        const hay_len = try b.constU64(hay.len);
        const found_off = try b.memchr(hay_ptr, needle_r, hay_len);
        const expected_12 = try b.constU64(12);
        const is_ok = try b.cmp(.cmp_eq, found_off, expected_12);
        try b.branch(is_ok, ok_blk, fail_blk);

        b.switchToBlock(ok_blk);
        try b.sealBlock(ok_blk);
        const fd_stdout = try b.constU64(1);
        const msg_ptr = try b.strPtr(ok_off, @intCast(ok_msg.len));
        const msg_len = try b.constU64(ok_msg.len);
        _ = try b.syscall(4, &.{ fd_stdout, msg_ptr, msg_len }); // Darwin SYS_write = 4
        const code_42 = try b.constU64(42);
        _ = try b.syscall(1, &.{code_42}); // Darwin SYS_exit = 1
        try b.ret(code_42);

        b.switchToBlock(fail_blk);
        try b.sealBlock(fail_blk);
        const code_99 = try b.constU64(99);
        _ = try b.syscall(1, &.{code_99});
        try b.ret(code_99);

        _ = try mod.addFunction(allocator, try b.finish());
    }

    try opt.validateModule(allocator, &mod);
    _ = try opt.optimizeModule(allocator, &mod);
    try opt.validateModule(allocator, &mod);

    var compiled = try aarch64.compileModule(allocator, &mod, .native);
    defer compiled.deinit(allocator);

    try verifySignedChild(&compiled, 0, "blaze_macho_live_test", "BLAZE_OK\n", 42);
}

fn verifySignedChild(compiled: *aarch64.CompiledModule, entry: ssa.FnId, comptime name: []const u8, stdout: []const u8, code: u8) !void {
    const allocator = testing.allocator;
    const io = testing.io;
    const out_path = "/tmp/" ++ name;
    try macho.writeExecutableFile(allocator, io, out_path, compiled, entry, name);
    defer std.Io.Dir.deleteFileAbsolute(io, out_path) catch {};

    // 1. Verify Apple `codesign --verify --strict` passes!
    const cs_res = try std.process.run(allocator, io, .{
        .argv = &.{ "codesign", "--verify", "--strict", out_path },
    });
    defer allocator.free(cs_res.stdout);
    defer allocator.free(cs_res.stderr);
    if (cs_res.term != .exited or cs_res.term.exited != 0) {
        std.debug.print("codesign failed: stdout={s} stderr={s}\n", .{ cs_res.stdout, cs_res.stderr });
    }
    try testing.expectEqual(std.process.Child.Term{ .exited = 0 }, cs_res.term);

    // 2. Execute the standalone signed Mach-O binary natively on Apple Silicon!
    const run_res = try std.process.run(allocator, io, .{
        .argv = &.{out_path},
    });
    defer allocator.free(run_res.stdout);
    defer allocator.free(run_res.stderr);

    try testing.expectEqualStrings(stdout, run_res.stdout);
    try testing.expectEqual(std.process.Child.Term{ .exited = code }, run_res.term);
}

// ============================================================================
// Proof 5: `SfiAArch64_v1` 4 GiB `uxtw` Codegen + Fuel Guard + Syscall Refusal
// ============================================================================

test "SFI rejects stack access outside the allocation and wrapping offsets" {
    const a = testing.allocator;
    for ([_]ssa.Op{ .load8, .load32, .load64, .store8, .store32, .store64 }) |op| {
        const boundary: u32 = if (op == .load8 or op == .store8) 8 else 7;
        for ([_]u32{ boundary, std.math.maxInt(u32) }) |off| {
            var mod: Module = .{};
            defer mod.deinit(a);
            var b = try SsaBuilder.init(a, "bounds", &.{.u64}, .u64);
            defer b.deinit();
            const entry = try b.createBlock();
            b.switchToBlock(entry);
            try b.sealBlock(entry);
            const x = try b.param(0);
            _ = try b.stackAlloc(8, 8); // Give p a nonzero frame offset for checked addition.
            const p = try b.stackAlloc(8, 8);
            switch (op) {
                .load8 => try b.ret(try b.load8(p, off)),
                .load32 => try b.ret(try b.load32(p, off)),
                .load64 => try b.ret(try b.load64(p, off)),
                else => {
                    switch (op) {
                        .store8 => try b.store8(p, x, off),
                        .store32 => try b.store32(p, x, off),
                        .store64 => try b.store64(p, x, off),
                        else => unreachable,
                    }
                    try b.ret(x);
                },
            }
            _ = try mod.addFunction(a, try b.finish());
            for ([_]aarch64.CodegenMode{ .sfi_aarch64_v1, .sc_sfi_guard4g }) |mode| {
                try testing.expectError(error.UnconfinedMemForbiddenInSfi, aarch64.compileModule(a, &mod, mode));
            }
        }
    }
}

test "native refuses a return operand with no allocated value" {
    const a = testing.allocator;
    var mod: Module = .{};
    defer mod.deinit(a);
    var b = try SsaBuilder.init(a, "bad_return", &.{}, .u64);
    defer b.deinit();
    const entry = try b.createBlock();
    b.switchToBlock(entry);
    try b.sealBlock(entry);
    try b.ret(try b.constU64(1));
    _ = try mod.addFunction(a, try b.finish());
    const f = &mod.functions.items[0];
    f.insts.items(.lhs)[f.insts.len - 1] = 0; // Block marker, never a value.
    try testing.expectError(error.UnallocatedValue, aarch64.compileModule(a, &mod, .native));
}

test "non-RPO fallthrough to dominating header consumes fuel and preserves live values under pressure" {
    const a = testing.allocator;
    var mod: Module = .{};
    defer mod.deinit(a);
    var b = try SsaBuilder.init(a, "pressure", &.{.u64}, .u64);
    defer b.deinit();
    const entry = try b.createBlock();
    const body = try b.createBlock();
    const header = try b.createBlock();
    const done = try b.createBlock();
    b.switchToBlock(entry);
    try b.sealBlock(entry);
    const x = try b.param(0);
    const one = try b.constU64(1);
    var live: [32]ssa.ValueId = undefined;
    for (&live, 1..) |*v, k| v.* = try b.add(x, try b.constU64(k));
    try b.writeVar(0, entry, x);
    try b.writeVar(1, entry, try b.constU64(0));
    try b.jump(header);
    b.switchToBlock(header);
    const n = try b.readVar(0, header);
    const sum = try b.readVar(1, header);
    try b.branch(try b.cmp(.cmp_ult, try b.constU64(0), n), body, done);
    b.switchToBlock(body);
    try b.sealBlock(body);
    var next = sum;
    for (live) |v| next = try b.add(next, v);
    try b.writeVar(0, body, try b.sub(n, one));
    try b.writeVar(1, body, next);
    try b.jump(header);
    try b.sealBlock(header);
    b.switchToBlock(done);
    try b.sealBlock(done);
    try b.ret(sum);
    const id = try mod.addFunction(a, try b.finish());
    try opt.validateModule(a, &mod);
    var native = try aarch64.compileModule(a, &mod, .native);
    defer native.deinit(a);
    var arena = try jit.JitArena.load(a, &native);
    defer arena.deinit();
    for ([_]u64{ 0, 1, 7, 35 }) |x0| {
        try testing.expectEqual(x0 * (32 * x0 + 528), try arena.call1(id, x0));
    }
    var sfi = try aarch64.compileModule(a, &mod, .sfi_aarch64_v1);
    defer sfi.deinit(a);
    var checks: usize = 0;
    for (sfi.words.items, 0..) |w, i| {
        if (w != aarch64.enc.subsImm(aarch64.SFI_FUEL_REG, aarch64.SFI_FUEL_REG, 1)) continue;
        try testing.expectEqual(aarch64.enc.movz(0, 0, 0), sfi.words.items[i - 1]);
        checks += 1;
    }
    try testing.expectEqual(@as(usize, 2), checks);
}

test "division guards trap only for potentially zero divisors" {
    const a = testing.allocator;
    for ([_]bool{ false, true }) |known_nonzero| {
        var mod: Module = .{};
        defer mod.deinit(a);
        var b = try SsaBuilder.init(a, "divide", &.{ .u64, .u64 }, .u64);
        defer b.deinit();
        const entry = try b.createBlock();
        b.switchToBlock(entry);
        try b.sealBlock(entry);
        const x = try b.param(0);
        const y = if (known_nonzero) try b.constU64(3) else try b.param(1);
        const q = try b.add(try b.udiv(x, y), try b.sdiv(x, y));
        try b.ret(try b.add(q, try b.urem(x, y)));
        const id = try mod.addFunction(a, try b.finish());
        for ([_]aarch64.CodegenMode{ .native, .sfi_aarch64_v1, .sc_sfi_guard4g }) |mode| {
            // Only native mode rematerializes integer constants.
            var compiled = try aarch64.compileModule(a, &mod, mode);
            defer compiled.deinit(a);
            const words = compiled.words.items;
            var guards: usize = 0;
            for (words, 0..) |w, i| {
                if (w & 0xff00_0000 != 0xb500_0000) continue;
                const sc = mode == .sc_sfi_guard4g;
                try testing.expectEqual(aarch64.enc.cbnz(@truncate(w), if (sc) 3 else 2), w);
                if (sc) {
                    try testing.expectEqual(aarch64.enc.movz(0, 0, 0), words[i + 1]);
                    try testing.expectEqual(@as(u32, 0x1400_0000), words[i + 2] & 0xfc00_0000);
                } else try testing.expectEqual(aarch64.enc.brk(2), words[i + 1]);
                guards += 1;
            }
            try testing.expectEqual(@as(usize, if (known_nonzero) 0 else 3), guards);
            if (mode == .native) {
                var arena = try jit.JitArena.load(a, &compiled);
                defer arena.deinit();
                try testing.expectEqual(@as(u64, 8), try arena.call2(id, 11, 3));
            }
        }
    }
}

test "5. SfiAArch64_v1 emits BTI c, [x26, wN, uxtw], x27 fuel guard, and refuses SVC" {
    const allocator = testing.allocator;

    // 5a. Valid SFI loop reading/writing via `[x26, w_idx, uxtw]`
    {
        var mod: Module = .{};
        defer mod.deinit(allocator);

        var b = try SsaBuilder.init(allocator, "sfi_loop", &.{.u64}, .u64);
        defer b.deinit();

        const VAR_I: ssa.VarId = 0;
        const entry = try b.createBlock();
        const hdr = try b.createBlock();
        const body = try b.createBlock();
        const done = try b.createBlock();

        b.switchToBlock(entry);
        try b.sealBlock(entry);
        const n = try b.param(0);
        const z = try b.constU64(0);
        try b.writeVar(VAR_I, entry, z);
        try b.jump(hdr);

        b.switchToBlock(hdr);
        const i = try b.readVar(VAR_I, hdr);
        const cond = try b.cmp(.cmp_ult, i, n);
        try b.branch(cond, body, done);

        b.switchToBlock(body);
        try b.sealBlock(body);
        const v8 = try b.sfiLoad8(i);
        try b.sfiStore8(i, v8);
        const v64 = try b.sfiLoad64(i);
        try b.sfiStore64(i, v64);
        const one = try b.constU64(1);
        const next_i = try b.add(i, one);
        try b.writeVar(VAR_I, body, next_i);
        try b.jump(hdr);
        try b.sealBlock(hdr);

        b.switchToBlock(done);
        try b.sealBlock(done);
        try b.ret(i);

        _ = try mod.addFunction(allocator, try b.finish());
        try opt.validateModule(allocator, &mod);

        var compiled = try aarch64.compileModule(allocator, &mod, .sfi_aarch64_v1);
        defer compiled.deinit(allocator);

        // Word 0 must be `BTI c` (0xD503_245F).
        try testing.expectEqual(aarch64.enc.BTI_C, compiled.words.items[0]);

        var saw_ldrb_uxtw = false;
        var saw_strb_uxtw = false;
        var saw_ldr64_uxtw = false;
        var saw_str64_uxtw = false;
        var saw_fuel_subs = false;
        for (compiled.words.items) |w| {
            if ((w & 0xFFE0_FFE0) == (0x3860_4800 | (26 << 5))) saw_ldrb_uxtw = true;
            if ((w & 0xFFE0_FFE0) == (0x3820_4800 | (26 << 5))) saw_strb_uxtw = true;
            if ((w & 0xFFE0_FFE0) == (0xF860_4800 | (26 << 5))) saw_ldr64_uxtw = true;
            if ((w & 0xFFE0_FFE0) == (0xF820_4800 | (26 << 5))) saw_str64_uxtw = true;
            if (w == aarch64.enc.subsImm(aarch64.SFI_FUEL_REG, aarch64.SFI_FUEL_REG, 1)) saw_fuel_subs = true;
        }
        try testing.expect(saw_ldrb_uxtw);
        try testing.expect(saw_strb_uxtw);
        try testing.expect(saw_ldr64_uxtw);
        try testing.expect(saw_str64_uxtw);
        try testing.expect(saw_fuel_subs);
    }

    // 5b. Syscall must be refused loudly in SFI mode.
    {
        var mod: Module = .{};
        defer mod.deinit(allocator);

        var b = try SsaBuilder.init(allocator, "sfi_bad_svc", &.{}, .u64);
        defer b.deinit();
        const entry = try b.createBlock();
        b.switchToBlock(entry);
        try b.sealBlock(entry);
        const z = try b.constU64(0);
        const r = try b.syscall(1, &.{z});
        try b.ret(r);
        _ = try mod.addFunction(allocator, try b.finish());

        try testing.expectError(error.SyscallForbiddenInSfi, aarch64.compileModule(allocator, &mod, .sfi_aarch64_v1));
    }

    // 5c. Arbitrary pointer load must be refused loudly in SFI mode.
    {
        var mod: Module = .{};
        defer mod.deinit(allocator);

        var b = try SsaBuilder.init(allocator, "sfi_bad_load", &.{.ptr}, .u64);
        defer b.deinit();
        const entry = try b.createBlock();
        b.switchToBlock(entry);
        try b.sealBlock(entry);
        const p = try b.param(0);
        const v = try b.load64(p, 0);
        try b.ret(v);
        _ = try mod.addFunction(allocator, try b.finish());

        try testing.expectError(error.UnconfinedMemForbiddenInSfi, aarch64.compileModule(allocator, &mod, .sfi_aarch64_v1));
    }
}

// ============================================================================
// Proof 6: Single-Core Throughput Benchmark (10,000+ SSA Instructions!)
// ============================================================================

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

    try opt.validateModule(allocator, &mod);
    _ = try opt.optimizeModule(allocator, &mod);
    try opt.validateModule(allocator, &mod);

    var compiled = try aarch64.compileModule(allocator, &mod, .native);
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
    if (builtin.mode == .fast) {
        // Guard against real regressions (> 2,000 kInst/s/core floor; ~0.8–1.1 ms typical on M-series).
        try testing.expect(elapsed_ms < 5.0);
    }
}

fn testBuilder(name: []const u8, params: []const IrType) !SsaBuilder {
    var b = try SsaBuilder.init(testing.allocator, name, params, .u64);
    errdefer b.deinit();
    const entry = try b.createBlock();
    b.switchToBlock(entry);
    try b.sealBlock(entry);
    return b;
}

fn loadTestModule(mod: *Module) !jit.JitArena {
    const allocator = testing.allocator;
    try opt.validateModule(allocator, mod);
    _ = try opt.optimizeModule(allocator, mod);
    try opt.validateModule(allocator, mod);
    var compiled = try aarch64.compileModule(allocator, mod, .native);
    defer compiled.deinit(allocator);
    return jit.JitArena.load(allocator, &compiled);
}

test "MAP_JIT ADRP + ADD loads a string beyond 1.5 MiB of rodata" {
    var mod: Module = .{};
    defer mod.deinit(testing.allocator);
    // Force both a page displacement beyond ADR reach and a nonzero low offset.
    try mod.rodata.resize(testing.allocator, 1536 * 1024 + 37);
    @memset(mod.rodata.items, 0);
    const offset = try mod.addRodata(testing.allocator, "Zig");

    var b = try testBuilder("far_string", &.{});
    defer b.deinit();
    const ptr = try b.strPtr(offset, 3);
    try b.ret(try b.load8(ptr, 0));
    try mod.functions.ensureUnusedCapacity(testing.allocator, 1);
    const id = try mod.addFunction(testing.allocator, try b.finish());

    var arena = try loadTestModule(&mod);
    defer arena.deinit();
    try testing.expectEqual(@as(u64, 'Z'), try arena.call0(id));
}

test "MAP_JIT unsigned high product, carry and borrow on runtime operands" {
    var mod: Module = .{};
    defer mod.deinit(testing.allocator);
    inline for (.{ SsaBuilder.umulh, SsaBuilder.addsC, SsaBuilder.subsB }, .{ "high", "carry", "borrow" }) |emit, name| {
        var b = try testBuilder(name, &.{ .u64, .u64 });
        defer b.deinit();
        const a = try b.param(0);
        const c = try b.param(1);
        try b.ret(try emit(&b, a, c));
        _ = try mod.addFunction(testing.allocator, try b.finish());
    }
    var arena = try loadTestModule(&mod);
    defer arena.deinit();
    const max = std.math.maxInt(u64);
    try testing.expectEqual(@as(u64, 1 << 62), try arena.call2(0, 1 << 63, 1 << 63));
    try testing.expectEqual(@as(u64, max - 1), try arena.call2(0, max, max));
    try testing.expectEqual(@as(u64, 1), try arena.call2(1, max, 1));
    try testing.expectEqual(@as(u64, 0), try arena.call2(1, max, 0));
    try testing.expectEqual(@as(u64, 1), try arena.call2(2, 0, 1));
    try testing.expectEqual(@as(u64, 0), try arena.call2(2, 1, 0));
}

test "MAP_JIT Darwin close(-1) returns negative EBADF" {
    var mod: Module = .{};
    defer mod.deinit(testing.allocator);
    var b = try testBuilder("close_invalid", &.{});
    defer b.deinit();
    const fd = try b.constU64(std.math.maxInt(u64));
    try b.ret(try b.syscall(6, &.{fd}));
    const id = try mod.addFunction(testing.allocator, try b.finish());
    var arena = try loadTestModule(&mod);
    defer arena.deinit();
    try testing.expectEqual(@as(i64, -9), @as(i64, @bitCast(try arena.call0(id))));
}

test "MAP_JIT slot-relative signed vtable dispatch swaps indirect arguments" {
    const allocator = testing.allocator;
    var mod: Module = .{};
    defer mod.deinit(allocator);
    for ([_]u64{ 7, 19 }) |increment| {
        var b = try testBuilder(if (increment == 7) "first" else "second", &.{ .u64, .u64 });
        defer b.deinit();
        const x = try b.param(0);
        const y = try b.param(1);
        try b.ret(try b.add(try b.sub(x, y), try b.constU64(increment)));
        _ = try mod.addFunction(allocator, try b.finish());
    }
    _ = try mod.addRodata(allocator, "x");
    const offset = try mod.addVtable(allocator, &.{ 0, 1 });
    try testing.expectEqual(@as(u32, 4), offset);
    try testing.expectEqualSlices(u8, &@as([8]u8, @splat(0)), mod.rodata.items[offset..][0..8]);

    var b = try testBuilder("dispatch", &.{ .u64, .u64 });
    defer b.deinit();
    const index = try b.param(0);
    const arg = try b.param(1);
    const slot = try b.gep(try b.strPtr(offset, 8), index, 4);
    const shift = try b.constU64(32);
    const delta = try b.asr(try b.shl(try b.load32(slot, 0), shift), shift);
    const target = try b.gep(slot, delta, 1);
    try b.ret(try b.callIndirect(target, .u64, &.{ arg, index }));
    const dispatch = try mod.addFunction(allocator, try b.finish());
    var arena = try loadTestModule(&mod);
    defer arena.deinit();
    try testing.expectEqual(@as(u64, 107), try arena.call2(dispatch, 0, 100));
    try testing.expectEqual(@as(u64, 118), try arena.call2(dispatch, 1, 100));
}

test "MAP_JIT callTest catches nested indirect panic and resumes normal calls" {
    const allocator = testing.allocator;
    var mod: Module = .{};
    defer mod.deinit(allocator);
    var leaf = try testBuilder("panic_leaf", &.{.u64});
    defer leaf.deinit();
    const code = try leaf.param(0);
    const unwind = try leaf.constTyped(.ptr, @intFromPtr(&jit.blazeTestPanicUnwind));
    _ = try leaf.callIndirect(unwind, .u64, &.{code});
    try leaf.ret(code);
    const leaf_id = try mod.addFunction(allocator, try leaf.finish());

    for ([_]u64{ 42, 0, 7 }) |value| {
        var b = try testBuilder(switch (value) {
            42 => "nested",
            0 => "zero_code",
            else => "normal",
        }, &.{});
        defer b.deinit();
        const arg = try b.constU64(value);
        if (value != 7) _ = try b.callIndirect(try b.fnPtr(leaf_id), .u64, &.{arg});
        try b.ret(arg);
        _ = try mod.addFunction(allocator, try b.finish());
    }
    var arena = try loadTestModule(&mod);
    defer arena.deinit();
    try testing.expectEqual(jit.TestOutcome{ .panicked = 42 }, try arena.callTest(1));
    try testing.expectEqual(@as(jit.TestOutcome, .passed), try arena.callTest(3));
    try testing.expectEqual(jit.TestOutcome{ .panicked = 101 }, try arena.callTest(2));
    try testing.expectEqual(@as(jit.TestOutcome, .passed), try arena.callTest(3));
}

test "libSystem sysconf and getpid via MAP_JIT and signed Mach-O" {
    const allocator = testing.allocator;
    var mod: Module = .{};
    defer mod.deinit(allocator);

    var b = try SsaBuilder.init(allocator, "probe", &.{}, .u64);
    defer b.deinit();
    const entry = try b.createBlock();
    b.switchToBlock(entry);
    try b.sealBlock(entry);
    const sysconf = try b.externAddr(try mod.internExternSym(allocator, "sysconf"));
    const limit = try b.callIndirect(sysconf, .u64, &.{try b.constU64(72)}); // _SC_HOST_NAME_MAX
    const getpid = try b.externAddr(try mod.internExternSym(allocator, "getpid"));
    const pid = try b.callIndirect(getpid, .u32, &.{});
    const zero = try b.constU64(0);
    const valid = try b.select(.u64, try b.cmp(.cmp_lt, zero, limit), try b.constU64(42), zero);
    try b.ret(try b.select(.u64, try b.cmp(.cmp_lt, zero, pid), valid, zero));
    const probe = try mod.addFunction(allocator, try b.finish());

    // Only the child enters this wrapper. The JIT probe never writes to stdout.
    var child = try SsaBuilder.init(allocator, "main", &.{}, .u64);
    defer child.deinit();
    const start = try child.createBlock();
    child.switchToBlock(start);
    try child.sealBlock(start);
    const result = try child.call(probe, .u64, &.{});
    const msg = "libSystem\n";
    const ptr = try child.strPtr(try mod.addRodata(allocator, msg), msg.len);
    _ = try child.syscall(4, &.{ try child.constU64(1), ptr, try child.constU64(msg.len) });
    _ = try child.syscall(1, &.{result});
    try child.ret(result);
    const main = try mod.addFunction(allocator, try child.finish());

    try opt.validateModule(allocator, &mod);
    _ = try opt.optimizeModule(allocator, &mod);
    try opt.validateModule(allocator, &mod);
    var compiled = try aarch64.compileModule(allocator, &mod, .native);
    defer compiled.deinit(allocator);
    var arena = try jit.JitArena.load(allocator, &compiled);
    defer arena.deinit();
    try testing.expectEqual(@as(u64, 42), try arena.call0(probe));
    try verifySignedChild(&compiled, main, "blaze_macho_libsystem", msg, 42);
}

test "MAP_JIT watchdog interrupts a self-loop and resumes normal calls" {
    const allocator = testing.allocator;
    var mod: Module = .{};
    defer mod.deinit(allocator);
    var spin = try testBuilder("spin", &.{});
    defer spin.deinit();
    try spin.jump(0);
    const inf_fn = try mod.addFunction(allocator, try spin.finish());
    var ok = try testBuilder("ok", &.{});
    defer ok.deinit();
    try ok.ret(try ok.constU64(42));
    const ok_fn = try mod.addFunction(allocator, try ok.finish());
    var compiled = try aarch64.compileModule(allocator, &mod, .native);
    defer compiled.deinit(allocator);
    var arena = try jit.JitArena.load(allocator, &compiled);
    defer arena.deinit();

    const start = std.Io.Clock.awake.now(testing.io);
    try testing.expectEqual(jit.TestOutcome{ .timed_out = 150 }, try arena.callTestWithTimeout(inf_fn, 150));
    try testing.expect(start.durationTo(std.Io.Clock.awake.now(testing.io)).toMilliseconds() < 1000);
    try testing.expectEqual(@as(jit.TestOutcome, .passed), try arena.callTestWithTimeout(ok_fn, 1000));
}

test "MAP_JIT memchr masks the needle and finds the first match across NEON and scalar tails" {
    const allocator = testing.allocator;
    var mod: Module = .{};
    defer mod.deinit(allocator);
    var b = try SsaBuilder.init(allocator, "scan", &.{ .ptr, .u64, .u64 }, .u64);
    defer b.deinit();
    const entry = try b.createBlock();
    b.switchToBlock(entry);
    try b.sealBlock(entry);
    const ptr = try b.param(0);
    const needle = try b.param(1);
    const len = try b.param(2);
    try b.ret(try b.memchr(ptr, needle, len));
    _ = try mod.addFunction(allocator, try b.finish());

    var compiled = try aarch64.compileModule(allocator, &mod, .native);
    defer compiled.deinit(allocator);
    try testing.expectEqual(@as(usize, 2), std.mem.countScalar(u32, compiled.words.items, 0x6e24_8c00));
    var arena = try jit.JitArena.load(allocator, &compiled);
    defer arena.deinit();
    const scan = try arena.getFn(*const fn ([*]const u8, u64, usize) callconv(.c) usize, 0);
    const storage = try allocator.alloc(u8, 256 * 1024);
    defer allocator.free(storage);
    @memset(storage, 'a');
    const bytes = storage[1..];
    const key = 0xDEAD_BEEF_0000_0100 | 'z';
    const absent = std.math.maxInt(usize);
    for (0..4097) |n| {
        bytes[n] = 'z';
        try testing.expectEqual(@as(usize, absent), scan(bytes.ptr, key, n));
        bytes[n] = 'a';
        if (n == 0) continue;
        bytes[n - 1] = 'z';
        try testing.expectEqual(n - 1, scan(bytes.ptr, key, n));
        bytes[n - 1] = 'a';
    }
    for (0..64) |lane| {
        @memset(bytes[lane..64], 'z');
        try testing.expectEqual(lane, scan(bytes.ptr, key, 64));
        if (lane < 16) try testing.expectEqual(lane, scan(bytes.ptr, key, 16));
        bytes[lane] = 'a';
    }

    const rounds = 512;
    const start = std.Io.Clock.awake.now(testing.io);
    for (0..rounds) |_| try testing.expectEqual(@as(usize, absent), scan(storage.ptr, key, storage.len));
    const ns = start.durationTo(std.Io.Clock.awake.now(testing.io)).nanoseconds;
    const rate = @as(f64, @floatFromInt(storage.len * rounds)) / @as(f64, @floatFromInt(ns));
    std.debug.print("NEON memchr, 256 KiB miss: {d:.2} GB/s\n", .{rate});
}

test "native loop spills cold outer values but keeps the hot recurrence in registers" {
    const a = testing.allocator;
    var mod: Module = .{};
    defer mod.deinit(a);
    var b = try testBuilder("outer_pressure", &.{.u64});
    defer b.deinit();
    const header = try b.createBlock();
    const body = try b.createBlock();
    const done = try b.createBlock();
    const x = try b.param(0);
    var cold: [32]ssa.ValueId = undefined;
    for (&cold, 1..) |*v, k| v.* = try b.add(x, try b.constU64(k));
    try b.writeVar(0, 0, x);
    try b.writeVar(1, 0, try b.constU64(0));
    try b.jump(header);
    b.switchToBlock(header);
    const n = try b.readVar(0, header);
    const sum = try b.readVar(1, header);
    try b.branch(try b.cmp(.cmp_ne, n, try b.constU64(0)), body, done);
    b.switchToBlock(body);
    try b.sealBlock(body);
    try b.writeVar(0, body, try b.sub(n, try b.constU64(1)));
    try b.writeVar(1, body, try b.add(sum, n));
    try b.jump(header);
    try b.sealBlock(header);
    b.switchToBlock(done);
    try b.sealBlock(done);
    var result = sum;
    for (cold) |v| result = try b.add(result, v);
    try b.ret(result);
    const id = try mod.addFunction(a, try b.finish());
    try opt.validateModule(a, &mod);
    var native = try aarch64.compileModule(a, &mod, .native);
    defer native.deinit(a);
    const words = native.words.items;
    // The sole backward B delimits the complete header, body and phi copies.
    for (words, 0..) |word, pc| {
        if (word & 0xfe00_0000 != 0x1600_0000) continue;
        const distance = 0x0400_0000 - (word & 0x03ff_ffff);
        try testing.expect(distance <= pc);
        for (words[pc - distance .. pc]) |w| {
            // Load/store major opcode with Rn = SP, including paired spills.
            try testing.expect(w & 0x0a00_03e0 != 0x0800_03e0);
        }
        break;
    } else return error.MissingBackedge;
    var arena = try jit.JitArena.load(a, &native);
    defer arena.deinit();
    for ([_]u64{ 0, 1, 7, 100 }) |k|
        try testing.expectEqual(32 * k + 528 + k * (k + 1) / 2, try arena.call1(id, k));
}

test "MAP_JIT inlines branching callee, promotes loop accumulator and hoists invariant square" {
    const a = testing.allocator;
    var mod: Module = .{};
    defer mod.deinit(a);
    var leaf = try testBuilder("step", &.{.u64});
    defer leaf.deinit();
    const small = try leaf.createBlock();
    const large = try leaf.createBlock();
    const arg = try leaf.param(0);
    try leaf.branch(try leaf.cmp(.cmp_ult, arg, try leaf.constU64(3)), small, large);
    leaf.switchToBlock(small);
    try leaf.sealBlock(small);
    try leaf.ret(try leaf.constU64(1));
    leaf.switchToBlock(large);
    try leaf.sealBlock(large);
    try leaf.ret(arg);
    const step = try mod.addFunction(a, try leaf.finish());

    var b = try testBuilder("accumulate", &.{ .u64, .u64 });
    defer b.deinit();
    const header = try b.createBlock();
    const body = try b.createBlock();
    const done = try b.createBlock();
    const count = try b.param(0);
    const x = try b.param(1);
    const slot = try b.stackAlloc(8, 8);
    const zero = try b.constU64(0);
    try b.store64(slot, zero, 0);
    try b.writeVar(0, 0, count);
    try b.jump(header);
    b.switchToBlock(header);
    const n = try b.readVar(0, header);
    try b.branch(try b.cmp(.cmp_ne, n, zero), body, done);
    b.switchToBlock(body);
    try b.sealBlock(body);
    const square = try b.mul(x, x);
    const delta = try b.add(square, try b.call(step, .u64, &.{n}));
    try b.store64(slot, try b.add(try b.load64(slot, 0), delta), 0);
    try b.writeVar(0, body, try b.sub(n, try b.constU64(1)));
    try b.jump(header);
    try b.sealBlock(header);
    b.switchToBlock(done);
    try b.sealBlock(done);
    try b.ret(try b.load64(slot, 0));
    const id = try mod.addFunction(a, try b.finish());
    var arena = try loadTestModule(&mod);
    defer arena.deinit();
    const f = &mod.functions.items[id];
    const ops = f.insts.items(.op);
    for ([_]ssa.Op{ .call, .stack_alloc, .load64, .store64 }) |op|
        try testing.expect(std.mem.findScalar(ssa.Op, ops, op) == null);
    try testing.expect(std.mem.findScalar(ssa.Op, ops[0..f.blocks.items[0].inst_end], .mul) != null);
    for ([_]u64{ 0, 1, 2, 3, 12 }) |k| {
        const steps = k * (k + 1) / 2 - @as(u64, @intFromBool(k >= 2));
        try testing.expectEqual(k * 49 + steps, try arena.call2(id, k, 7));
    }
}

test "SWAR byteEqMask64 and shrn4 preserve independent little-endian lanes" {
    const a = testing.allocator;
    var mod: Module = .{};
    defer mod.deinit(a);
    {
        var b = try SsaBuilder.init(a, "byte_eq", &.{ .u64, .u64 }, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const x = try b.param(0);
        const y = try b.param(1);
        const src = try b.stackAlloc(16, 8);
        const dst = try b.stackAlloc(8, 8);
        const yes = try b.constU64(255);
        const no = try b.constU64(0);
        try b.store64(src, x, 3);
        var bytes: [8]ssa.ValueId = undefined;
        for (&bytes, 0..) |*v, k| v.* = try b.load8(src, @intCast(k + 3));
        try b.store64(src, y, 3);
        for (bytes, 0..) |v, k| {
            const other = try b.load8(src, @intCast(k + 3));
            const eq = if (k % 2 == 0) try b.cmp(.cmp_eq, v, other) else try b.cmp(.cmp_eq, other, v);
            try b.store8(dst, try b.select(.u64, eq, yes, no), @intCast(k));
        }
        try b.ret(try b.load64(dst, 0));
        const id = try mod.addFunction(a, try b.finish());
        const f = &mod.functions.items[id];
        _ = try opt.optimizeFunc(a, f);
        const ops = f.insts.items(.op);
        for ([_]ssa.Op{ .stack_alloc, .store8, .load8, .select }) |op|
            try testing.expect(std.mem.findScalar(ssa.Op, ops, op) == null);
        try testing.expect(std.mem.findScalar(ssa.Op, ops, .sub) != null);
    }
    {
        var b = try SsaBuilder.init(a, "shrn4", &.{ .u64, .u64 }, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const words = [_]ssa.ValueId{ try b.param(0), try b.param(1) };
        const dst = try b.stackAlloc(8, 8);
        const mask = try b.constU64(255);
        const eight = try b.constU64(8);
        const four = try b.constU64(4);
        for (0..8) |k| {
            const word = words[k / 4];
            const shift = (k % 4) * 16;
            const lo = try b.bitAnd(mask, if (shift == 0) word else try b.lsr(word, try b.constU64(shift)));
            const high = try b.lsr(word, try b.constU64(shift + 8));
            const hi = try b.shl(if (shift == 48) high else try b.bitAnd(high, mask), eight);
            const pair = if (k % 2 == 0) try b.bitOr(lo, hi) else try b.bitOr(hi, lo);
            try b.store8(dst, try b.lsr(pair, four), @intCast(k));
        }
        try b.ret(try b.load64(dst, 0));
        const id = try mod.addFunction(a, try b.finish());
        const f = &mod.functions.items[id];
        _ = try opt.optimizeFunc(a, f);
        const ops = f.insts.items(.op);
        for ([_]ssa.Op{ .stack_alloc, .store8, .load8, .select }) |op|
            try testing.expect(std.mem.findScalar(ssa.Op, ops, op) == null);
        try testing.expectEqual(1, std.mem.countScalar(ssa.Op, ops, .shl));
    }
    try opt.validateModule(a, &mod);
    var compiled = try aarch64.compileModule(a, &mod, .native);
    defer compiled.deinit(a);
    var arena = try jit.JitArena.load(a, &compiled);
    defer arena.deinit();
    const edges = [_]u8{ 0, 1, 0x7f, 0x80, 0xfe, 0xff };
    for (0..edges.len) |rotation| {
        var input: [16]u8 align(8) = undefined;
        for (&input, 0..) |*byte, i| byte.* = edges[(rotation + i) % edges.len];
        var expected: [8]u8 = undefined;
        for (&expected, 0..) |*byte, i| byte.* = (input[2 * i] >> 4) | (input[2 * i + 1] << 4);
        try testing.expectEqual(@as(u64, @bitCast(expected)), try arena.call2(1, @bitCast(input[0..8].*), @bitCast(input[8..16].*)));
        for (edges) |target| {
            for (&expected, 0..) |*byte, i| byte.* = if (input[i] == target) 255 else 0;
            try testing.expectEqual(@as(u64, @bitCast(expected)), try arena.call2(0, @bitCast(input[0..8].*), @as(u64, target) * 0x0101010101010101));
        }
    }
}

const fusionEdges = [_]u64{ 0, 1, 0x7fff_ffff_ffff_ffff, 0x8000_0000_0000_0000, std.math.maxInt(u64) };

test "MAP_JIT native signed and unsigned compare branches and CBZ fall through on true" {
    const a = testing.allocator;
    const enc = aarch64.enc;
    for ([_]ssa.Op{ .cmp_lt, .cmp_ult, .cmp_ne }) |op| {
        var mod: Module = .{};
        defer mod.deinit(a);
        var b = try testBuilder("branch_edges", &.{ .u64, .u64 });
        defer b.deinit();
        const yes = try b.createBlock();
        const no = try b.createBlock();
        const x = try b.param(0);
        const y = try b.param(1);
        try b.branch(try b.cmp(op, x, if (op == .cmp_ne) try b.constU64(0) else y), yes, no);
        for ([_]ssa.BlockId{ yes, no }, [_]u64{ 17, 29 }) |block, result| {
            b.switchToBlock(block);
            try b.sealBlock(block);
            try b.ret(try b.constU64(result));
        }
        const id = try mod.addFunction(a, try b.finish());
        var compiled = try aarch64.compileModule(a, &mod, .native);
        defer compiled.deinit(a);
        const words = compiled.words.items;
        var branches: usize = 0;
        for (words, 0..) |w, i| {
            try testing.expect(w & 0xfc00_0000 != 0x1400_0000);
            if (op == .cmp_ne) {
                try testing.expect(w & 0xff00_001f != 0xf100_001f);
                if (w & 0xff00_0000 != enc.cbz(0, 0)) continue;
            } else {
                if (w & 0xff00_001f != enc.bCond(if (op == .cmp_lt) .ge else .cs, 0)) continue;
                try testing.expect(i > 0 and words[i - 1] & 0xffe0_fc1f == enc.cmpReg(0, 0));
            }
            branches += 1;
        }
        try testing.expectEqual(@as(usize, 1), branches);
        var arena = try jit.JitArena.load(a, &compiled);
        defer arena.deinit();
        for (fusionEdges) |l| {
            for (fusionEdges) |r| {
                const take = if (op == .cmp_lt) @as(i64, @bitCast(l)) < @as(i64, @bitCast(r)) else if (op == .cmp_ult) l < r else l != 0;
                try testing.expectEqual(@as(u64, if (take) 17 else 29), try arena.call2(id, l, r));
            }
        }
    }
}

test "MAP_JIT native CMP feeds CSEL and CSETM directly and STR uses XZR" {
    const a = testing.allocator;
    const enc = aarch64.enc;
    var mod: Module = .{};
    defer mod.deinit(a);
    var b = try testBuilder("select_edges", &.{ .ptr, .u64, .u64 });
    defer b.deinit();
    const p = try b.param(0);
    const x = try b.param(1);
    const y = try b.param(2);
    const zero = try b.constU64(0);
    const ones = try b.constU64(std.math.maxInt(u64));
    try b.store64(p, zero, 0);
    try b.store64(p, try b.select(.u64, try b.cmp(.cmp_lt, x, y), x, y), 8);
    try b.ret(try b.select(.u64, try b.cmp(.cmp_ult, x, y), ones, zero));
    const id = try mod.addFunction(a, try b.finish());
    var compiled = try aarch64.compileModule(a, &mod, .native);
    defer compiled.deinit(a);
    const words = compiled.words.items;
    var seen: u3 = 0;
    for (words, 0..) |w, i| {
        if (w & 0xffff_fc1f == enc.str64Imm(31, 0, 0)) seen |= 1;
        if (i == 0 or words[i - 1] & 0xffe0_fc1f != enc.cmpReg(0, 0)) continue;
        if (w & 0xffe0_fc00 == enc.csel(0, 0, 0, .lt)) seen |= 2;
        if (w & 0xffff_ffe0 == enc.csetm(0, .cc)) seen |= 4;
    }
    try testing.expectEqual(@as(u3, 7), seen);
    var arena = try jit.JitArena.load(a, &compiled);
    defer arena.deinit();
    for (fusionEdges) |l| {
        for (fusionEdges) |r| {
            var out = [_]u64{ 42, 42 };
            const mask = try arena.call3(id, @intFromPtr(&out), l, r);
            try testing.expectEqual(@as(u64, if (l < r) std.math.maxInt(u64) else 0), mask);
            try testing.expectEqual(@as(u64, 0), out[0]);
            try testing.expectEqual(if (@as(i64, @bitCast(l)) < @as(i64, @bitCast(r))) l else r, out[1]);
        }
    }
}

test "MAP_JIT native scaled register and unaligned immediate addressing exchange words" {
    const a = testing.allocator;
    const enc = aarch64.enc;
    var mod: Module = .{};
    defer mod.deinit(a);
    var b = try testBuilder("exchange", &.{ .ptr, .u64 });
    defer b.deinit();
    const base = try b.param(0);
    const index = try b.param(1);
    const old = try b.load64(try b.gep(base, index, 8), 0);
    const replacement = try b.load64(base, 3);
    try b.store64(try b.gep(base, index, 8), replacement, 0);
    try b.store64(base, old, 3);
    try b.ret(old);
    const id = try mod.addFunction(a, try b.finish());
    var compiled = try aarch64.compileModule(a, &mod, .native);
    defer compiled.deinit(a);
    var seen: u4 = 0;
    for (compiled.words.items) |w| {
        if (w & 0xffe0_fc00 == enc.ldrRegShift(0, 0, 0, true)) seen |= 1;
        if (w & 0xffe0_fc00 == enc.strRegShift(0, 0, 0, true)) seen |= 2;
        if (w & 0xffff_fc00 == enc.ldur(0, 0, 3)) seen |= 4;
        if (w & 0xffff_fc00 == enc.stur(0, 0, 3)) seen |= 8;
    }
    try testing.expectEqual(@as(u4, 15), seen);
    var arena = try jit.JitArena.load(a, &compiled);
    defer arena.deinit();
    for (2..6) |i| {
        var bytes: [48]u8 align(8) = undefined;
        for (&bytes, 0..) |*v, j| v.* = @intCast(j);
        var expected = bytes;
        const offset = i * 8;
        @memcpy(expected[3..11], bytes[offset..][0..8]);
        @memcpy(expected[offset..][0..8], bytes[3..11]);
        try testing.expectEqual(std.mem.readInt(u64, bytes[offset..][0..8], .little), try arena.call2(id, @intFromPtr(&bytes), i));
        try testing.expectEqualSlices(u8, &expected, &bytes);
    }
}

test "backend NEON byte intrinsics match scalar lanes, wrapping reductions and narrowing" {
    const a = testing.allocator;
    var mod: Module = .{};
    defer mod.deinit(a);
    const operations = [_]ssa.Neon{ .rev16, .pmax, .load, .splat, .eq, .and_, .or_, .xor, .tbl, .max, .min, .sum, .shrn };
    inline for (operations) |op| {
        var b = try testBuilder(@tagName(op), &.{ .ptr, .ptr, .ptr, .u64 });
        defer b.deinit();
        const x = try b.param(0);
        const y = try b.param(1);
        const out = try b.param(2);
        const byte = try b.param(3);
        const rhs = switch (op) {
            .eq, .and_, .or_, .xor, .tbl, .pmax => y,
            .shrn => try b.constU64(4),
            else => ssa.NONE,
        };
        const dest = switch (op) {
            .max, .min, .sum, .shrn => ssa.NONE,
            else => out,
        };
        const value = try b.neon(op, if (op == .splat) byte else x, rhs, dest);
        try b.ret(if (dest == ssa.NONE) value else try b.constU64(0));
        _ = try mod.addFunction(a, try b.finish());
    }
    var arena = try loadTestModule(&mod);
    defer arena.deinit();
    const Fn = *const fn ([*]const u8, [*]const u8, [*]u8, u64) callconv(.c) u64;
    var storage: [17]u8 = undefined;
    const x = storage[1..];
    const y = [_]u8{ 0, 15, 16, 255, 128, 1, 2, 7, 4, 9, 5, 6, 13, 12, 11, 10 };
    inline for (operations, 0..) |op, id| {
        const run = try arena.getFn(Fn, id);
        for (0..256) |seed| {
            const byte: u8 = @intCast(seed);
            for (x, 0..) |*lane, i| lane.* = byte +% @as(u8, @intCast(i * 13));
            var out: [16]u8 = undefined;
            const actual = run(x, &y, &out, seed | 0x100);
            switch (op) {
                .max => try testing.expectEqual(@as(u64, std.mem.max(u8, x)), actual),
                .min => try testing.expectEqual(@as(u64, std.mem.min(u8, x)), actual),
                .sum => {
                    var sum: u8 = 0;
                    for (x) |v| sum +%= v;
                    try testing.expectEqual(@as(u64, sum), actual);
                },
                .shrn => {
                    var expected: [8]u8 = undefined;
                    for (&expected, 0..) |*lane, i| lane.* = (x[i * 2] >> 4) | (x[i * 2 + 1] << 4);
                    try testing.expectEqual(std.mem.readInt(u64, &expected, .little), actual);
                },
                else => for (x, y, out, 0..) |l, r, got, lane| {
                    const want: u8 = switch (op) {
                        .load => l,
                        .splat => byte,
                        .eq => if (l == r) 255 else 0,
                        .and_ => l & r,
                        .or_ => l | r,
                        .xor => l ^ r,
                        .tbl => if (r < 16) x[r] else 0,
                        .rev16 => x[lane ^ 1],
                        .pmax => blk: {
                            const src = if (lane < 8) x else &y;
                            const pair = (lane % 8) * 2;
                            break :blk @max(src[pair], src[pair + 1]);
                        },
                        else => unreachable,
                    };
                    try testing.expectEqual(want, got);
                },
            }
        }
    }
}

test "backend NEON packedpair scan returns the first matching 64-byte group" {
    const a = testing.allocator;
    var mod: Module = .{};
    defer mod.deinit(a);
    var b = try testBuilder("packedpair", &.{ .ptr, .u64 });
    defer b.deinit();
    const body = try b.createBlock();
    const advance = try b.createBlock();
    const hit = try b.createBlock();
    const miss = try b.createBlock();
    const base = try b.param(0);
    const len = try b.param(1);
    const none = ssa.NONE;
    const first = try b.neon(.splat, try b.constU64('x'), none, try b.stackAlloc(16, 16));
    const second = try b.neon(.splat, try b.constU64('y'), none, try b.stackAlloc(16, 16));
    var slots: [23]ssa.ValueId = undefined;
    for (&slots) |*slot| slot.* = try b.stackAlloc(16, 16);
    try b.writeVar(0, 0, try b.constU64(0));
    try b.jump(body);
    b.switchToBlock(body);
    const offset = try b.readVar(0, body);
    const ptr = try b.gep(base, offset, 1);
    var any: ssa.ValueId = none;
    for (0..4) |i| {
        const s = slots[i * 5 ..][0..5];
        const left = try b.neon(.load, try b.gep(ptr, try b.constU64(i * 16), 1), none, s[0]);
        const right = try b.neon(.load, try b.gep(ptr, try b.constU64(i * 16 + 1), 1), none, s[1]);
        const l = try b.neon(.eq, left, first, s[2]);
        const r = try b.neon(.eq, right, second, s[3]);
        const pair = try b.neon(.and_, l, r, s[4]);
        any = if (i == 0) pair else try b.neon(.or_, any, pair, slots[19 + i]);
    }
    const found = try b.neon(.max, any, none, none);
    try b.branch(try b.cmp(.cmp_ne, found, try b.constU64(0)), hit, advance);
    b.switchToBlock(advance);
    try b.sealBlock(advance);
    const next = try b.add(offset, try b.constU64(64));
    try b.writeVar(0, advance, next);
    try b.branch(try b.cmp(.cmp_ult, next, len), body, miss);
    try b.sealBlock(body);
    b.switchToBlock(hit);
    try b.sealBlock(hit);
    try b.ret(offset);
    b.switchToBlock(miss);
    try b.sealBlock(miss);
    try b.ret(len);
    _ = try mod.addFunction(a, try b.finish());
    var arena = try loadTestModule(&mod);
    defer arena.deinit();
    const scan = try arena.getFn(*const fn ([*]const u8, usize) callconv(.c) usize, 0);
    // The second load needs one readable byte after the final candidate.
    const len_bytes = 256 * 1024;
    const buf = try a.alloc(u8, len_bytes + 1);
    defer a.free(buf);
    @memset(buf, 'a');
    for (0..128) |i| {
        buf[i] = 'x';
        try testing.expectEqual(@as(usize, 128), scan(buf.ptr, 128));
        buf[i + 1] = 'y';
        try testing.expectEqual(i / 64 * 64, scan(buf.ptr, 128));
        @memset(buf[i..][0..2], 'a');
    }
    const rounds = 512;
    const start = std.Io.Clock.awake.now(testing.io);
    for (0..rounds) |_| try testing.expectEqual(@as(usize, len_bytes), scan(buf.ptr, len_bytes));
    const ns = start.durationTo(std.Io.Clock.awake.now(testing.io)).nanoseconds;
    const rate = @as(f64, @floatFromInt(len_bytes * rounds)) / @as(f64, @floatFromInt(ns));
    std.debug.print("NEON packedpair, 256 KiB miss: {d:.2} GB/s\n", .{rate});
}

test "MAP_JIT OOD known indirect target inlines with exact parity" {
    const a = testing.allocator;
    var mod: Module = .{};
    defer mod.deinit(a);
    var target = try testBuilder("increment", &.{.u64});
    defer target.deinit();
    try target.ret(try target.add(try target.param(0), try target.constU64(7)));
    const id = try mod.addFunction(a, try target.finish());
    var caller = try testBuilder("apply", &.{.u64});
    defer caller.deinit();
    const x = try caller.param(0);
    try caller.ret(try caller.callIndirect(try caller.fnPtr(id), .u64, &.{x}));
    const apply = try mod.addFunction(a, try caller.finish());
    var other = try testBuilder("decrement", &.{.u64});
    defer other.deinit();
    try other.ret(try other.sub(try other.param(0), try other.constU64(9)));
    const alt = try mod.addFunction(a, try other.finish());
    var mixed = try testBuilder("mixed", &.{ .u64, .u64 });
    defer mixed.deinit();
    const choice = try mixed.cmp(.cmp_eq, try mixed.param(0), try mixed.constU64(0));
    const callee = try mixed.select(.ptr, choice, try mixed.fnPtr(id), try mixed.fnPtr(alt));
    try mixed.ret(try mixed.callIndirect(callee, .u64, &.{try mixed.param(1)}));
    const dispatch = try mod.addFunction(a, try mixed.finish());
    var arena = try loadTestModule(&mod);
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
        var b = try testBuilder(@tagName(kind), &.{ .ptr, .u64 });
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
        var baseline = try aarch64.compileModule(a, &mod, .native);
        defer baseline.deinit(a);
        var before = try jit.JitArena.load(a, &baseline);
        defer before.deinit();
        f.insts.items(.op)[bound] = .cmp_ult;
        _ = try opt.optimizeModule(a, &mod);
        try opt.validateModule(a, &mod);
        var optimized = try aarch64.compileModule(a, &mod, .native);
        defer optimized.deinit(a);
        // Only the transformed kernel should load 16 bytes (LDR Q).
        for (baseline.words.items) |word| try testing.expect(word & 0xffc00000 != 0x3dc00000);
        for (optimized.words.items) |word| {
            if (word & 0xffc00000 == 0x3dc00000) break;
        } else return error.MissingVectorLoad;
        var after = try jit.JitArena.load(a, &optimized);
        defer after.deinit();
        const loops = [_]Loop{ try before.getFn(Loop, 0), try after.getFn(Loop, 0) };
        for (data, 0..) |*v, index| v.* = if (index % 7 == 3) 'z' else 255;
        const elements = if (kind == .sum32) data.len / 4 else data.len;
        for ([_]usize{ 0, 1, 3, 4, 5, 15, 16, 17, 31, 32, 63, 64, 1025, 4096, elements }) |n| {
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
        var b = try testBuilder(if (fill) "fill" else "equal", if (fill) &.{ .ptr, .u64, .u64 } else &.{ .ptr, .ptr, .u64 });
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
    var compiled = try aarch64.compileModule(a, &mod, .native);
    defer compiled.deinit(a);
    for ([_]u32{ 0x3d800000, 0x3dc00000 }) |opcode| {
        for (compiled.words.items) |word| {
            if (word & 0xffc00000 == opcode) break;
        } else return error.MissingVectorMemoryOperation;
    }
    var arena = try jit.JitArena.load(a, &compiled);
    defer arena.deinit();
    const paint = try arena.getFn(*const fn ([*]u8, u64, usize) callconv(.c) usize, 0);
    const equal = try arena.getFn(*const fn ([*]const u8, [*]const u8, usize) callconv(.c) usize, 1);
    var dst: [1027]u8 = undefined;
    var other: [1025]u8 = undefined;
    for (&other, 0..) |*v, i| v.* = if (i % 3 == 0) 1 else 0xab;
    for ([_]usize{ 0, 1, 15, 16, 17, 31, 32, 1025 }) |n| {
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

test "AArch64 fused optimization emits the serial image in FnId order on every run" {
    const backend = @import("codegen/aarch64/module.zig");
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
        var code = try aarch64.compileModule(a, &single, .native);
        defer code.deinit(a);
        try serial.fn_byte_offsets.append(a, @intCast(serial.asBytes().len));
        try serial.fn_frame_sizes.appendSlice(a, code.fn_frame_sizes.items);
        try serial.words.appendSlice(a, code.words.items);
    }
    for (0..3) |_| {
        var mod: Module = .{};
        defer mod.deinit(a);
        for (0..count) |i| try Leaf.append(&mod, i);
        var fused = try backend.compileOptimizedModuleFused(a, &mod, .native);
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
    const backend = @import("codegen/aarch64/module.zig");
    var parallel = try backend.compileOptimizedModuleFused(a, &mod, .native);
    defer parallel.deinit(a);

    // Relative branches inside each pair are independent of the pair's base.
    var offset: usize = 0;
    for (0..count) |i| {
        var pair: Module = .{};
        defer pair.deinit(a);
        try Pair.append(&pair, i);
        _ = try opt.optimizeModule(a, &pair);
        var serial = try aarch64.compileModule(a, &pair, .native);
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

const gpu = @import("codegen/gpu/mod.zig");
fn gpuKernel(loop: bool) !ssa.Function {
    var b = try SsaBuilder.init(testing.allocator, if (loop) "repeatAdd" else "scaledAdd", &.{ .ptr, .ptr, .ptr, .u32 }, .void);
    defer b.deinit();
    const entry = try b.createBlock();
    b.switchToBlock(entry);
    try b.sealBlock(entry);
    const tid = try b.param(3);
    const x = try b.load32(try b.gep(try b.param(0), tid, 4), 0);
    const y = try b.load32(try b.gep(try b.param(1), tid, 4), 0);
    const out = try b.gep(try b.param(2), tid, 4);
    const three = try b.constTyped(.u32, 3);
    if (loop) {
        const header = try b.createBlock();
        const body = try b.createBlock();
        const done = try b.createBlock();
        const zero = try b.constTyped(.u32, 0);
        const one = try b.constTyped(.u32, 1);
        try b.writeVar(0, entry, zero);
        try b.writeVar(1, entry, try b.binop(.add, .u32, y, zero));
        try b.jump(header);
        b.switchToBlock(header);
        const i = try b.readVar(0, header);
        const sum = try b.readVar(1, header);
        try b.branch(try b.cmp(.cmp_ult, i, three), body, done);
        b.switchToBlock(body);
        try b.sealBlock(body);
        try b.writeVar(0, body, try b.binop(.add, .u32, i, one));
        try b.writeVar(1, body, try b.binop(.add, .u32, sum, x));
        try b.jump(header);
        try b.sealBlock(header);
        b.switchToBlock(done);
        try b.sealBlock(done);
        try b.store32(out, sum, 0);
    } else {
        const product = try b.binop(.mul, .u32, x, three);
        try b.store32(out, try b.binop(.add, .u32, product, y), 0);
    }
    try b.ret(null);
    return b.finish();
}
test "GPU SSA scaled add and loop emit on all targets" {
    const a = testing.allocator;
    for ([_]bool{ false, true }) |loop| {
        var f = try gpuKernel(loop);
        defer f.deinit(a);
        if (loop) try testing.expectEqual(4, f.phi_incomings.items.len);
        inline for (comptime std.meta.tags(gpu.GpuTarget)) |target| {
            const bytes = try gpu.emitKernel(a, &f, target);
            defer a.free(bytes);
            switch (target) {
                .spirv => {
                    try gpu.validateSpirv(bytes);
                    try testing.expectEqual(0x07230203, std.mem.readInt(u32, bytes[0..4], .little));
                    try testing.expectEqual(0x00010600, std.mem.readInt(u32, bytes[4..8], .little));
                    const words = std.mem.bytesAsSlice(u32, bytes);
                    var cursor: usize = 5;
                    while (cursor < words.len and words[cursor] & 65535 != 251) cursor += words[cursor] >> 16;
                    try testing.expect(cursor + 2 < words.len);
                    const default_label = words[cursor + 2];
                    words[cursor + 2] = 18; // Loop merge cannot double as a switch case.
                    try testing.expectError(error.InvalidSpirv, gpu.validateSpirv(bytes));
                    words[cursor + 2] = default_label;
                    @memset(bytes[20..24], 0);
                    try testing.expectError(error.InvalidSpirv, gpu.validateSpirv(bytes));
                },
                .metal_msl, .wgsl, .nvidia_ptx => {
                    const marker = switch (target) {
                        .metal_msl => "kernel void ",
                        .wgsl => "@compute @workgroup_size(64)",
                        .nvidia_ptx => ".version 8.4",
                        .spirv => unreachable,
                    };
                    try testing.expect(std.mem.find(u8, bytes, marker) != null);
                    if (target == .nvidia_ptx) try testing.expect(std.mem.find(u8, bytes, "mad.wide.u32") != null);
                    try testing.expect(std.mem.find(u8, bytes, f.name) != null);
                },
            }
        }
    }
}

test "GPU SSA refuses host operations before target selection" {
    var f = try gpuKernel(false);
    defer f.deinit(testing.allocator);
    for ([_]ssa.Op{ .syscall, .extern_addr }) |op| {
        f.insts.items(.op)[1] = op;
        for (std.meta.tags(gpu.GpuTarget)) |t| try testing.expectError(error.UnsupportedGpuOp, gpu.emitKernel(testing.allocator, &f, t));
    }
}

test "GPU SSA live Metal zero-copy parity" {
    const builtin = @import("builtin");
    if (builtin.os.tag != .macos or builtin.cpu.arch != .aarch64) return error.SkipZigTest;
    const n = 1 << 20;
    const pages = std.heap.page_allocator;
    const x = try pages.alloc(u32, n);
    defer pages.free(x);
    const y = try pages.alloc(u32, n);
    defer pages.free(y);
    const out = try pages.alloc(u32, n);
    defer pages.free(out);
    for (x, y, 0..) |*p, *q, i| {
        p.* = @as(u32, @intCast(i)) *% 0x9e3779b9;
        q.* = @as(u32, @intCast(i)) ^ 0xcafebabe;
    }
    const a = testing.allocator;
    for ([_]bool{ false, true }) |loop| {
        var f = try gpuKernel(loop);
        defer f.deinit(a);
        const source = try gpu.emitKernel(a, &f, .metal_msl);
        defer a.free(source);
        @memset(out, 0);
        const us = try gpu.msl.run(a, testing.io, source, f.name, &.{ std.mem.sliceAsBytes(x), std.mem.sliceAsBytes(y), std.mem.sliceAsBytes(out) }, n);
        for (x, y, out) |p, q, r| try testing.expectEqual(p *% 3 +% q, r);
        std.debug.print("Metal {s} {d}/{d} elements, {d:.2} us, {d:.2} GB/s\n", .{ f.name, n, n, us, n * 12 / (us * 1000) });
    }
}

test "GPU SSA contended atomic increment" {
    const a = testing.allocator;
    var b = try SsaBuilder.init(a, "countThreads", &.{ .ptr, .u32 }, .void);
    defer b.deinit();
    const entry = try b.createBlock();
    b.switchToBlock(entry);
    try b.sealBlock(entry);
    _ = try b.atomicRmwAdd(.u32, try b.param(0), try b.constTyped(.u32, 1));
    try b.ret(null);
    var f = try b.finish();
    defer f.deinit(a);
    const ptx = try gpu.emitKernel(a, &f, .nvidia_ptx);
    defer a.free(ptx);
    try testing.expect(std.mem.find(u8, ptx, "atom.acq_rel.gpu.global.add.u32") != null);
    const source = try gpu.emitKernel(a, &f, .metal_msl);
    defer a.free(source);
    const builtin = @import("builtin");
    if (builtin.os.tag == .macos and builtin.cpu.arch == .aarch64) {
        const page = try std.heap.page_allocator.alloc(u32, std.heap.pageSize() / 4);
        defer std.heap.page_allocator.free(page);
        page[0] = 0;
        _ = try gpu.msl.run(a, testing.io, source, f.name, &.{std.mem.sliceAsBytes(page)}, 4096);
        try testing.expectEqual(4096, page[0]);
    }
}

test "GPU archive cold and warm" {
    try gpu.archive_cache.benchmark();
}
test "GPU tiles reduction transpose and GEMM" {
    try gpu.tiles.checkTargets();
    try gpu.tiles.benchmark();
}
test "GPU producer consumer fusion" {
    try gpu.fuse.checkTargets();
    try gpu.fuse.benchmark();
}
test "GPU CLI Rust to Metal" {
    try @import("cli/gpu_cmd.zig").liveTest();
}

test "GPU persistent batched shared slots" {
    const a = testing.allocator;
    const n = 1 << 20;
    const bytes = n * 4;
    var pool = try gpu.ring_pool.Pool.init(a, testing.io, &.{ bytes, bytes, bytes });
    defer pool.deinit();
    const x = pool.words(0);
    const y = pool.words(1);
    for (x, y, 0..) |*v, *w, i| {
        v.* = @intCast(i);
        w.* = 17;
    }
    if (!gpu.msl.supported) {
        try testing.expectError(error.UnsupportedPlatform, pool.begin());
        return;
    }
    var f = try gpuKernel(false);
    defer f.deinit(a);
    const source = try gpu.emitKernel(a, &f, .metal_msl);
    defer a.free(source);
    const pipe = try pool.pipeline(source, f.name);
    try testing.expectEqual(pipe, try pool.pipeline(source, f.name));
    try testing.expectError(error.NoBatch, pool.finish());
    const repeats = 16;
    for (0..2) |batch| {
        try pool.begin();
        try testing.expectError(error.BatchActive, pool.begin());
        try testing.expectError(error.InvalidBuffer, pool.dispatch(pipe, &.{ 0, 1, 3 }, n, 256));
        for (0..repeats) |i| try pool.dispatch(pipe, if (i % 2 == 0) &.{ 0, 1, 2 } else &.{ 2, 1, 0 }, n, 256);
        const us = try pool.finish();
        if (batch == 1) std.debug.print("Metal batch {d:.2} us, {d:.2} us/dispatch, {d:.2} GB/s\n", .{ us, us / repeats, bytes * 3 * repeats / (us * 1000) });
    }
    var scale: u32 = 1;
    var bias: u32 = 0;
    for (0..2 * repeats) |_| {
        scale *%= 3;
        bias = bias *% 3 +% 17;
    }
    try testing.expectEqual(x.ptr, pool.words(0).ptr);
    for (x, 0..) |v, i| try testing.expectEqual(@as(u32, @intCast(i)) *% scale +% bias, v);
}

test "GPU CLI emits from disk and reads cached results" {
    var tmp = testing.tmpDir(.{});
    defer tmp.cleanup();
    const io = testing.io;
    const a = testing.allocator;
    try tmp.dir.writeFile(io, .{ .sub_path = "map.rs", .data = "pub fn kernel(tid: u32) -> u32 { (tid * 3) ^ 90 }" });
    const path = try tmp.dir.realPathFileAlloc(io, "map.rs", a);
    defer a.free(path);
    const cli = @import("cli/gpu_cmd.zig");
    for ([_][]const u8{ "--target=ptx", "--target=spirv", "--target=wgsl", "--target=metal" }) |arg| {
        var out: std.Io.Writer.Allocating = .init(a);
        defer out.deinit();
        for (0..2) |_| try testing.expectEqual(0, try cli.command(a, io, &.{ "emit", arg, path }, &out.writer));
        const bytes = out.written();
        try testing.expect(bytes.len > 0);
        try testing.expectEqualSlices(u8, bytes[0 .. bytes.len / 2], bytes[bytes.len / 2 ..]);
    }
}

const dataflow = @import("ir/opt/gpu_dataflow.zig");

fn dataflowFixture(a: std.mem.Allocator, seed: usize) !ssa.Function {
    var b = try SsaBuilder.init(a, "flow", &.{ .ptr, .u64, .u64 }, .u64);
    defer b.deinit();
    const entry = try b.createBlock();
    b.switchToBlock(entry);
    try b.sealBlock(entry);
    if (seed == 0) {
        const x = try b.param(1);
        const y = try b.param(2);
        _ = try b.mul(x, y);
        try b.ret(try b.add(x, y));
        return b.finish();
    }
    const ptr = try b.param(0);
    const x = try b.param(1);
    const y = try b.param(2);
    var v = x;
    for (0..1 + seed % 37) |i| {
        v = if ((seed >> @intCast(i % 14)) & 1 == 0) try b.add(v, y) else try b.bitXor(v, x);
    }
    var dead = try b.sub(y, v);
    for (0..1 + seed % 7) |_| dead = try b.mul(dead, x);
    if (seed % 2 == 0) {
        const left = try b.createBlock();
        const right = try b.createBlock();
        const merge = try b.createBlock();
        try b.branch(try b.cmp(.cmp_ult, x, y), left, right);
        for ([_]ssa.BlockId{ left, right }) |block| {
            b.switchToBlock(block);
            try b.sealBlock(block);
            try b.writeVar(0, block, if (block == left) try b.mul(v, y) else try b.sub(v, x));
            try b.jump(merge);
        }
        b.switchToBlock(merge);
        try b.sealBlock(merge);
        v = try b.readVar(0, merge);
    }
    try b.store64(ptr, try b.add(v, x), 0);
    _ = try b.call(0, .u64, &.{ ptr, v, try b.mul(y, v) });
    try b.ret(v);
    return b.finish();
}

test "GPU dataflow Metal batch parity and warm throughput" {
    const clock = std.Io.Clock.awake;
    for ([_]usize{ 4096, 16384 }) |n| {
        var arena = std.heap.ArenaAllocator.init(testing.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        const inputs = try a.alloc(ssa.Function, n);
        for (inputs, 0..) |*f, i| f.* = try dataflowFixture(a, i);
        var reference = try dataflow.Batch.init(testing.allocator, testing.io, inputs);
        defer reference.deinit();
        var batch = try dataflow.Batch.init(testing.allocator, testing.io, inputs);
        defer batch.deinit();
        reference.cpu();
        try batch.run();
        try testing.expectEqualSlices(u32, &.{ 0, 0, 0, 1, 0, 0 }, reference.dead[0..6]);
        try testing.expectEqualSlices(u32, &.{ 0, 4, 4, 3, 5, 5 }, reference.last[0..6]);
        try testing.expectEqual(@as(u32, 3), reference.peak[0]);
        @memset(batch.dead, 0xdeadbeef);
        @memset(batch.last, 0xdeadbeef);
        @memset(batch.peak, 0xdeadbeef);
        const start = clock.now(testing.io);
        reference.cpu();
        const mid = clock.now(testing.io);
        try batch.run();
        const end = clock.now(testing.io);
        if (dataflow.supported) {
            const cpu_ms = @as(f64, @floatFromInt(start.durationTo(mid).nanoseconds)) / 1e6;
            const gpu_ms = @as(f64, @floatFromInt(mid.durationTo(end).nanoseconds)) / 1e6;
            const scale = @as(f64, @floatFromInt(n)) * 1000;
            std.debug.print("🔅 SSA {d} functions, Metal {d:.3} ms ({d:.0} functions/s), CPU {d:.3} ms ({d:.0} functions/s)\n", .{ n, gpu_ms, scale / gpu_ms, cpu_ms, scale / cpu_ms });
        }
        try testing.expectEqualSlices(u32, reference.dead, batch.dead);
        try testing.expectEqualSlices(u32, reference.last, batch.last);
        try testing.expectEqualSlices(u32, reference.peak, batch.peak);
        if (n == 4096) {
            try batch.applyDeadMask(a, inputs);
            var scratch = try @import("l1_frontier.zig").L1ScratchSlab.init(a);
            defer scratch.deinit(a);
            for (inputs, 0..) |*f, i| {
                scratch.reset();
                try @import("ir/opt/validate.zig").validateFuncWithScratch(scratch.allocator(), f, null);
                const ops = f.insts.items(.op);
                try testing.expectEqual(@as(usize, if (i == 0) 0 else 1), std.mem.countScalar(ssa.Op, ops, .store64));
                try testing.expectEqual(@as(usize, if (i == 0) 0 else 1), std.mem.countScalar(ssa.Op, ops, .call));
                try testing.expectEqual(@as(usize, if (i == 0) 0 else if (i % 2 == 0) 2 else 1), std.mem.countScalar(ssa.Op, ops, .mul));
            }
        }
    }
}

const bridge = @import("ir/shallow_bridge.zig");
const clampSource = "fn clamp_in_place(x: &mut i64, lo: i64, hi: i64) { *x = if *x < lo { lo } else if *x > hi { hi } else { *x }; }";
const swapSource = "fn swap_pair(a: &mut i64, b: &mut i64) { let t = *a; *a = *b; *b = t; }";
const incSource = "fn inc_all(v: &mut Vec<u32>) { for x in v.iter_mut() { *x = *x + 1; } }";

const ShallowNative = struct {
    arena: jit.JitArena,
    entry: ssa.FnId,

    // Give the source definition a reachable entry without duplicating its body in SSA.
    fn compile(src: []const u8) !ShallowNative {
        const a = testing.allocator;
        var ws = try @import("sema/workspace/mod.zig").Workspace.loadFromSource(a, "shallow", src);
        defer ws.deinit(a);
        try testing.expectEqual(0, ws.totalParseErrors());
        try testing.expectEqual(0, ws.totalInvalidTokens());
        var res = try @import("sema/resolve/mod.zig").resolveWorkspace(a, &ws);
        defer res.deinit(a);
        try testing.expectEqual(0, res.error_count);
        var ctx = try @import("sema/typeck.zig").checkWorkspace(a, &ws, &res);
        defer ctx.deinit(a);
        var lowered = try @import("sema/lower.zig").lowerWorkspace(a, &ws, &res, &ctx, .{ .print_error = true });
        defer lowered.deinit(a);
        const entry = lowered.main_fn orelse return error.MissingEntry;
        return .{ .arena = try loadTestModule(&lowered.module), .entry = entry };
    }
};

test "shallow bridge erases unique borrows and matches in-place MAP_JIT" {
    var pool = std.heap.ArenaAllocator.init(testing.allocator);
    defer pool.deinit();
    const a = pool.allocator();
    const clamp = try bridge.translate(a, clampSource);
    const swap = try bridge.translate(a, swapSource);
    const inc = try bridge.translate(a, incSource);
    for ([_][]const u8{ clamp.text, swap.text, inc.text }) |text| {
        for ([_][]const u8{ "(def", "(sig", "(body" }) |term|
            try testing.expect(std.mem.find(u8, text, term) != null);
        for ([_][]const u8{ "&mut", "ptr", "heap", "load", "store", "MIR", "Vec" }) |term|
            try testing.expect(std.mem.find(u8, text, term) == null);
    }
    var c = try ShallowNative.compile(clampSource ++ "\nfn main(x: &mut i64, lo: i64, hi: i64) -> u64 { clamp_in_place(x, lo, hi); 0 }");
    defer c.arena.deinit();
    var s = try ShallowNative.compile(swapSource ++ "\nfn main(a: &mut i64, b: &mut i64) -> u64 { swap_pair(a, b); 0 }");
    defer s.arena.deinit();
    var v = try ShallowNative.compile(incSource ++ "\nfn main(v: &mut Vec<u32>) -> u64 { inc_all(v); 0 }");
    defer v.arena.deinit();

    var prng = std.Random.DefaultPrng.init(8473);
    const rng = prng.random();
    const edges = [_]i64{ std.math.minInt(i64), -1, 0, 1, std.math.maxInt(i64) };
    for (0..160) |n| {
        const x = if (n < edges.len) edges[n] else rng.int(i64);
        const y = if (n < edges.len) edges[edges.len - 1 - n] else rng.int(i64);
        const z = rng.int(i64);
        const lo = @min(y, z);
        const hi = @max(y, z);
        var left = x;
        var right = y;
        const result = try clamp.eval(a, &.{ .{ .int = x }, .{ .int = lo }, .{ .int = hi } });
        _ = try c.arena.call3(c.entry, @intFromPtr(&left), @bitCast(lo), @bitCast(hi));
        try testing.expectEqual(result[0].int, left);
        left = x;
        const swapped = try swap.eval(a, &.{ .{ .int = x }, .{ .int = y } });
        _ = try s.arena.call2(s.entry, @intFromPtr(&left), @intFromPtr(&right));
        try testing.expectEqual(swapped[0].int, left);
        try testing.expectEqual(swapped[1].int, right);

        var input: [33]u32 = undefined;
        for (&input) |*item| item.* = rng.int(u32) % std.math.maxInt(u32);
        input[0] = std.math.maxInt(u32) - 1;
        var data = input;
        const len = n % (data.len + 1);
        const incremented = try inc.eval(a, &.{.{ .list = input[0..len] }});
        // Blaze Vec ABI stores the data address, element count and capacity.
        var header = [_]usize{ @intFromPtr(&data), len, data.len };
        _ = try v.arena.call1(v.entry, @intFromPtr(&header));
        try testing.expectEqualSlices(usize, &.{ @intFromPtr(&data), len, data.len }, &header);
        try testing.expectEqualSlices(u32, incremented[0].list, data[0..len]);
        try testing.expectEqualSlices(u32, input[len..], data[len..]);
    }
}

test "shallow bridge refuses deep operations and duplicate mutable places" {
    var pool = std.heap.ArenaAllocator.init(testing.allocator);
    defer pool.deinit();
    const a = pool.allocator();
    try testing.expectError(error.RawPointerRequiresDeepModel, bridge.translate(a, "fn bad(x: *mut i64) { *x = 1; }"));
    try testing.expectError(error.RawPointerRequiresDeepModel, bridge.translate(a, "fn bad(x: *const i64) -> i64 { *x }"));
    try testing.expectError(error.UnsafeRequiresDeepModel, bridge.translate(a, "fn bad(x: &mut i64) { unsafe { *x = 1; } }"));
    const swap = try bridge.translate(a, swapSource);
    try testing.expectError(error.AliasedMutBorrow, swap.checkUnique(&.{ 1, 1 }));
    try swap.checkUnique(&.{ 1, 2 });
}

test "shallow bridge binds pre and post values in one namespace" {
    var pool = std.heap.ArenaAllocator.init(testing.allocator);
    defer pool.deinit();
    const a = pool.allocator();
    const f = try bridge.translate(a, "fn encode(x: &mut i64) -> (r: i64) requires(*x >= 0) ensures(r == *x) { *x = *x + 1; *x }");
    for ([_][]const u8{ "(requires (ge x 0))", "(ensures (equal r x'))", "(thm encode.correct", "(tuple $1 $1)" }) |fragment|
        try testing.expect(std.mem.find(u8, f.text, fragment) != null);
    const out = try f.eval(a, &.{.{ .int = 41 }});
    try testing.expectEqual(42, out[0].int);
    try testing.expectEqual(42, out[1].int);
    try testing.expectError(error.Overflow, f.eval(a, &.{.{ .int = std.math.maxInt(i64) }}));
    for ([_][]const u8{ "fn bad() { syscall(); }", "fn bad() { foreign(); }", "extern fn bad() {}" }) |src|
        try testing.expectError(error.UnsafeRequiresDeepModel, bridge.translate(a, src));
}

test "shallow bridge shares records and variants across pure definitions" {
    var pool = std.heap.ArenaAllocator.init(testing.allocator);
    defer pool.deinit();
    const a = pool.allocator();
    const encode = try bridge.translate(a, "fn encode(x: i64) -> Packet { Packet { code: x, kind: Kind::Data } }");
    const decode = try bridge.translate(a, "fn decode(p: Packet) -> i64 { p.code }");
    const packet = try encode.eval(a, &.{.{ .int = -7 }});
    try testing.expectEqualStrings("Data", packet[0].nominal.fields[1].value.nominal.variant.?);
    const result = try decode.eval(a, packet);
    try testing.expectEqual(-7, result[0].int);
}

test "parallel reachability pins only live pointers and preserves distinct signatures" {
    const a = testing.allocator;
    var m: Module = .{};
    defer m.deinit(a);
    // Cross the parallel scan threshold. Dead pointer references must
    // neither pin function 2 nor make the unreferenced table slot live.
    const table = try m.addVtable(a, &.{ 3, 4 });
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
    const arm = @import("codegen/aarch64/regalloc.zig");
    const x86 = @import("codegen/x86_64.zig");
    const a = testing.allocator;
    for ([_]bool{ false, true }) |loop| {
        var mod: Module = .{};
        defer mod.deinit(a);
        var b = try testBuilder("liveness", &.{.u64});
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

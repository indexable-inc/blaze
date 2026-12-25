const fixture = @import("fixture.zig");
const std = @import("std");
const testing = std.testing;
const ssa = @import("../../ir/ssa/mod.zig");
const opt = @import("../../ir/opt.zig");
const aarch64 = @import("../aarch64.zig");
const jit = @import("../jit.zig");
const SsaBuilder = ssa.SsaBuilder;
const Module = ssa.Module;
const IrType = ssa.IrType;
const math = std.math;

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
    try ssa.validateModule(allocator, &mod);
    const order = [_]ssa.Op{
        .atomic_store,  .atomic_load,    .atomic_rmw_xchg, .atomic_rmw_sub, .atomic_fence, .atomic_rmw_and,
        .atomic_rmw_or, .atomic_rmw_xor, .atomic_load,
    };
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
    var compiled = try aarch64.compileModule(allocator, &mod, .native, .native());
    defer compiled.deinit(allocator);
    try fixture.requireArmJit();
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
    for ([_]u64{ 0xff, 0xffff_ffff, math.maxInt(u64) }, 2..) |mask, id| {
        counter = math.maxInt(u64);
        try testing.expectEqual(@as(u64, 91 + 0x3a), try arena.call1(@intCast(id), addr));
        try testing.expectEqual(~mask | 0x3a, counter);
    }
}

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

    var compiled = try fixture.compileNative(testing.allocator, &mod);
    defer compiled.deinit(allocator);

    try fixture.requireArmJit();
    var arena = try jit.JitArena.load(allocator, &compiled);
    defer arena.deinit();

    try testing.expectEqual(@as(u64, 55), try arena.call1(0, 10));
    try testing.expectEqual(@as(u64, 6765), try arena.call1(0, 20));
    try testing.expectEqual(@as(u64, 5050), try arena.call2(1, 1, 100));
    try testing.expectEqual(@as(u64, 5105), try arena.call2(2, 10, 100));
}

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

    try ssa.validateModule(allocator, &mod);
    const inlined = try opt.testing.inlineSmallFunctions(allocator, &mod, 32);
    try testing.expect(inlined >= 5); // 4x byteset_add + 1x byteset_contains inlined into test_byteset!
    _ = try opt.optimizeModule(allocator, &mod);
    try ssa.validateModule(allocator, &mod);

    var compiled = try aarch64.compileModule(allocator, &mod, .native, .native());
    defer compiled.deinit(allocator);

    try fixture.requireArmJit();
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
    try testing.expectEqual(math.maxInt(u64), try arena.call1(3, 'Q'));
}

test "native loop spills cold outer values but keeps the hot recurrence in registers" {
    const a = testing.allocator;
    var mod: Module = .{};
    defer mod.deinit(a);
    var b = try fixture.builder("outer_pressure", &.{.u64});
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
    try ssa.validateModule(a, &mod);
    var native = try aarch64.compileModule(a, &mod, .native, .native());
    defer native.deinit(a);
    const words = native.words.items;
    // The only branch backwards, with a condition or without, delimits the header, the body and what the phis cost.
    for (words, 0..) |word, pc| {
        const distance = if (word & 0xfe00_0000 == 0x1600_0000)
            0x0400_0000 - (word & 0x03ff_ffff)
        else if (word & 0x7e80_0000 == 0x3480_0000 or word & 0xff80_0010 == 0x5480_0000)
            0x8_0000 - (word >> 5 & 0x7_ffff)
        else
            continue;
        try testing.expect(distance <= pc);
        for (words[pc - distance .. pc]) |w| {
            // Load/store major opcode with Rn = SP, including paired spills.
            try testing.expect(w & 0x0a00_03e0 != 0x0800_03e0);
        }
        break;
    } else return error.MissingBackedge;
    try fixture.requireArmJit();
    var arena = try jit.JitArena.load(a, &native);
    defer arena.deinit();
    for ([_]u64{ 0, 1, 7, 100 }) |k|
        try testing.expectEqual(32 * k + 528 + k * (k + 1) / 2, try arena.call1(id, k));
}

test "MAP_JIT inlines branching callee, promotes loop accumulator and hoists invariant square" {
    const a = testing.allocator;
    var mod: Module = .{};
    defer mod.deinit(a);
    var leaf = try fixture.builder("step", &.{.u64});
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

    var b = try fixture.builder("accumulate", &.{ .u64, .u64 });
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
    var arena = try fixture.load(&mod);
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

test "a comparison with a small constant on either side takes one instruction and answers the same" {
    const allocator = testing.allocator;
    const ops = [_]ssa.Op{ .cmp_eq, .cmp_ne, .cmp_lt, .cmp_le, .cmp_ult, .cmp_ule };
    const limits = [_]u64{ 0, 1, 9, 4095, 4096 };
    var mod: Module = .{};
    defer mod.deinit(allocator);
    for (ops) |op| {
        for (limits) |limit| {
            for ([_]bool{ false, true }) |first| {
                for ([_]bool{ false, true }) |branches| {
                    var b = try SsaBuilder.init(allocator, "compare", &.{.u64}, .u64);
                    defer b.deinit();
                    b.switchToBlock(try b.createBlock());
                    const x = try b.param(0);
                    const c = try b.constU64(limit);
                    const answer = if (first) try b.cmp(op, c, x) else try b.cmp(op, x, c);
                    if (branches) {
                        const yes = try b.createBlock();
                        const no = try b.createBlock();
                        try b.branch(answer, yes, no);
                        b.switchToBlock(yes);
                        try b.ret(try b.constU64(1));
                        b.switchToBlock(no);
                        try b.ret(try b.constU64(0));
                    } else try b.ret(answer);
                    _ = try mod.addFunction(allocator, try b.finish());
                }
            }
        }
    }
    var compiled = try aarch64.compileModule(allocator, &mod, .native, .native());
    defer compiled.deinit(allocator);
    // subs xzr, xN, #limit
    var immediate: usize = 0;
    for (compiled.words.items[0..compiled.code_words]) |w| {
        immediate += @intFromBool(w & 0xFF80001F == 0xF100001F and w >> 10 & 4095 == 9);
    }
    try testing.expectEqual(ops.len * 4, immediate);
    try fixture.requireArmJit();
    var arena = try jit.JitArena.load(allocator, &compiled);
    defer arena.deinit();
    var next: u32 = 0;
    for (ops) |op| {
        for (limits) |limit| {
            for ([_]bool{ false, true }) |first| {
                for ([_]bool{ false, true }) |_| {
                    const run = try arena.getFn(*const fn (u64) callconv(.c) u64, next);
                    next += 1;
                    for ([_]u64{
                        0,       1,             2,                8,    9,
                        10,      4094,          4095,             4096, 4097,
                        1 << 63, (1 << 63) - 1, math.maxInt(u64),
                    }) |x| {
                        const l = if (first) limit else x;
                        const r = if (first) x else limit;
                        const says = switch (op) {
                            .cmp_eq => l == r,
                            .cmp_ne => l != r,
                            .cmp_lt => @as(i64, @bitCast(l)) < @as(i64, @bitCast(r)),
                            .cmp_le => @as(i64, @bitCast(l)) <= @as(i64, @bitCast(r)),
                            .cmp_ult => l < r,
                            .cmp_ule => l <= r,
                            else => unreachable,
                        };
                        try testing.expectEqual(@intFromBool(says), run(x));
                    }
                }
            }
        }
    }
}

//! Live Apple Silicon Proof Suite for `blaze` IR, `aegraph` Optimizer,
//! Rattle-Style Validator, Native AArch64 Emitter, `MAP_JIT`, and Signed Mach-O Backend.

const std = @import("std");
const testing = std.testing;
const ssa = @import("ir/ssa.zig");
const opt = @import("ir/opt.zig");
const aarch64 = @import("codegen/aarch64.zig");
const jit = @import("codegen/jit.zig");
const macho = @import("codegen/macho.zig");

const SsaBuilder = ssa.SsaBuilder;
const Module = ssa.Module;
const IrType = ssa.IrType;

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

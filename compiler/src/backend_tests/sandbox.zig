const std = @import("std");
const testing = std.testing;
const ssa = @import("../ir/ssa/mod.zig");
const opt = @import("../ir/opt.zig");
const aarch64 = @import("../codegen/aarch64.zig");
const jit = @import("../codegen/jit.zig");
const SsaBuilder = ssa.SsaBuilder;
const Module = ssa.Module;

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
    try @import("../e2e_tests.zig").requireArmJit();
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
            if (mode == .native and jit.arm_host) {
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

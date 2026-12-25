const std = @import("std");
const testing = std.testing;
const ssa = @import("../../ir/ssa/mod.zig");
const opt = @import("../../ir/opt.zig");
const aarch64 = @import("../aarch64.zig");
const jit = @import("../jit.zig");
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
                try testing.expectError(
                    error.UnconfinedMemForbiddenInSfi,
                    aarch64.compileModule(a, &mod, mode, .native()),
                );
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
    try testing.expectError(error.UnallocatedValue, aarch64.compileModule(a, &mod, .native, .native()));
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
    try ssa.validateModule(a, &mod);
    var native = try aarch64.compileModule(a, &mod, .native, .native());
    defer native.deinit(a);
    try @import("fixture.zig").requireArmJit();
    var arena = try jit.JitArena.load(a, &native);
    defer arena.deinit();
    for ([_]u64{ 0, 1, 7, 35 }) |x0| {
        try testing.expectEqual(x0 * (32 * x0 + 528), try arena.call1(id, x0));
    }
    var sfi = try aarch64.compileModule(a, &mod, .sfi_aarch64_v1, .native());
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
            var compiled = try aarch64.compileModule(a, &mod, mode, .native());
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
        try ssa.validateModule(allocator, &mod);

        _ = try opt.optimizeModule(allocator, &mod);
        try ssa.validateModule(allocator, &mod);
        var guard = try aarch64.compileModule(allocator, &mod, .sc_sfi_guard4g, .native());
        defer guard.deinit(allocator);
        const verified = try verifyScSfiGuard4gWords(guard.words.items[0..guard.code_words]);
        try testing.expect(verified.backedges >= 1);

        var compiled = try aarch64.compileModule(allocator, &mod, .sfi_aarch64_v1, .native());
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

        try testing.expectError(
            error.SyscallForbiddenInSfi,
            aarch64.compileModule(allocator, &mod, .sfi_aarch64_v1, .native()),
        );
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

        try testing.expectError(
            error.UnconfinedMemForbiddenInSfi,
            aarch64.compileModule(allocator, &mod, .sfi_aarch64_v1, .native()),
        );
    }
}

/// Exact Zig port of `indexable-inc/standard-compute/crates/sc-sfi-verify/src/aarch64.rs`
/// `GuardPage4GiB` structural verification rules.
pub fn verifyScSfiGuard4gWords(words: []const u32) !struct { frame_bytes: u32, backedges: u32 } {
    if (words.len == 0) return error.EmptyProgram;
    const RET: u32 = 0xd65f_03c0;
    const SAVE: u32 = 0xf900_03fe;
    const RESTORE: u32 = 0xf940_03fe;
    const max_frame: u32 = 64 * 1024;

    const at = struct {
        fn f(ws_in: []const u32, idx: i64) u32 {
            if (idx >= 0 and idx < @as(i64, @intCast(ws_in.len))) return ws_in[@intCast(idx)];
            return 0;
        }
    }.f;
    const fuel = struct {
        fn f(w: u32) u32 {
            return if ((w & 0xffc0_03ff) == 0xf100_037b) (w >> 10) & 4095 else 0;
        }
    }.f;
    const direct = struct {
        fn f(w: u32) bool {
            return (w & 0x7c00_0000) == 0x1400_0000;
        }
    }.f;
    const conditional = struct {
        fn f(w: u32) bool {
            return (w & 0xff00_0010) == 0x5400_0000;
        }
    }.f;
    const compare = struct {
        fn f(w: u32) bool {
            return (w & 0x7e00_0000) == 0x3400_0000;
        }
    }.f;
    const indexed = struct {
        fn f(w: u32) bool {
            return (w & 0x3f20_0c00) == 0x3820_0800;
        }
    }.f;
    const guard = struct {
        fn f(w: u32, k: u32, remaining: bool) bool {
            if (k == 0 or (w & 0xff00_0010) != 0x5400_0000) return false;
            return switch (w & 15) {
                4, 11, 13 => !remaining,
                5, 10, 12 => remaining,
                else => false,
            };
        }
    }.f;
    const target = struct {
        fn f(pc: i64, w: u32) i64 {
            const delta: i32 = if ((w & 0x7c00_0000) == 0x1400_0000)
                @as(i32, @bitCast(w << 6)) >> 6
            else
                @as(i32, @bitCast(w << 8)) >> 13;
            return pc + @as(i64, delta);
        }
    }.f;

    var frame: u32 = 0;
    var saved = false;
    var edges: u32 = 0;
    const end: i64 = @intCast(words.len);

    for (words, 0..) |w, pc_u| {
        const pc: i64 = @intCast(pc_u);
        const prev = at(words, pc - 1);
        const next = at(words, pc + 1);
        const rd = w & 31;
        const rn = (w >> 5) & 31;
        const rm = (w >> 16) & 31;
        const sf = w >> 31;
        const op = (w >> 29) & 3;
        const imm = (w >> 10) & 4095;
        const size = w >> 30;
        const width = @as(u32, 1) << @intCast(size);
        const is_load = (w & (1 << 22)) != 0;

        const isReserved = struct {
            fn f(r: u32) bool {
                return (r >= 26 and r <= 28) or r == 30;
            }
        }.f;
        const isAdjust = struct {
            fn f(word: u32, fr: u32) bool {
                const shift: u5 = @intCast(12 * ((word >> 22) & 1));
                const val = ((word >> 10) & 4095) << shift;
                return fr > 0 and (word & 0xff80_03ff) == 0x9100_03ff and val == fr;
            }
        }.f;

        if (w == 0xd503_201f) {
            // NOP
        } else if (w == RET) {
            if (!(frame == 0 or isAdjust(prev, frame))) return error.InvalidStackFrame;
            if (!(!saved or at(words, pc - 2) == RESTORE)) return error.MissingLrSave;
        } else if ((w >> 24) == 0xd4 or (w >> 22) == 0x354) {
            return error.ForbiddenSystemInsn;
        } else if ((w >> 25) == 0x6b) {
            return error.ForbiddenIndirectBranch;
        } else if ((w & 0x1f00_0000) == 0x1000_0000) {
            return error.ForbiddenPcRelative;
        } else if (fuel(w) != 0) {
            // fuel decrement
        } else if ((w & 0xff80_03ff) == 0xd100_03ff) {
            const shift: u5 = @intCast(12 * ((w >> 22) & 1));
            const n = imm << shift;
            if (!(pc == 0 and n > 0 and (n % 16) == 0 and n <= max_frame)) return error.InvalidStackFrame;
            frame = n;
        } else if ((w & 0xff80_03ff) == 0x9100_03ff) {
            if (!(isAdjust(w, frame) and next == RET)) return error.InvalidStackFrame;
            if (!(!saved or prev == RESTORE)) return error.MissingLrSave;
        } else if ((w & 0x1f80_0000) == 0x1100_0000) {
            if (isReserved(rd) or (rd == 31 and (op & 1) == 0)) return error.ReservedRegisterWrite;
            if (rn == 31 or isReserved(rn)) return error.ReservedRegisterRead;
        } else if ((w & 0x1f00_0000) == 0x0a00_0000 or (w & 0x1f20_0000) == 0x0b00_0000) {
            if (isReserved(rd)) return error.ReservedRegisterWrite;
            if (isReserved(rn) or isReserved(rm)) return error.ReservedRegisterRead;
        } else if ((w & 0x1f80_0000) == 0x1280_0000) {
            if (isReserved(rd) or rd == 31) return error.ReservedRegisterWrite;
        } else if ((w & 0x7fe0_0000) == 0x1b00_0000) {
            if (isReserved(rd)) return error.ReservedRegisterWrite;
            if (isReserved(rn) or isReserved(rm) or isReserved(imm & 31)) return error.ReservedRegisterRead;
        } else if ((w & 0x7fe0_fc00) == 0x1ac0_0800 or (w & 0x7fe0_fc00) == 0x1ac0_0c00 or
            (w & 0x7fe0_fc00) == 0x1ac0_2000 or (w & 0x7fe0_fc00) == 0x1ac0_2400 or (w & 0x7fe0_fc00) == 0x1ac0_2800)
        {
            if (isReserved(rd)) return error.ReservedRegisterWrite;
            if (isReserved(rn) or isReserved(rm)) return error.ReservedRegisterRead;
        } else if ((w & 0x3f80_0000) == 0x3900_0000) {
            const off = imm * width;
            if (rn == 31) {
                if (off + width > frame) return error.StackOutOfBounds;
                if (w == SAVE and pc == 1) {
                    saved = true;
                } else if (w == RESTORE) {
                    if (!saved) return error.MissingLrSave;
                } else if (is_load) {
                    if (isReserved(rd) or rd == 31) return error.ReservedRegisterWrite;
                } else if ((saved and off < 8) or isReserved(rd)) return error.StackOutOfBounds;
            } else {
                return error.UnmaskedMemoryAccess;
            }
        } else if (indexed(w) and (w & (1 << 23)) == 0) {
            const option = (w >> 13) & 7;
            const shift_flag = (w & 4096) != 0;
            if (!(rn == 26 and option == 2 and !shift_flag)) return error.UnmaskedMemoryAccess;
            if (isReserved(rm)) return error.ReservedRegisterRead;
            if (is_load) {
                if (isReserved(rd) or rd == 31) return error.ReservedRegisterWrite;
            } else if (isReserved(rd)) return error.ReservedRegisterRead;
        } else if (direct(w) or conditional(w) or compare(w)) {
            if (direct(w) and sf != 0 and !saved) return error.MissingLrSave;
            if (compare(w) and isReserved(rd)) return error.ReservedRegisterRead;
            const t = target(pc, w);
            if (t < 0 or t >= end) return error.BranchOutOfBounds;
            if (t <= pc) {
                if (!guard(w, fuel(prev), true)) {
                    if (!guard(prev, fuel(at(words, pc - 2)), false)) return error.UnguardedBackwardBranch;
                    const et = target(pc - 1, prev);
                    const exit_ok = if (frame == 0)
                        at(words, et) == RET
                    else blk: {
                        const a = et + @as(i64, if (saved) 1 else 0);
                        break :blk (!saved or at(words, et) == RESTORE) and
                            isAdjust(at(words, a), frame) and
                            at(words, a + 1) == RET;
                    };
                    if (!exit_ok) return error.InvalidFuelGuardTarget;
                }
                edges += 1;
            }
        } else {
            return error.UnknownOpcode;
        }
        if (pc + 1 == end) {
            if (!(w == RET or (w >> 26) == 5)) return error.MissingTerminator;
        }
    }
    return .{ .frame_bytes = frame, .backedges = edges };
}

// Decode the integer instruction classes emitted by the two SFI backends.
// Immediate bits can equal 18 or 29 even when neither register is used.
fn auditSfiWord(w: u32) !void {
    const rd: u5 = @truncate(w);
    const rn: u5 = @truncate(w >> 5);
    const rt2: u5 = @truncate(w >> 10);
    const rm: u5 = @truncate(w >> 16);
    const check = struct {
        fn reg(r: u5) !void {
            if (r == 18 or r == 29) return error.ReservedSfiRegister;
        }
    }.reg;

    switch (@as(u4, @truncate(w >> 25))) {
        8, 9 => {
            try check(rd);
            // ADR/ADRP and move-wide use immediates instead of Rn.
            if (w & 0x1f00_0000 != 0x1000_0000 and w & 0x1f80_0000 != 0x1280_0000) try check(rn);
            if (w & 0x1f80_0000 == 0x1380_0000) try check(rm); // EXTR
        },
        10, 11 => {
            if (w & 0x7e00_0000 == 0x3400_0000 or w & 0x7e00_0000 == 0x3600_0000) {
                try check(rd); // CBZ/CBNZ, TBZ/TBNZ
            } else if (w & 0xfe00_0000 == 0xd600_0000) {
                try check(rn); // BR, BLR, RET
            } else if (w & 0xffc0_0000 == 0xd500_0000) {
                try check(rd); // system Rt, including XZR for hints
            } else if (w & 0x7c00_0000 != 0x1400_0000 and
                w & 0xff00_0000 != 0x5400_0000 and
                w & 0xff00_0000 != 0xd400_0000)
            {
                return error.UnknownSfiInstruction;
            }
        },
        4, 6, 12, 14 => {
            try check(rd);
            if (w & 0x3b00_0000 == 0x1800_0000) return; // literal
            try check(rn);
            if (w & 0x3a00_0000 == 0x2800_0000) {
                try check(rt2);
            } else if (w & 0x3b20_0000 == 0x3820_0000) {
                try check(rm);
            } else if (w & 0x3f00_0000 == 0x0800_0000) {
                try check(rm); // exclusive status
                try check(rt2);
            }
        },
        5, 13 => {
            try check(rd);
            try check(rn);
            // One-source opcodes and conditional compare immediates omit Rm.
            if (w & 0x5fe0_0000 != 0x5ac0_0000 and w & 0x1fe0_0800 != 0x1a40_0800) try check(rm);
            if (w & 0x1f00_0000 == 0x1b00_0000) try check(rt2); // multiply-add Ra
        },
        else => return error.UnknownSfiInstruction,
    }
}

test "backend strict SFI never reads or writes x18 or x29 under pressure" {
    const gpa = testing.allocator;
    var mod: Module = .{};
    defer mod.deinit(gpa);
    var b = try @import("fixture.zig").builder("fold", &.{ .u64, .u64 });
    defer b.deinit();
    const header = try b.createBlock();
    const body = try b.createBlock();
    const done = try b.createBlock();
    const n = try b.param(0);
    const seed = try b.param(1);
    var lanes: [6]ssa.ValueId = undefined;
    for (0..lanes.len) |k| try b.writeVar(@intCast(k), 0, try b.bitXor(seed, try b.constU64(k * 0x1111)));
    try b.writeVar(lanes.len, 0, try b.constU64(0));
    try b.jump(header);
    b.switchToBlock(header);
    for (&lanes, 0..) |*lane, k| lane.* = try b.readVar(@intCast(k), header);
    const i = try b.readVar(lanes.len, header);
    try b.branch(try b.cmp(.cmp_ult, i, n), body, done);
    b.switchToBlock(body);
    try b.sealBlock(body);
    var mixed = lanes;
    for (&mixed, 0..) |*lane, k| {
        const rhs = try b.bitXor(mixed[(k + 1) % mixed.len], if (k < 2) i else mixed[k - 2]);
        lane.* = try b.mul(try b.bitXor(lane.*, try b.lsr(rhs, try b.constU64(3))), try b.constU64(17));
        try b.writeVar(@intCast(k), body, lane.*);
    }
    try b.writeVar(lanes.len, body, try b.add(i, try b.constU64(1)));
    try b.jump(header);
    try b.sealBlock(header);
    b.switchToBlock(done);
    try b.sealBlock(done);
    var result = lanes[0];
    for (lanes[1..]) |lane| result = try b.bitXor(result, lane);
    try b.ret(result);
    _ = try mod.addFunction(gpa, try b.finish());
    try ssa.validateModule(gpa, &mod);
    _ = try opt.optimizeModule(gpa, &mod);
    try ssa.validateModule(gpa, &mod);

    var counts: [2]usize = undefined;
    for ([_]aarch64.CodegenMode{ .sfi_aarch64_v1, .sc_sfi_guard4g }, &counts) |mode, *count| {
        var compiled = try aarch64.compileModule(gpa, &mod, mode, .native());
        defer compiled.deinit(gpa);
        count.* = compiled.words.items.len;
        try testing.expect(count.* > 0);
        for (compiled.words.items, 0..) |word, index| {
            auditSfiWord(word) catch |err| {
                std.debug.print("{t} word {d}: 0x{x:0>8}\n", .{ mode, index, word });
                return err;
            };
        }
    }
}

const std = @import("std");
const testing = std.testing;
const workspace = @import("../sema/workspace/mod.zig");
const resolve = @import("../sema/resolve/mod.zig");
const typeck = @import("../sema/typeck.zig");
const lower = @import("../sema/lower.zig");
const opt = @import("../ir/opt.zig");
const aarch64 = @import("../codegen/aarch64.zig");

// ============================================================================
// Test 5: Real Rust -> `--sfi` Verified `SfiAArch64_v1` Machine Code
// ============================================================================

test "e2e 5: real Rust --sfi emits BTI c + [x26, wN, uxtw] + x27 fuel guard and refuses syscall" {
    const gpa = testing.allocator;

    // 5a: Valid sandboxed SFI loop reading/writing via `[x26, wN, uxtw]` with `x27` fuel guard.
    {
        const sfi_src =
            \\#![no_core]
            \\pub fn sfi_xor_loop(n: u64, key: u64) -> u64 {
            \\    let mut i: u64 = 0;
            \\    let mut acc: u64 = 0;
            \\    while i < n {
            \\        let b = sfi_load8(i);
            \\        let x = b ^ key;
            \\        sfi_store8(i, x);
            \\        let w = sfi_load64(i);
            \\        sfi_store64(i, w);
            \\        acc += x;
            \\        i += 1;
            \\    }
            \\    acc
            \\}
        ;

        var ws = try workspace.Workspace.loadFromSource(gpa, "sfi_demo", sfi_src);
        defer ws.deinit(gpa);
        var res = try resolve.resolveWorkspace(gpa, &ws);
        defer res.deinit(gpa);
        var tctx = try typeck.checkWorkspace(gpa, &ws, &res);
        defer tctx.deinit(gpa);

        var lowered = try lower.lowerWorkspace(gpa, &ws, &res, &tctx, .{ .mode = .sfi });
        defer lowered.deinit(gpa);

        try opt.validateModule(gpa, &lowered.module);
        _ = try opt.optimizeModule(gpa, &lowered.module);
        try opt.validateModule(gpa, &lowered.module);

        var compiled = try aarch64.compileModule(gpa, &lowered.module, .sfi_aarch64_v1);
        defer compiled.deinit(gpa);

        // Must begin with `BTI c`.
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

    // 5b: Raw syscall in Rust source must be refused loudly in `--sfi` mode.
    {
        const bad_sfi_src =
            \\#![no_core]
            \\pub fn escape() -> u64 {
            \\    blaze_syscall(1, 0)
            \\}
        ;
        var ws = try workspace.Workspace.loadFromSource(gpa, "sfi_bad", bad_sfi_src);
        defer ws.deinit(gpa);
        var res = try resolve.resolveWorkspace(gpa, &ws);
        defer res.deinit(gpa);
        var tctx = try typeck.checkWorkspace(gpa, &ws, &res);
        defer tctx.deinit(gpa);
        var lowered = try lower.lowerWorkspace(gpa, &ws, &res, &tctx, .{ .mode = .sfi });
        defer lowered.deinit(gpa);
        try opt.validateModule(gpa, &lowered.module);
        try testing.expectError(error.SyscallForbiddenInSfi, aarch64.compileModule(gpa, &lowered.module, .sfi_aarch64_v1));
    }
}

// ============================================================================
// Test 8: Cross-Stack `blaze --sfi` -> `standard-compute` `sc-sfi-verify` (`GuardPage4GiB`)
// ============================================================================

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
                } else {
                    if ((saved and off < 8) or isReserved(rd)) return error.StackOutOfBounds;
                }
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
            } else {
                if (isReserved(rd)) return error.ReservedRegisterRead;
            }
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
                        break :blk (!saved or at(words, et) == RESTORE) and isAdjust(at(words, a), frame) and at(words, a + 1) == RET;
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

test "e2e 8: cross-stack blaze --sfi emits sc-sfi-verify GuardPage4GiB verified ARM64 machine code" {
    const gpa = testing.allocator;

    const sfi_src =
        \\#![no_core]
        \\pub fn sfi_guard4g_xor(n: u64, key: u64) -> u64 {
        \\    let mut i: u64 = 0;
        \\    let mut acc: u64 = 0;
        \\    while i < n {
        \\        let b = sfi_load8(i);
        \\        let x = b ^ key;
        \\        sfi_store8(i, x);
        \\        let w = sfi_load64(i);
        \\        sfi_store64(i, w);
        \\        acc += x;
        \\        i += 1;
        \\    }
        \\    acc
        \\}
    ;

    var ws = try workspace.Workspace.loadFromSource(gpa, "sfi_guard4g", sfi_src);
    defer ws.deinit(gpa);
    var res = try resolve.resolveWorkspace(gpa, &ws);
    defer res.deinit(gpa);
    var tctx = try typeck.checkWorkspace(gpa, &ws, &res);
    defer tctx.deinit(gpa);

    var lowered = try lower.lowerWorkspace(gpa, &ws, &res, &tctx, .{ .mode = .sfi });
    defer lowered.deinit(gpa);
    try opt.validateModule(gpa, &lowered.module);
    _ = try opt.optimizeModule(gpa, &lowered.module);
    try opt.validateModule(gpa, &lowered.module);

    var compiled = try aarch64.compileModule(gpa, &lowered.module, .sc_sfi_guard4g);
    defer compiled.deinit(gpa);

    const verified = try verifyScSfiGuard4gWords(compiled.words.items[0..compiled.code_words]);
    try testing.expect(verified.backedges >= 1);

    std.debug.print(
        "\n[E2E-8] sc-sfi-verify GuardPage4GiB PASS: words={d} frame_bytes={d} backedges={d}\n",
        .{ compiled.code_words, verified.frame_bytes, verified.backedges },
    );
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
            } else if (w & 0x7c00_0000 != 0x1400_0000 and w & 0xff00_0000 != 0x5400_0000 and w & 0xff00_0000 != 0xd400_0000) {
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

test "e2e 15: strict --sfi (IX-7 & SC-22) never reads or writes x18 or x29" {
    const gpa = testing.allocator;
    const src =
        \\#![no_std]
        \\fn mix(x: u64, y: u64) -> u64 { (x ^ (y >> 3)).wrapping_mul(17) }
        \\pub fn fold(n: u64, seed: u64) -> u64 {
        \\    let mut a = seed;
        \\    let mut b = seed ^ 0x1111;
        \\    let mut c = seed ^ 0x2222;
        \\    let mut d = seed ^ 0x3333;
        \\    let mut e = seed ^ 0x4444;
        \\    let mut f = seed ^ 0x5555;
        \\    let mut i = 0u64;
        \\    while i < n {
        \\        a = mix(a, b ^ i);
        \\        b = mix(b, c ^ i);
        \\        c = mix(c, d ^ a);
        \\        d = mix(d, e ^ b);
        \\        e = mix(e, f ^ c);
        \\        f = mix(f, a ^ d);
        \\        i += 1;
        \\    }
        \\    a ^ b ^ c ^ d ^ e ^ f
        \\}
    ;
    var ws = try workspace.Workspace.loadFromSource(gpa, "strict_sfi", src);
    defer ws.deinit(gpa);
    try testing.expectEqual(@as(u32, 0), ws.totalParseErrors());
    var res = try resolve.resolveWorkspace(gpa, &ws);
    defer res.deinit(gpa);
    var tctx = try typeck.checkWorkspace(gpa, &ws, &res);
    defer tctx.deinit(gpa);
    var lowered = try lower.lowerWorkspace(gpa, &ws, &res, &tctx, .{ .mode = .sfi });
    defer lowered.deinit(gpa);
    try opt.validateModule(gpa, &lowered.module);
    _ = try opt.optimizeModule(gpa, &lowered.module);
    try opt.validateModule(gpa, &lowered.module);

    var counts: [2]usize = undefined;
    for ([_]aarch64.CodegenMode{ .sfi_aarch64_v1, .sc_sfi_guard4g }, &counts) |mode, *count| {
        var compiled = try aarch64.compileModule(gpa, &lowered.module, mode);
        defer compiled.deinit(gpa);
        count.* = compiled.words.items.len;
        try testing.expect(count.* > 0);
        for (compiled.words.items, 0..) |word, i| {
            auditSfiWord(word) catch |err| {
                std.debug.print("{t} word {d}: 0x{x:0>8}\n", .{ mode, i, word });
                return err;
            };
        }
    }
    std.debug.print("\n[E2E-15] strict SFI x18/x29 audit PASS: IX-7={d} SC-22={d} words\n", .{ counts[0], counts[1] });
}

//! Per-function identity and the smaller set of facts observable by callers.
const std = @import("std");
const CpuFeatures = @import("../cpu_features.zig").CpuFeatures;
const ssa = @import("../ir/ssa/mod.zig");
const Blake3 = std.crypto.hash.Blake3;
pub const FnValId = [32]u8;
pub const CompiledKey = [32]u8;

pub const Flags = packed struct(u32) {
    is_pure: bool = false,
    is_leaf: bool = false,
    is_inline_candidate: bool = false,
    has_const_ret: bool = false,
    // The SSA parameter list carries no alias guarantees yet.
    noalias_arg_mask: u16 = 0,
    _pad: u12 = 0,
};

pub const FnSummary = extern struct {
    fn_valid: FnValId = @splat(0),
    inline_body_hash: [32]u8 = @splat(0),
    clobber_mask: u32 = 0,
    flags: Flags = .{},
    const_ret: u64 = 0,
};

comptime {
    std.debug.assert(@sizeOf(FnSummary) == 80);
}

fn finish(h: *Blake3) [32]u8 {
    var digest: [32]u8 = undefined;
    h.final(&digest);
    return digest;
}

fn put(h: *Blake3, bytes: []const u8) void {
    var len: [8]u8 = undefined;
    std.mem.writeInt(u64, &len, bytes.len, .little);
    h.update(&len);
    h.update(bytes);
}

/// Hash dense local SSA indices, never names, source locations, pointers,
/// capacities or struct padding. Bind only referenced module data.
pub fn summarize(m: *const ssa.Module, f: *const ssa.Function, words: []const u32) FnSummary {
    var h = Blake3.init(.{});
    h.update(&.{ @backingInt(f.ret_type), @backingInt(f.convention) });
    put(&h, std.mem.sliceAsBytes(f.param_types[0..f.param_count]));
    inline for (.{ .op, .ty, .lhs, .rhs, .aux }) |column|
        put(&h, std.mem.sliceAsBytes(f.insts.items(column)));
    put(&h, std.mem.sliceAsBytes(f.blocks.items));
    put(&h, std.mem.sliceAsBytes(f.block_preds.items));
    put(&h, std.mem.sliceAsBytes(f.phi_incomings.items));
    put(&h, std.mem.sliceAsBytes(f.call_args.items));

    var flags: Flags = .{ .is_pure = true, .is_leaf = true, .is_inline_candidate = f.insts.len <= 48 };
    var constant: ?u64 = null;
    var uniform = true;
    const ops = f.insts.items(.op);
    for (ops, f.insts.items(.lhs), f.insts.items(.rhs)) |op, lhs, rhs| {
        switch (op) {
            // Not a leaf either way: both follow a call.
            .call, .call_indirect, .syscall, .unwind, .caught => {
                flags.is_leaf = false;
                flags.is_pure = false;
            },
            .ret => {
                if (lhs >= ops.len or ops[lhs] != .const_u64) {
                    uniform = false;
                } else {
                    const value = f.constValueAt(lhs);
                    if (constant != null and constant.? != value) uniform = false;
                    constant = value;
                }
            },
            .extern_addr => put(&h, m.extern_syms.items[lhs]),
            .str_ptr => put(&h, m.rodata.items[lhs..][0..rhs]),
            .param, .block, .jump, .branch, .phi, .copy, .nop, .stack_alloc => {},
            else => if (!op.isPureValue()) {
                flags.is_pure = false;
            },
        }
    }
    const id = finish(&h);
    flags.has_const_ret = uniform and constant != null;
    return .{
        .fn_valid = id,
        .inline_body_hash = if (flags.is_inline_candidate) id else @splat(0),
        .clobber_mask = computeArm64ClobberMask(words),
        .flags = flags,
        .const_ret = if (flags.has_const_ret) constant.? else 0,
    };
}

/// Non-inlined bodies are private. Only publish the observable suffix.
pub fn summaryHash(s: FnSummary) [32]u8 {
    var h = Blake3.init(.{});
    h.update(std.mem.asBytes(&s)[@offsetOf(FnSummary, "inline_body_hash")..]);
    return finish(&h);
}

/// `cpu` is the feature set that the code was compiled with. The caller hands
/// the same value to the back end; nothing in store/ asks the machine.
pub fn compiledKey(fn_valid: FnValId, callee_summary_hashes: []const [32]u8, cpu: CpuFeatures, tier: u8, target_tag: []const u8) CompiledKey {
    var h = Blake3.init(.{});
    var mask: [8]u8 = undefined;
    std.mem.writeInt(u64, &mask, cpu.mask(), .little);
    h.update(&mask);
    h.update(&fn_valid);
    put(&h, std.mem.sliceAsBytes(callee_summary_hashes));
    h.update(&.{tier});
    h.update(target_tag);
    return finish(&h);
}

test "store.store_tests. compiledKey separates every CPU feature that changes code" {
    const id: FnValId = @splat(7);
    const key = compiledKey(id, &.{}, .{}, 1, "aarch64-macos");
    for (0..64) |bit_index| {
        const cpu: CpuFeatures = @bitCast(@as(u64, 1) << @intCast(bit_index));
        const same = std.meta.eql(key, compiledKey(id, &.{}, cpu, 1, "aarch64-macos"));
        // The upper half holds scheduling facts, which do not change code.
        try std.testing.expectEqual(bit_index >= 32, same);
    }
}

const abi_mask = (1 << 19) - 1;
fn bit(field: u32) u32 {
    return (@as(u32, 1) << @as(u5, @truncate(field))) & abi_mask;
}

/// Decode the integer destinations of Blaze's A64 emitter. Branch immediates,
/// store sources, vector register numbers and XZR/SP are not GPR writes.
pub fn computeArm64ClobberMask(words: []const u32) u32 {
    var mask: u32 = 0;
    var returns = false;
    for (words) |w| {
        returns = returns or w == 0xd65f03c0;
        const group: u4 = @truncate(w >> 25);
        switch (group) {
            8, 9, 5, 13 => { // Data processing, immediate or register.
                if (w & 0x1fe0_0000 != 0x1a40_0000) mask |= bit(w); // CCMP/CCMN
            },
            10, 11 => {
                if (w & 0xfc00_0000 == 0x9400_0000 or w & 0xffff_fc1f == 0xd63f_0000 or
                    w & 0xffe0_001f == 0xd400_0001) return abi_mask; // BL, BLR, SVC
                if (w & 0xfff0_0000 == 0xd530_0000) mask |= bit(w); // MRS
            },
            4, 6, 12, 14 => {
                const scalar = w & (1 << 26) == 0;
                const load = w & (1 << 22) != 0;
                switch ((w >> 28) & 3) {
                    0 => { // Exclusive/ordered atomics.
                        if (load and scalar) mask |= bit(w);
                        if (!load and scalar) mask |= bit(w >> 16);
                    },
                    1 => if (scalar and w >> 30 != 3) {
                        mask |= bit(w); // LDR literal
                    },
                    2 => {
                        if (load and scalar) mask |= bit(w) | bit(w >> 10);
                        if (w & (1 << 23) != 0) mask |= bit(w >> 5); // pair writeback
                    },
                    3 => {
                        const opc = (w >> 22) & 3;
                        if (scalar and opc != 0 and !(opc == 2 and w >> 30 == 3)) mask |= bit(w);
                        if (w & 0x0120_0400 == 0x0000_0400) mask |= bit(w >> 5); // pre/post-index
                    },
                    else => unreachable,
                }
            },
            7, 15 => {
                if (w & 0x7fbf_fc00 == 0x1e26_0000 or w & 0x7fbe_fc00 == 0x1e38_0000 or
                    w & 0xbfe0_fc00 == 0x0e00_3c00) mask |= bit(w); // FMOV, FCVTZ[SU], UMOV
            },
            0, 1, 2, 3 => return abi_mask, // unsupported extension
        }
    }
    // A caller takes its result from x0 and x1, even from a function that never writes one.
    return if (returns) mask else mask | 3;
}

test "store.store_tests. fn_summary private body edits preserve caller keys, inline edits and clobbers invalidate" {
    const a = std.testing.allocator;
    const m: ssa.Module = .{};
    var f: ssa.Function = .{ .name = "callee" };
    defer f.deinit(a);
    try f.insts.append(a, ssa.Inst.makeConst(.u64, 42));
    try f.insts.append(a, ssa.Inst.makeConst(.u64, 1));
    try f.insts.append(a, .{ .op = .ret, .ty = .void, .lhs = 0 });
    const small = summarize(&m, &f, &.{});
    try std.testing.expect(small.flags.has_const_ret and small.const_ret == 42);
    f.insts.items(.lhs)[1] = 2;
    const caller = @as(FnValId, @splat(7));
    const tag = "aarch64-macos";
    const first = compiledKey(caller, &.{summaryHash(small)}, .{}, 1, tag);
    try std.testing.expect(!std.meta.eql(first, compiledKey(caller, &.{summaryHash(summarize(&m, &f, &.{}))}, .{}, 1, tag)));

    while (f.insts.len <= 48) try f.insts.append(a, .{ .op = .nop, .ty = .void });
    const large = summarize(&m, &f, &.{});
    f.insts.items(.lhs)[1] = 3;
    const edited = summarize(&m, &f, &.{});
    try std.testing.expect(!std.meta.eql(large.fn_valid, edited.fn_valid));
    try std.testing.expectEqual(summaryHash(large), summaryHash(edited));
    const key = compiledKey(caller, &.{summaryHash(large)}, .{}, 1, tag);
    try std.testing.expectEqual(key, compiledKey(caller, &.{summaryHash(edited)}, .{}, 1, tag));
    var changed = edited;
    changed.clobber_mask = 2;
    try std.testing.expect(!std.meta.eql(key, compiledKey(caller, &.{summaryHash(changed)}, .{}, 1, tag)));
    try std.testing.expect(!std.meta.eql(key, compiledKey(caller, &.{summaryHash(edited)}, .{}, 0, tag)));
    try std.testing.expect(!std.meta.eql(key, compiledKey(caller, &.{summaryHash(edited)}, .{}, 1, "aarch64-linux")));
}

test "store.store_tests. fn_summary A64 destinations across ALU, loads, stores, FP, calls" {
    const enc = @import("aarch64/enc.zig");
    const words = [_]u32{
        enc.addReg(0, 9, 10), enc.subImm(1, 10, 1, false), enc.movReg(2, 9),
        enc.orrReg(3, 9, 10), enc.ldr64Imm(4, 9, 0),       enc.mulReg(5, 9, 10),
        0x9b0a2d26, // madd x6, x9, x10, x11
        enc.str64Imm(9, 10, 0),
        enc.cmpReg(9, 10),
        enc.cbnz(9, 3),
        enc.fmovGprToD(9, 10),
        enc.fmovDToGpr(7, 9),
        enc.ldp64(8, 18, 31, 0),
        enc.movReg(19, 0),
        0xd65f03c0,
    };
    try std.testing.expectEqual(@as(u32, 0x401ff), computeArm64ClobberMask(&words));
    try std.testing.expectEqual(@as(u32, abi_mask), computeArm64ClobberMask(&.{enc.bl(1)}));
    try std.testing.expectEqual(@as(u32, abi_mask), computeArm64ClobberMask(&.{enc.blr(9)}));
    try std.testing.expectEqual(3, computeArm64ClobberMask(&.{enc.brk(3)}));
    try std.testing.expectEqual(0, computeArm64ClobberMask(&.{0xd65f03c0}));
}

test "store.store_tests. fn_summary differing returns and effects never publish an unconditional pure constant" {
    const a = std.testing.allocator;
    var f: ssa.Function = .{ .name = "two_returns" };
    defer f.deinit(a);
    try f.insts.append(a, ssa.Inst.makeConst(.u64, 0));
    try f.insts.append(a, ssa.Inst.makeConst(.u64, 1 << 40));
    try f.insts.append(a, .{ .op = .ret, .ty = .void, .lhs = 0 });
    try f.insts.append(a, .{ .op = .ret, .ty = .void, .lhs = 1 });
    const result = summarize(&.{}, &f, &.{});
    try std.testing.expect(result.flags.is_pure and result.flags.is_leaf and !result.flags.has_const_ret);
    f.insts.items(.rhs)[1] = 0;
    try f.insts.append(a, .{ .op = .call, .ty = .void, .lhs = 0, .rhs = 0, .aux = 0 });
    const effect = summarize(&.{}, &f, &.{});
    try std.testing.expect(!effect.flags.is_pure and !effect.flags.is_leaf and effect.flags.has_const_ret);
    try std.testing.expectEqual(@as(u64, 0), effect.const_ret);
}

/// dep_valid must include transitive inputs and codegen settings. mono is the
/// stable signature digest, never a session-local type or function index.
pub fn depKey(dep_valid: FnValId, path: []const u8, mono: FnValId, target: []const u8, tier: u8) CompiledKey {
    var h = Blake3.init(.{});
    h.update("BZFN01");
    h.update(&dep_valid);
    put(&h, path);
    h.update(&mono);
    put(&h, target);
    h.update(&.{tier});
    return finish(&h);
}

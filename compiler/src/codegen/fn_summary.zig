//! Per-function identity and the smaller set of facts observable by callers.
//! On Arm, change a constant in a callee that stays out of line. Compare `native hits` before and after with
//! `BLAZE_TIMES=1 zig-out/bin/blaze build FILE --opt build -o OUT`. A `kept` line means emission never ran.
//! Check caller reuse and invalidation with `zig build test -Dfilter=fn_summary`.
const std = @import("std");
const dense = @import("../store/dense.zig");
const file_hash = @import("../store/file_hash.zig");
const CpuFeatures = @import("../cpu_features.zig").CpuFeatures;
const ssa = @import("../ir/ssa/mod.zig");
const put = file_hash.add;
const finish = file_hash.finish;
const Blake3 = std.crypto.hash.Blake3;
const meta = std.meta;
const testing = std.testing;
pub const FnValId = [32]u8;
pub const CompiledKey = [32]u8;

pub const Flags = packed struct(u16) {
    is_pure: bool = false,
    is_leaf: bool = false,
    is_inline_candidate: bool = false,
    has_const_ret: bool = false,
    readonly: bool = false,
    nounwind: bool = false,
    cold: bool = false,
    _pad: u9 = 0,
};

pub const FnSummary = extern struct {
    fn_valid: FnValId = @splat(0),
    param_noalias_mask: u32 = 0,
    // Count SSA slots, the unit the inliner budgets.
    inline_cost: u32 = 0,
    clobber_mask: u32 = 0,
    flags: Flags = .{},
    fp_clobber_mask: u16 = 0,
    const_ret: u64 = 0,

    pub fn inlineBodyHash(s: FnSummary) FnValId {
        return if (s.flags.is_inline_candidate) s.fn_valid else @splat(0);
    }
};

comptime {
    std.debug.assert(@sizeOf(FnSummary) == 56);
}

fn physicalAbi(h: *Blake3, f: *const ssa.Function) void {
    h.update(&.{ @backingInt(f.ret_type), @backingInt(f.convention) });
    put(h, dense.bytes(f.signature().params));
}

/// A direct call of an already optimized body uses only the physical
/// signature and register kills. Optimizer decisions live in the caller SSA.
pub fn callContract(f: *const ssa.Function, clobber_mask: u32, fp_clobber_mask: u16) [32]u8 {
    var h = Blake3.init(.{});
    h.update("BZCALL02");
    physicalAbi(&h, f);
    h.update(dense.one(&clobber_mask));
    h.update(dense.one(&fp_clobber_mask));
    return finish(&h);
}

/// Hash dense local SSA indices, never names, source locations, pointers,
/// capacities or struct padding. Bind only referenced module data.
pub fn summarize(m: *const ssa.Module, f: *const ssa.Function, words: []const u32) FnSummary {
    var h = Blake3.init(.{});
    h.update("BZSSA02");
    physicalAbi(&h, f);
    h.update(dense.one(&f.param_noalias_mask));
    h.update(dense.one(&f.attrs));
    h.update(&.{@intFromBool(f.machine != null)});
    if (f.machine) |machine| {
        put(&h, machine.code);
        h.update(dense.one(&machine.frame));
        h.update(dense.one(&machine.alignment));
        ssa.digest.add(&h, machine.fields);
        ssa.digest.add(&h, machine.cfi);
        for (machine.refs) |ref| {
            h.update(dense.one(&ref.at));
            h.update(&.{ @backingInt(meta.activeTag(ref.kind)), ref.register, @backingInt(ref.part) });
            switch (ref.kind) {
                .external => |id| put(&h, m.extern_syms.items[id]),
                .call, .function, .rodata, .global => |id| h.update(dense.one(&id)),
                .thread => |t| for ([_]u32{ t.number, t.offset }) |n| h.update(dense.one(&n)),
            }
        }
        return .{
            .fn_valid = finish(&h),
            .param_noalias_mask = f.param_noalias_mask,
            .flags = .{ .cold = f.attrs.cold },
            .inline_cost = std.math.maxInt(u32),
            .clobber_mask = abi_mask,
        };
    }
    inline for (.{ .op, .ty, .lhs, .rhs, .aux }) |column|
        put(&h, dense.bytes(f.insts.items(column)));
    put(&h, dense.bytes(f.blocks.items));
    put(&h, dense.bytes(f.block_preds.items));
    put(&h, dense.bytes(f.phi_incomings.items));
    put(&h, dense.bytes(f.call_args.items));

    const known = f.insts.len != 0;
    var flags: Flags = .{
        .is_pure = known,
        .is_leaf = known,
        .readonly = known,
        .nounwind = known,
        .cold = f.attrs.cold,
        .is_inline_candidate = known and f.attrs.inlining != .never and f.insts.len <= 48,
    };
    var constant: ?u64 = null;
    var uniform = true;
    const ops = f.insts.items(.op);
    for (ops, f.insts.items(.lhs), f.insts.items(.rhs)) |op, lhs, rhs| {
        switch (op) {
            // No callee facts are available here. This includes intrinsic
            // syscalls and the exception edges following a call.
            .call, .call_indirect, .syscall, .unwind, .caught => {
                flags.is_leaf = false;
                flags.is_pure = false;
                flags.readonly = false;
                flags.nounwind = false;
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
            .encoded, .vfma => flags.is_pure = false,
            .extern_addr => put(&h, m.extern_syms.items[lhs]),
            .str_ptr => put(&h, m.rodata.items[lhs..][0..rhs]),
            .param, .block, .jump, .branch, .phi, .copy, .nop, .stack_alloc, .argument_area => {},
            .load8,
            .load16,
            .load32,
            .load64,
            .load128,
            .sfi_load8,
            .sfi_load64,
            .memchr,
            .peek128,
            .trap,
            => flags.is_pure = false,
            .vector,
            .store8,
            .store16,
            .store32,
            .store64,
            .store128,
            .sfi_store8,
            .sfi_store64,
            .atomic_load,
            .atomic_store,
            .atomic_fence,
            .atomic_cas,
            .atomic_rmw_add,
            .atomic_rmw_sub,
            .atomic_rmw_xchg,
            .atomic_rmw_and,
            .atomic_rmw_or,
            .atomic_rmw_xor,
            => {
                flags.is_pure = false;
                flags.readonly = false;
            },
            inline else => |other| if (comptime !other.isPureValue())
                @compileError("classify effects of " ++ @tagName(other)),
        }
    }
    const id = finish(&h);
    flags.has_const_ret = uniform and constant != null;
    return .{
        .fn_valid = id,
        .param_noalias_mask = f.param_noalias_mask,
        .inline_cost = @intCast(f.insts.len),
        .clobber_mask = computeArm64ClobberMask(words),
        .flags = flags,
        .const_ret = if (flags.has_const_ret) constant.? else 0,
    };
}

/// Non-inlined bodies are private. Only publish the observable suffix.
pub fn summaryHash(s: FnSummary) [32]u8 {
    var h = Blake3.init(.{});
    h.update(&s.inlineBodyHash());
    h.update(dense.one(&s)[@offsetOf(FnSummary, "param_noalias_mask")..]);
    return finish(&h);
}

/// `cpu` is the feature set that the code was compiled with. The caller hands
/// the same value to the back end; nothing in store/ asks the machine.
pub fn compiledKey(
    fn_valid: FnValId,
    callee_summary_hashes: []const [32]u8,
    cpu: CpuFeatures,
    tier: u8,
    target_tag: []const u8,
) CompiledKey {
    var h = Blake3.init(.{});
    h.update("BZCOMPILE02");
    var mask: [8]u8 = undefined;
    std.mem.writeInt(u64, &mask, cpu.mask(), .little);
    h.update(&mask);
    h.update(&fn_valid);
    put(&h, dense.bytes(callee_summary_hashes));
    h.update(&.{tier});
    h.update(target_tag);
    return finish(&h);
}

test "store.store_tests. compiledKey separates every CPU feature that changes code" {
    const id: FnValId = @splat(7);
    const key = compiledKey(id, &.{}, .{}, 1, "aarch64-macos");
    for (0..64) |bit_index| {
        const cpu: CpuFeatures = @bitCast(@as(u64, 1) << @intCast(bit_index));
        const same = meta.eql(key, compiledKey(id, &.{}, cpu, 1, "aarch64-macos"));
        // The upper half holds scheduling facts, which do not change code.
        try testing.expectEqual(bit_index >= 32, same);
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
                if (w & 0xfc00_0000 == 0x9400_0000 or w & 0xffdf_fc1f == 0xd61f_0000 or
                    w & 0xffe0_001f == 0xd400_0001) return abi_mask; // BL, BR, BLR, SVC. A BR is a tail call.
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
    const a = testing.allocator;
    const m: ssa.Module = .{};
    var f: ssa.Function = .{ .name = "callee" };
    defer f.deinit(a);
    try f.insts.append(a, ssa.Inst.makeConst(.u64, 42));
    try f.insts.append(a, ssa.Inst.makeConst(.u64, 1));
    try f.insts.append(a, .{ .op = .ret, .ty = .void, .lhs = 0 });
    const small = summarize(&m, &f, &.{});
    try testing.expect(small.flags.has_const_ret and small.const_ret == 42);
    f.insts.items(.lhs)[1] = 2;
    const caller = @as(FnValId, @splat(7));
    const tag = "aarch64-macos";
    const first = compiledKey(caller, &.{summaryHash(small)}, .{}, 1, tag);
    try testing.expect(!meta.eql(first, compiledKey(caller, &.{summaryHash(summarize(&m, &f, &.{}))}, .{}, 1, tag)));

    while (f.insts.len <= 48) try f.insts.append(a, .{ .op = .nop, .ty = .void });
    const large = summarize(&m, &f, &.{});
    f.insts.items(.lhs)[1] = 3;
    const edited = summarize(&m, &f, &.{});
    try testing.expect(!meta.eql(large.fn_valid, edited.fn_valid));
    try testing.expectEqual(summaryHash(large), summaryHash(edited));
    const key = compiledKey(caller, &.{summaryHash(large)}, .{}, 1, tag);
    try testing.expectEqual(key, compiledKey(caller, &.{summaryHash(edited)}, .{}, 1, tag));
    var changed = edited;
    changed.clobber_mask = 2;
    try testing.expect(!meta.eql(key, compiledKey(caller, &.{summaryHash(changed)}, .{}, 1, tag)));
    var fp_changed = edited;
    fp_changed.fp_clobber_mask = 1 << 3;
    try testing.expect(!meta.eql(key, compiledKey(caller, &.{summaryHash(fp_changed)}, .{}, 1, tag)));
    try testing.expect(!meta.eql(key, compiledKey(caller, &.{summaryHash(edited)}, .{}, 0, tag)));
    try testing.expect(!meta.eql(key, compiledKey(caller, &.{summaryHash(edited)}, .{}, 1, "aarch64-linux")));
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
    try testing.expectEqual(@as(u32, 0x401ff), computeArm64ClobberMask(&words));
    try testing.expectEqual(@as(u32, abi_mask), computeArm64ClobberMask(&.{enc.bl(1)}));
    try testing.expectEqual(@as(u32, abi_mask), computeArm64ClobberMask(&.{enc.blr(9)}));
    try testing.expectEqual(3, computeArm64ClobberMask(&.{enc.brk(3)}));
    try testing.expectEqual(0, computeArm64ClobberMask(&.{0xd65f03c0}));
}

test "store.store_tests. fn_summary differing returns and effects never publish an unconditional pure constant" {
    const a = testing.allocator;
    var f: ssa.Function = .{ .name = "two_returns" };
    defer f.deinit(a);
    try f.insts.append(a, ssa.Inst.makeConst(.u64, 0));
    try f.insts.append(a, ssa.Inst.makeConst(.u64, 1 << 40));
    try f.insts.append(a, .{ .op = .ret, .ty = .void, .lhs = 0 });
    try f.insts.append(a, .{ .op = .ret, .ty = .void, .lhs = 1 });
    const result = summarize(&.{}, &f, &.{});
    try testing.expect(result.flags.is_pure and result.flags.is_leaf and !result.flags.has_const_ret);
    f.insts.items(.rhs)[1] = 0;
    try f.insts.append(a, .{ .op = .call, .ty = .void, .lhs = 0, .rhs = 0, .aux = 0 });
    const effect = summarize(&.{}, &f, &.{});
    try testing.expect(!effect.flags.is_pure and !effect.flags.is_leaf and effect.flags.has_const_ret);
    try testing.expectEqual(@as(u64, 0), effect.const_ret);
}

test "store.store_tests. fn_summary direct calls depend on physical ABI and clobbers only" {
    const t = testing;
    const a = t.allocator;
    var f: ssa.Function = .{ .name = "callee", .param_count = 32, .param_types = @splat(.ptr) };
    defer f.deinit(a);
    try f.insts.append(a, ssa.Inst.makeConst(.u64, 7));
    try f.insts.append(a, .{ .op = .ret, .ty = .void, .lhs = 0 });
    const first = summarize(&.{}, &f, &.{});
    const caller: FnValId = @splat(8);
    const contract = callContract(&f, 3, 0);
    const key = compiledKey(caller, &.{contract}, .{}, 1, "aarch64-macos");
    try t.expectEqual(first.fn_valid, first.inlineBodyHash());
    try t.expect(first.flags.is_pure and first.flags.readonly and first.flags.nounwind);
    try t.expectEqual(2, first.inline_cost);

    f.param_noalias_mask = 1 << 31;
    const exclusive = summarize(&.{}, &f, &.{});
    try t.expectEqual(f.param_noalias_mask, exclusive.param_noalias_mask);
    try t.expect(!meta.eql(first.fn_valid, exclusive.fn_valid));
    for ([_]ssa.Attributes{ .{ .cold = true }, .{ .inlining = .never }, .{ .noreturn_ = true } }) |attrs| {
        f.attrs = attrs;
        const changed = summarize(&.{}, &f, &.{});
        try t.expect(!meta.eql(exclusive.fn_valid, changed.fn_valid));
        try t.expectEqual(attrs.cold, changed.flags.cold);
        try t.expectEqual(contract, callContract(&f, 3, 0));
    }
    f.attrs = .{ .inlining = .never };
    try t.expectEqual(@as(FnValId, @splat(0)), summarize(&.{}, &f, &.{}).inlineBodyHash());
    f.attrs = .{};
    f.insts.items(.lhs)[0] = 9;
    while (f.insts.len <= 48) try f.insts.append(a, .{ .op = .nop, .ty = .void });
    const large = summarize(&.{}, &f, &.{});
    try t.expect(!large.flags.is_inline_candidate and large.const_ret == 9);
    try t.expectEqual(key, compiledKey(caller, &.{callContract(&f, 3, 0)}, .{}, 1, "aarch64-macos"));
    try t.expect(!meta.eql(key, compiledKey(caller, &.{callContract(&f, 7, 0)}, .{}, 1, "aarch64-macos")));
    try t.expect(!meta.eql(key, compiledKey(caller, &.{callContract(&f, 3, 1 << 3)}, .{}, 1, "aarch64-macos")));

    for (0..4) |change| {
        var changed = f;
        switch (change) {
            0 => changed.param_count -= 1,
            1 => changed.param_types[31] = .u64,
            2 => changed.ret_type = .f64,
            3 => changed.convention = .win64,
            else => unreachable,
        }
        try t.expect(!meta.eql(large.fn_valid, summarize(&.{}, &changed, &.{}).fn_valid));
        try t.expect(!meta.eql(contract, callContract(&changed, 3, 0)));
    }
}

test "store.store_tests. fn_summary effects are conservative for atomics, calls and opaque code" {
    const t = testing;
    const a = t.allocator;
    var f: ssa.Function = .{ .name = "effects" };
    defer f.deinit(a);
    const unknown = summarize(&.{}, &f, &.{}).flags;
    try t.expect(!unknown.is_leaf and !unknown.is_pure and !unknown.readonly and !unknown.nounwind);
    var machine: ssa.Machine = .{ .code = "a", .frame = 0, .refs = &.{} };
    f.machine = &machine;
    const native = summarize(&.{}, &f, &.{});
    try t.expectEqual(unknown, native.flags);
    machine.code = "b";
    const native_b = summarize(&.{}, &f, &.{});
    try t.expect(!meta.eql(native.fn_valid, native_b.fn_valid));
    machine.cfi = &.{.{ .start = 0, .end = 1, .cfa = &.{ 0x0c, 7, 8 } }};
    try t.expect(!meta.eql(native_b.fn_valid, summarize(&.{}, &f, &.{}).fn_valid));
    f.machine = null;
    try f.insts.append(a, .{ .op = .load32, .ty = .u32 });
    const load = summarize(&.{}, &f, &.{}).flags;
    try t.expect(load.is_leaf and load.readonly and load.nounwind and !load.is_pure);
    for ([_]ssa.Op{ .store64, .sfi_store8, .atomic_load, .atomic_cas, .atomic_fence }) |op| {
        f.insts.items(.op)[0] = op;
        const write = summarize(&.{}, &f, &.{}).flags;
        try t.expect(write.is_leaf and write.nounwind and !write.readonly and !write.is_pure);
    }
    for ([_]ssa.Op{ .call, .call_indirect, .syscall, .caught, .unwind }) |op| {
        f.insts.items(.op)[0] = op;
        const call = summarize(&.{}, &f, &.{}).flags;
        try t.expect(!call.is_leaf and !call.readonly and !call.nounwind and !call.is_pure);
    }
}

//! Fast Dominator-Scoped `aegraph` Optimizer (GVN / CSE / Constant Folding /
//! Algebraic Simplification / Strength Reduction / DCE / Small-Fn Inlining)
//! and Rattle-Style `O(n)` Linear SSA Validator.

const std = @import("std");
const l1 = @import("../l1_frontier.zig");

pub const DomInfo = @import("opt/dom.zig").DomInfo;
pub const computeDominators = @import("opt/dom.zig").computeDominators;
pub const ValidateError = @import("opt/validate.zig").ValidateError;
pub const validateFunc = @import("opt/validate.zig").validateFunc;
pub const validateModule = @import("opt/validate.zig").validateModule;
const ssa = @import("ssa/mod.zig");
pub const pruneUnreachableFunctions = @import("opt/prune.zig").pruneUnreachableFunctions;
pub const orderHotColdBlocks = @import("opt/dce_layout.zig").orderHotColdBlocks;
pub const inlineSmallFunctions = @import("opt/inliner.zig").inlineSmallFunctions;
pub const OptStats = @import("opt/driver.zig").OptStats;
pub const optimizeFunc = @import("opt/driver.zig").optimizeFunc;
pub const optimizeFuncDev = @import("opt/driver.zig").optimizeFuncDev;
pub const OptLevel = @import("opt/driver.zig").OptLevel;
pub const OptimizeOptions = @import("opt/driver.zig").OptimizeOptions;
pub const optimizeModule = @import("opt/driver.zig").optimizeModule;
pub const optimizeModuleWithOptions = @import("opt/driver.zig").optimizeModuleWithOptions;

test {
    std.testing.refAllDecls(l1);
    _ = @import("opt/tests.zig");
}

test "closed graph compaction preserves root and canonical metadata positions" {
    const a = std.testing.allocator;
    var module: ssa.Module = .{};
    defer module.deinit(a);
    for (0..5) |i| {
        var b = try ssa.SsaBuilder.init(a, "instance", &.{}, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        if (i == 4) {
            const left = try b.call(1, .u64, &.{});
            const right = try b.call(2, .u64, &.{});
            try b.ret(try b.add(left, right));
        } else try b.ret(try b.constU64(21));
        var f = try b.finish();
        errdefer f.deinit(a);
        _ = try module.addFunction(a, f);
    }
    const map = try pruneUnreachableFunctions(a, &module, &.{ 3, 4 });
    defer a.free(map);
    try std.testing.expectEqualSlices(ssa.FnId, &.{ ssa.NONE, 0, ssa.NONE, 1, 2 }, map);
    const caller = &module.functions.items[2];
    for (caller.insts.items(.op), caller.insts.items(.aux)) |op, target| {
        if (op == .call) try std.testing.expectEqual(0, target);
    }
}

/// Check a u32 -> u32 entry at index zero. A path can become interpretable
/// after inlining or promotion even if lowering used memory or opaque calls.
pub fn comparePasses(a: std.mem.Allocator, module: *ssa.Module, level: OptLevel, input: u32, expected: u32, mismatch: *Mismatch) !OptStats {
    const check: Comparison = .{ .module = module, .input = input, .expected = expected, .mismatch = mismatch };
    try Comparison.after(&check, "lowering");
    return optimizeModuleWithOptions(a, module, .{ .level = level, .jobs = 1, .probe = .{ .observer = .{ .context = &check, .visit = Comparison.after } } });
}

pub const Mismatch = struct { pass: []const u8 = "", actual: u32 = 0 };

const Comparison = struct {
    module: *const ssa.Module,
    input: u32,
    expected: u32,
    mismatch: *Mismatch,

    fn after(context: *const anyopaque, name: []const u8) error{PassMismatch}!void {
        const self: *const Comparison = @ptrCast(@alignCast(context));
        std.debug.assert(self.module.functions.items.len > 0);
        var fuel: u32 = 4096;
        const result = self.run(0, &.{self.input}, &fuel, 0) orelse return;
        const checksum: u32 = @truncate(result);
        if (checksum == self.expected) return;
        self.mismatch.* = .{ .pass = name, .actual = checksum };
        return error.PassMismatch;
    }

    // The instruction budget is shared by every call and loop iteration.
    fn run(self: Comparison, id: u32, args: []const u64, fuel: *u32, depth: u8) ?u64 {
        if (depth == 8 or id >= self.module.functions.items.len) return null;
        const f = &self.module.functions.items[id];
        var values: [512]u64 = undefined;
        var incoming: [512]u64 = undefined;
        if (f.insts.len > values.len or f.blocks.items.len == 0) return null;
        var previous: u32 = ssa.NONE;
        var current: u32 = 0;
        while (fuel.* > 0) {
            const block = f.blocks.items[current];
            const start = block.inst_start;
            const count = block.inst_end - start;
            if (count == 0 or count > fuel.*) return null;
            fuel.* -= count;
            // Read all incoming edges before overwriting any loop-carried value.
            for (start..block.inst_end) |i| {
                if (f.insts.items(.op)[i] != .phi) continue;
                for (f.phiArgsOf(i)) |edge| {
                    if (edge.block != previous) continue;
                    incoming[i] = values[edge.value];
                    break;
                } else return null;
            }
            previous = current;
            for (start..block.inst_end) |i| {
                const v = f.insts.get(i);
                if (v.op == .block or v.op == .nop) continue;
                if (v.op == .ret) return if (v.lhs == ssa.NONE) null else values[v.lhs];
                if (v.op == .jump or v.op == .branch) {
                    current = if (v.op == .branch and values[v.lhs] != 0) v.rhs else v.aux;
                    break;
                }
                if (v.op == .call) {
                    const ids = f.callArgsOf(i);
                    var params: [16]u64 = undefined;
                    if (ids.len > params.len) return null;
                    for (ids, 0..) |arg, k| params[k] = values[arg];
                    values[i] = self.run(v.aux, params[0..ids.len], fuel, depth + 1) orelse return null;
                } else if (v.op == .phi) {
                    values[i] = incoming[i];
                } else values[i] = scalar(v, values[0..f.insts.len], args) orelse return null;
            } else return null;
        }
        return null;
    }

    fn scalar(v: ssa.Inst, values: []const u64, args: []const u64) ?u64 {
        // SSA integer arithmetic is word-sized. Lowering emits the masks.
        return switch (v.op) {
            .param => if (v.aux < args.len) args[v.aux] else null,
            .const_u64 => v.constVal(),
            .copy, .reinterpret => values[v.lhs],
            .select => values[if (values[v.lhs] != 0) v.rhs else v.aux],
            .add,
            .sub,
            .mul,
            .umulh,
            .smulh,
            .adds_c,
            .subs_b,
            .bit_and,
            .bit_or,
            .bit_xor,
            .shl,
            .lsr,
            .asr,
            .cmp_eq,
            .cmp_ne,
            .cmp_lt,
            .cmp_le,
            .cmp_ult,
            .cmp_ule,
            .udiv,
            .urem,
            .sdiv,
            => @import("opt/const_fold.zig").foldBinop(v.op, values[v.lhs], values[v.rhs]),
            .block, .nop, .phi, .call, .jump, .branch, .ret => unreachable,
            .str_ptr,
            .stack_alloc,
            .load8,
            .load16,
            .load32,
            .load64,
            .store8,
            .store16,
            .store32,
            .store64,
            .gep,
            .syscall,
            .memchr,
            .sfi_load8,
            .sfi_store8,
            .sfi_load64,
            .sfi_store64,
            .fn_ptr,
            .call_indirect,
            .global_addr,
            .fadd,
            .fsub,
            .fmul,
            .fdiv,
            .fcmp_eq,
            .fcmp_ne,
            .fcmp_lt,
            .fcmp_le,
            .fneg,
            .fsqrt,
            .u64_to_f64,
            .i64_to_f64,
            .f64_to_u64,
            .f64_to_i64,
            .extern_addr,
            .atomic_load,
            .atomic_store,
            .atomic_rmw_add,
            .atomic_rmw_sub,
            .atomic_rmw_xchg,
            .atomic_rmw_and,
            .atomic_rmw_or,
            .atomic_rmw_xor,
            .atomic_cas,
            .atomic_fence,
            .float_resize,
            .argument_area,
            .trap,
            .thread_addr,
            .unwind,
            .caught,
            .vector,
            .v128,
            => null,
        };
    }
};

test "compare passes follows a call before inlining and observes the same sum after" {
    const a = std.testing.allocator;
    var module: ssa.Module = .{};
    defer module.deinit(a);
    for (0..2) |id| {
        var b = try ssa.SsaBuilder.init(a, "word", &.{.u32}, .u32);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const x = try b.param(0);
        try b.ret(if (id == 0) try b.call(1, .u32, &.{x}) else try b.binop(.add, .u32, x, try b.constTyped(.u32, 7)));
        var f = try b.finish();
        errdefer f.deinit(a);
        _ = try module.addFunction(a, f);
    }
    var mismatch: Mismatch = .{};
    const check: Comparison = .{ .module = &module, .input = 35, .expected = 42, .mismatch = &mismatch };
    var fuel: u32 = 1;
    try std.testing.expect(check.run(0, &.{check.input}, &fuel, 0) == null);
    fuel = 128;
    try std.testing.expectEqual(@as(?u64, 42), check.run(0, &.{check.input}, &fuel, 0));
    try std.testing.expectError(error.PassMismatch, comparePasses(a, &module, .release, check.input, 43, &mismatch));
    try std.testing.expectEqualStrings("lowering", mismatch.pass);
    _ = try comparePasses(a, &module, .release, check.input, check.expected, &mismatch);
    try std.testing.expectEqual(@as(?u64, 42), check.run(0, &.{check.input}, &fuel, 0));
}

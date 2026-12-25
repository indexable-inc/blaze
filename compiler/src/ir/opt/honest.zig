//! A pass that says it changed nothing must have left the function as it was. Its caller goes on with what it knew of
//! the function before, and runs no later round, so a silent change makes wrong code or slow code and nothing fails.
//! Debug builds and tests compare the function before and after each pass that says so. Tests also ask after each pass
//! whether the function is one, so a pass that breaks it is named, and not whichever later one falls over it.
const std = @import("std");
const builtin = @import("builtin");
const ssa = @import("../ssa/mod.zig");
const F = ssa.Function;
const mem = std.mem;

const checks = builtin.mode == .debug or builtin.is_test;

/// The function before a pass.
pub const Before = struct {
    digest: if (checks) u64 else void,

    pub fn of(f: *const F) Before {
        return .{ .digest = if (checks) digest(f) else {} };
    }

    pub fn check(b: Before, f: *const F, pass: []const u8, changed: bool) error{ SilentChange, BrokenFunction }!void {
        if (builtin.is_test and changed) ssa.validateFunc(std.heap.smp_allocator, f, null) catch |err| {
            std.debug.print("the pass {s} broke `{s}`: {t}\n", .{ pass, f.name, err });
            return error.BrokenFunction;
        };
        if (!checks or changed or b.digest == digest(f)) return;
        std.debug.print("the pass {s} changed `{s}` and says that it did not\n", .{ pass, f.name });
        return error.SilentChange;
    }
};

/// Of what the instructions and blocks say. What no instruction reaches in the side tables is not part of it.
fn digest(f: *const F) u64 {
    var h: std.hash.Wyhash = .init(0);
    inline for (.{ .op, .ty, .lhs, .rhs, .aux }) |column| h.update(mem.sliceAsBytes(f.insts.items(column)));
    for (f.insts.items(.op), 0..) |op, i| switch (op.operands()) {
        .arguments, .indirect => h.update(mem.sliceAsBytes(f.callArgsOf(i))),
        else => if (op == .phi) h.update(mem.sliceAsBytes(f.phiArgsOf(i))),
    };
    for (f.blocks.items, 0..) |b, i| {
        h.update(mem.asBytes(&[_]u32{ b.inst_start, b.inst_end, b.preds_len }));
        h.update(mem.sliceAsBytes(f.predsOf(@intCast(i))));
    }
    h.update(mem.asBytes(&f.param_noalias_mask));
    return h.final();
}

test "a pass that hides a change is found, whether it is in an instruction, a phi or the edges" {
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var b = try ssa.SsaBuilder.init(a, "f", &.{ .u64, .u64 }, .u64);
    const entry = try b.createBlock();
    const other = try b.createBlock();
    const exit = try b.createBlock();
    b.switchToBlock(entry);
    const x = try b.param(0);
    const y = try b.param(1);
    try b.writeVar(0, entry, x);
    try b.branch(x, other, exit);
    b.switchToBlock(other);
    try b.writeVar(0, other, y);
    try b.jump(exit);
    b.switchToBlock(exit);
    try b.ret(try b.readVar(0, exit));
    const f = try b.finish();
    const before: Before = .of(&f);
    try before.check(&f, "none", false);
    for (0..3) |what| {
        var g = try f.clone(a);
        switch (what) {
            0 => g.insts.items(.aux)[1] = 1,
            1 => mem.swap(ssa.ValueId, &g.phi_incomings.items[0].value, &g.phi_incomings.items[1].value),
            else => g.blocks.items[exit].preds_len -= 1,
        }
        // An edge that is missing on one side makes it no function at all.
        if (what == 2) {
            try t.expectError(error.BrokenFunction, before.check(&g, "honest", true));
        } else {
            try before.check(&g, "honest", true);
        }
        try t.expect(before.digest != digest(&g));
    }
}

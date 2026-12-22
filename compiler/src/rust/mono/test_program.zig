//! The program of a crate's tests.
const std = @import("std");
const ssa = @import("../../ir/ssa/mod.zig");
const work = @import("../../fast/work_pool.zig");

/// Fills `self.out` with the tests of `root` and an entry that calls them.
pub fn build(self: anytype, root: anytype, workers: ?*work.WorkPool) !void {
    const has = @import("../items/data.zig").hasAttribute;
    const T = @import("../types/ty.zig").Term;
    var entries: std.ArrayList(ssa.FnId) = .empty;
    for (root.builtins.tests.items) |case| {
        if (case.kind != .unit) return error.GapCustomTest;
        const d = root.owners.get(case.place) orelse return error.MissingTestDefinition;
        self.out.at = d;
        if (self.q.kind(d) != .fn_ or (try self.q.generics(d)).count() != 0) return error.InvalidTest;
        if (has(self.q, d, "should_panic")) return error.GapExpectedPanic;
        const signature = try self.q.signature(d);
        const sig = self.ts.get(signature.sig).sig;
        const params = self.ts.items(sig.tys);
        if (signature.is_async or sig.flags.is_unsafe or sig.flags.variadic or sig.abi != .empty or params.len != 1 or params[0].term() != T.unit) return error.GapTestSignature;
        const key = try self.ts.make(.{ .fn_def = .{ .def = d, .args = T.no_args } });
        try self.demand(key, 1);
        if (!has(self.q, d, "ignore")) try entries.append(self.a, self.ids.get(key).?.id);
    }
    if (self.jobs.items.len == 0) return error.NoTestRoots;
    try self.finish(workers);
    var b = try ssa.SsaBuilder.init(self.a, "", &.{ .u64, .u64 }, .u64);
    defer b.deinit();
    b.switchToBlock(try b.createBlock());
    try self.sections.enter(self, &b, try b.param(0), try b.param(1));
    for (entries.items) |id| _ = try b.call(id, .void, &.{});
    try b.ret(try b.constU64(0));
    self.out.entry = try self.out.module.addFunction(self.a, try b.finish());
}

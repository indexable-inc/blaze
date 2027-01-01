//! Partial evaluation of direct calls left after the first inlining round.
const std = @import("std");
const ssa = @import("../ssa/mod.zig");

pub const max_clones = 16;
pub const Key = struct {
    target: u32,
    mask: u32,
    values: [ssa.MAX_PARAMS]u64 = @splat(0),

    fn matches(self: *const Key, caller: *const ssa.Function, args: []const u32) bool {
        var bits = self.mask;
        while (bits != 0) : (bits &= bits - 1) {
            const p = @ctz(bits);
            if (self.values[p] != caller.constValueAt(args[p])) return false;
        }
        return true;
    }
};

// Only bind a complete condition. The depth limit bounds work even on shared DAGs.
fn bindings(f: *const ssa.Function, caller: *const ssa.Function, args: []const u32, id: ssa.ValueId, depth: u8) ?u32 {
    const v = f.insts.get(id);
    if (!v.ty.isInt() or v.ty == .u16) return null;
    switch (v.op) {
        .const_u64 => return 0,
        .param => {
            if (v.aux >= args.len) return null;
            const arg = caller.insts.get(args[v.aux]);
            if (arg.op != .const_u64 or arg.ty != v.ty) return null;
            return @as(u32, 1) << @intCast(v.aux);
        },
        .bit_and, .bit_or, .bit_xor, .cmp_eq, .cmp_ne, .cmp_lt, .cmp_le, .cmp_ult, .cmp_ule => {
            if (depth == 0) return null;
            const left = bindings(f, caller, args, v.lhs, depth - 1) orelse return null;
            const right = bindings(f, caller, args, v.rhs, depth - 1) orelse return null;
            return left | right;
        },
        else => return null,
    }
}

pub const Variants = struct {
    first: usize,
    keys: [max_clones]Key = undefined,
    count: usize = 0,

    /// Whether `(id, i, target)` produces a non-empty constant specialization binding mask.
    pub fn qualifies(module: *const ssa.Module, id: usize, i: usize, target: u32) bool {
        return computeMask(module, id, i, target) != 0;
    }

    fn computeMask(module: *const ssa.Module, id: usize, i: usize, target: u32) u32 {
        const f = &module.functions.items[target];
        if (f.param_count == 0 or f.insts.len > 128 or f.blocks.items.len < 2 or f.blocks.items.len > 16) return 0;
        const caller = &module.functions.items[id];
        // A cold edge must not spend a limited clone slot before a hot site.
        if (f.attrs.cold or caller.attrs.cold) return 0;
        const args = caller.physicalArgs(i);
        for (args) |arg| {
            if (caller.insts.items(.op)[arg] == .const_u64) break;
        } else return 0;
        var mask: u32 = 0;
        for (f.blocks.items) |block| {
            const term = f.insts.get(block.inst_end - 1);
            if (term.op == .branch) mask |= bindings(f, caller, args, term.lhs, 2) orelse continue;
        }
        return mask;
    }

    /// Redirects `(id, i, target)` only if it matches an already-seeded key; returns false if it would
    /// create a new clone or does not qualify.
    pub fn redirectSeeded(
        self: *const Variants,
        module: *ssa.Module,
        id: usize,
        i: usize,
        target: u32,
    ) enum { none, matched, would_create } {
        const mask = computeMask(module, id, i, target);
        if (mask == 0) return .none;
        const caller = &module.functions.items[id];
        const args = caller.physicalArgs(i);
        const targets = caller.insts.items(.aux);
        var variants: usize = 0;
        for (self.keys[0..self.count], 0..) |*prior, j| {
            if (prior.target != target) continue;
            variants += 1;
            if (prior.mask == mask and prior.matches(caller, args)) {
                targets[i] = @intCast(self.first + j);
                return .matched;
            }
        }
        if (variants >= 2 or self.count == max_clones) return .none;
        return .would_create;
    }

    /// Materializes a clone body directly from a previously recorded `Key`.
    pub fn instantiate(a: std.mem.Allocator, f: *const ssa.Function, key: *const Key) !ssa.Function {
        var clone = try f.clone(a);
        clone.profile_count = 0;
        clone.profile_cold = false;
        errdefer clone.deinit(a);
        for (clone.insts.items(.op), clone.insts.items(.aux), 0..) |kind, param, j| {
            if (kind == .param and key.mask & (@as(u32, 1) << @intCast(param)) != 0) {
                clone.insts.set(j, ssa.Inst.makeConst(clone.param_types[param], key.values[param]));
            }
        }
        return clone;
    }

    pub const RedirectResult = union(enum) {
        none,
        redirected: struct { clone_idx: u8, created: bool },
        blocked: u8,
    };

    pub fn redirect(
        self: *Variants,
        a: std.mem.Allocator,
        module: *ssa.Module,
        id: usize,
        i: usize,
        target: u32,
    ) !RedirectResult {
        const mask = computeMask(module, id, i, target);
        if (mask == 0) return .none;
        const f = &module.functions.items[target];
        const caller = &module.functions.items[id];
        const args = caller.physicalArgs(i);
        const targets = caller.insts.items(.aux);
        var variants: usize = 0;
        var second_variant_idx: u8 = 0;
        for (self.keys[0..self.count], 0..) |*prior, j| {
            if (prior.target != target) continue;
            variants += 1;
            if (variants == 2) second_variant_idx = @intCast(j);
            if (prior.mask == mask and prior.matches(caller, args)) {
                targets[i] = @intCast(self.first + j);
                return .{ .redirected = .{ .clone_idx = @intCast(j), .created = false } };
            }
        }
        if (variants >= 2) return .{ .blocked = second_variant_idx };
        if (self.count == max_clones) return .{ .blocked = max_clones - 1 };
        const clone_idx: u8 = @intCast(self.count);
        const key = &self.keys[self.count];
        key.* = .{ .target = target, .mask = mask };
        var clone = try f.clone(a);
        // The profile measured all calls to the generic body, not this variant.
        clone.profile_count = 0;
        clone.profile_cold = false;
        errdefer clone.deinit(a);
        for (clone.insts.items(.op), clone.insts.items(.aux), 0..) |kind, param, j| {
            if (kind == .param and mask & (@as(u32, 1) << @intCast(param)) != 0) {
                key.values[param] = caller.constValueAt(args[param]);
                clone.insts.set(j, ssa.Inst.makeConst(clone.param_types[param], key.values[param]));
            }
        }
        targets[i] = try module.addFunction(a, clone);
        self.count += 1;
        return .{ .redirected = .{ .clone_idx = clone_idx, .created = true } };
    }
};

test "native samples reserve specialization slots for hot callers and callees" {
    const t = std.testing;
    for ([_]bool{ false, true }) |competing| {
        var arena = std.heap.ArenaAllocator.init(t.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        var m: ssa.Module = .{};
        const names = [_][]const u8{ "common", "rare", "cleanup", "loop" };
        for (names[0..2]) |name| {
            var b = try ssa.SsaBuilder.init(a, name, &.{.u64}, .u64);
            defer b.deinit();
            b.switchToBlock(try b.createBlock());
            const yes = try b.createBlock();
            const no = try b.createBlock();
            try b.branch(try b.cmp(.cmp_eq, try b.param(0), try b.constU64(2)), yes, no);
            b.switchToBlock(yes);
            try b.ret(try b.syscall(20, &.{}));
            b.switchToBlock(no);
            try b.ret(try b.syscall(24, &.{}));
            _ = try m.addFunction(a, try b.finish());
        }
        for (names[2..], 0..) |name, i| {
            var b = try ssa.SsaBuilder.init(a, name, &.{}, .u64);
            defer b.deinit();
            b.switchToBlock(try b.createBlock());
            // The first caller could exhaust both variants of the common callee.
            _ = try b.call(@intCast(i), .u64, &.{try b.constU64(0)});
            try b.ret(try b.call(0, .u64, &.{try b.constU64(i + 1)}));
            _ = try m.addFunction(a, try b.finish());
        }
        const program: @import("profile.zig").Program = .{ .module = &m, .target = "arm", .symbols = &names };
        const header = std.mem.sliceTo(try program.template(a), '\n');
        const counts = try std.mem.concat(
            a,
            u8,
            &.{ header, "\n9\tcommon\n0\trare\n", if (competing) "1" else "0", "\tcleanup\n8\tloop\n" },
        );
        var view = try program.apply(a, counts);
        _ = try @import("driver.zig").optimizeModule(a, &view);
        try ssa.validateModule(a, &view);
        try t.expectEqual(@as(usize, if (competing) 6 else 5), view.functions.items.len);
        // Only the later, hotter caller passes 2. It must get the first clone.
        const clone = &view.functions.items[4];
        try t.expectEqual(0, clone.profile_count);
        const call = std.mem.findScalar(ssa.Op, clone.insts.items(.op), .syscall) orelse return error.MissingCall;
        try t.expectEqual(20, clone.insts.items(.aux)[call]);
    }
}

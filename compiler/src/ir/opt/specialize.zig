//! Partial evaluation of direct calls left after the first inlining round.
const std = @import("std");
const ssa = @import("../ssa/mod.zig");
const cloneFunction = @import("../verify_packet.zig").cloneFunction;

pub const max_clones = 16;
const Key = struct { target: u32, mask: u32 = 0, values: [ssa.MAX_PARAMS]u64 = @splat(0) };

// Bind only branch discriminants. A comparison must become fully constant.
fn discriminant(f: *const ssa.Function, caller: *const ssa.Function, args: []const u32, target: u32) ?Key {
    var key: Key = .{ .target = target };
    const ops = f.insts.items(.op);
    for (f.blocks.items) |block| {
        const term = f.insts.get(block.inst_end - 1);
        if (term.op != .branch) continue;
        var p = f.insts.get(term.lhs);
        switch (p.op) {
            .param => {},
            .cmp_eq, .cmp_ne, .cmp_lt, .cmp_le, .cmp_ult, .cmp_ule => {
                if (ops[p.rhs] == .const_u64) p = f.insts.get(p.lhs) else if (ops[p.lhs] == .const_u64) p = f.insts.get(p.rhs) else continue;
            },
            else => continue,
        }
        if (p.op != .param or !p.ty.isInt() or p.aux >= args.len) continue;
        const arg = caller.insts.get(args[p.aux]);
        if (arg.op == .const_u64 and arg.ty == p.ty) {
            key.mask |= @as(u32, 1) << @intCast(p.aux);
            key.values[p.aux] = arg.constVal();
        }
    }
    return if (key.mask == 0) null else key;
}

pub const Variants = struct {
    first: usize,
    keys: [max_clones]Key = undefined,
    count: usize = 0,

    pub fn redirect(self: *Variants, a: std.mem.Allocator, module: *ssa.Module, id: usize, i: usize, target: u32) !void {
        const f = &module.functions.items[target];
        if (f.param_count == 0 or f.insts.len > 128 or f.blocks.items.len < 2 or f.blocks.items.len > 16) return;
        const caller = &module.functions.items[id];
        const key = discriminant(f, caller, caller.physicalArgs(i), target) orelse return;
        const targets = caller.insts.items(.aux);
        var variants: usize = 0;
        for (self.keys[0..self.count], 0..) |*prior, j| {
            if (prior.target != target) continue;
            variants += 1;
            if (prior.mask == key.mask and std.mem.eql(u64, &prior.values, &key.values)) {
                targets[i] = @intCast(self.first + j);
                return;
            }
        }
        if (variants >= 2 or self.count == max_clones) return;
        var clone = try cloneFunction(a, f);
        errdefer clone.deinit(a);
        for (clone.insts.items(.op), clone.insts.items(.aux), 0..) |kind, param, j| {
            if (kind == .param and key.mask & (@as(u32, 1) << @intCast(param)) != 0)
                clone.insts.set(j, ssa.Inst.makeConst(clone.param_types[param], key.values[param]));
        }
        targets[i] = try module.addFunction(a, clone);
        self.keys[self.count] = key;
        self.count += 1;
    }
};

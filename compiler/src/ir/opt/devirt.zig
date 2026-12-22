//! Resolve function addresses in SSA. Never infer a closed world from the
//! module's address-taken set: arguments and loads can supply foreign targets.
const std = @import("std");
const ssa = @import("../ssa/mod.zig");
const inliner = @import("inliner.zig");
const Allocator = std.mem.Allocator;
const Id = ssa.ValueId;

const Domain = struct {
    fuel: u8 = 48,
    target: ?u32 = null,
    exact: bool = true,

    fn visit(d: *Domain, f: *const ssa.Function, id: Id) void {
        if (d.fuel == 0 or id >= f.insts.len) {
            d.exact = false;
            return;
        }
        d.fuel -= 1;
        const v = f.insts.get(id);
        if (v.ty != .ptr) {
            d.exact = false;
            return;
        }
        switch (v.op) {
            .copy => d.visit(f, v.lhs),
            .fn_ptr => {
                if (d.target == null) d.target = v.aux;
                if (d.target.? != v.aux) d.exact = false;
            },
            .select => {
                d.visit(f, v.rhs);
                d.visit(f, v.aux);
            },
            .phi => {
                if (v.rhs == 0 or v.rhs > d.fuel) {
                    d.exact = false;
                    return;
                }
                for (f.phiArgsOf(id)) |inc| d.visit(f, inc.value);
            },
            else => d.exact = false,
        }
    }
};

pub fn run(a: Allocator, m: *ssa.Module, id: usize) !u32 {
    return promote(a, m, id, true);
}

pub fn promote(a: Allocator, m: *ssa.Module, id: usize, speculate: bool) !u32 {
    const f = &m.functions.items[id];
    if (std.mem.findScalar(ssa.Op, f.insts.items(.op), .call_indirect) == null) return 0;
    var count: u32 = 0;
    var candidate: ?struct { site: usize, target: u32 } = null;
    for (f.insts.items(.op), 0..) |*op, i| {
        if (op.* != .call_indirect) continue;
        var domain: Domain = .{};
        domain.visit(f, f.insts.items(.aux)[i]);
        const target = domain.target orelse continue;
        if (target >= m.functions.items.len) continue;
        const callee = &m.functions.items[target];
        const args = f.physicalArgs(i);
        if (callee.param_count != args.len or callee.ret_type != f.insts.items(.ty)[i]) continue;
        for (args, 0..) |arg, j| {
            if (arg >= f.insts.len or f.insts.items(.ty)[arg] != callee.param_types[j]) break;
        } else {
            if (domain.exact) {
                op.* = .call;
                f.insts.items(.aux)[i] = target;
                count += 1;
            } else if (speculate and candidate == null and !f.unwinds(i) and id != target and f.insts.len <= 4096 and callee.insts.len <= 155 and callee.blocks.items.len != 0) {
                candidate = .{ .site = i, .target = target };
            }
        }
    }
    // One diamond per caller on the first inlining round only. A mixed
    // domain provides a hint, never a proof. Retain the original slow call.
    // Not for a call with a landing pad: both arms would need an edge to it.
    if (candidate) |c| {
        try guard(a, f, c.site, c.target);
        count += 1;
    }
    return count;
}

fn guard(a: Allocator, f: *ssa.Function, site: usize, target: u32) !void {
    var out = f.*;
    out.insts = .{};
    out.blocks = .empty;
    out.call_args = .empty;
    out.phi_incomings = .empty;
    out.block_preds = .empty;
    errdefer out.deinit(a);
    const map = try a.alloc(Id, f.insts.len);
    defer a.free(map);
    const starts = try a.alloc(Id, f.blocks.items.len);
    defer a.free(starts);
    const ends = try a.alloc(Id, starts.len);
    defer a.free(ends);
    const call = f.insts.get(site);
    const valued = call.ty != .void;
    var offset: u32 = 0;
    for (f.blocks.items, 0..) |b, bi| {
        starts[bi] = @as(u32, @intCast(bi)) + offset;
        if (b.inst_start <= site and site < b.inst_end) offset = 3;
        ends[bi] = @as(u32, @intCast(bi)) + offset;
    }
    // fn_ptr, comparison, branch, two (marker, call, jump) arms, marker, optional phi.
    for (map, 0..) |*v, i| {
        v.* = @intCast(i);
        if (i >= site) v.* += if (valued) @as(u32, 10) else 9;
    }
    try out.insts.ensureTotalCapacity(a, f.insts.len + 10);
    for (f.blocks.items, 0..) |b, bi| {
        var start: u32 = @intCast(out.insts.len);
        for (b.inst_start..b.inst_end) |i| {
            var inst = f.insts.get(i);
            try inliner.relocate(a, &out, f, i, &inst, map, .{ .starts = starts, .ends = ends });
            if (i != site) {
                try out.insts.append(a, inst);
                continue;
            }
            const base = starts[bi];
            const ptr: u32 = @intCast(out.insts.len);
            try out.insts.append(a, .{ .op = .fn_ptr, .ty = .ptr, .aux = target });
            try out.insts.append(a, .{ .op = .cmp_eq, .ty = .i1, .lhs = inst.aux, .rhs = ptr });
            try out.insts.append(a, .{ .op = .branch, .ty = .void, .lhs = ptr + 1, .rhs = base + 1, .aux = base + 2 });
            var arms: [2]ssa.PhiIncoming = undefined;
            for (&arms, 0..) |*arm, k| {
                try out.blocks.append(a, .{ .inst_start = start, .inst_end = @intCast(out.insts.len) });
                start = @intCast(out.insts.len);
                const block = base + 1 + @as(u32, @intCast(k));
                try out.insts.append(a, .{ .op = .block, .ty = .void, .aux = block });
                arm.* = .{ .block = block, .value = start + 1 };
                var dispatch = inst;
                if (k == 0) {
                    dispatch.op = .call;
                    dispatch.aux = target;
                } else {
                    dispatch = call;
                    try inliner.relocate(a, &out, f, i, &dispatch, map, .{});
                }
                try out.insts.append(a, dispatch);
                try out.insts.append(a, .{ .op = .jump, .ty = .void, .aux = base + 3 });
            }
            try out.blocks.append(a, .{ .inst_start = start, .inst_end = @intCast(out.insts.len) });
            start = @intCast(out.insts.len);
            try out.insts.append(a, .{ .op = .block, .ty = .void, .aux = base + 3 });
            if (valued) {
                try out.insts.append(a, .{ .op = .phi, .ty = call.ty, .lhs = @intCast(out.phi_incomings.items.len), .rhs = 2, .aux = base + 3 });
                try out.phi_incomings.appendSlice(a, &arms);
            }
        }
        try out.blocks.append(a, .{ .inst_start = start, .inst_end = @intCast(out.insts.len) });
    }
    try @import("cfg.zig").rebuildPreds(a, &out);
    f.deinit(a);
    f.* = out;
}

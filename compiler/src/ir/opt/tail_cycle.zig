//! A closed group of direct tail calls is one control-flow graph. Give each
//! externally callable entry its own graph. Inside it the ordinary loop
//! allocator can coalesce arguments across edges, even with different arities.
const std = @import("std");
const ssa = @import("../ssa/mod.zig");
const cfg = @import("cfg.zig");
const A = std.mem.Allocator;
const F = ssa.Function;
const NONE = ssa.NONE;

// Bound duplication per entry and the work of walking an acyclic prefix.
const max_states = 16;
const max_insts = 512;
const State = struct {
    id: u32,
    base: u32,
    first: u32,
};
const Plan = struct {
    states: [max_states]State = undefined,
    count: usize = 0,
    blocks: u32 = 1,
    size: u32 = 0,
    values: [max_insts]u32 = undefined,

    fn lookup(p: *const Plan, id: u32) ?State {
        for (p.states[0..p.count]) |s| if (s.id == id) return s;
        return null;
    }

    fn include(p: *Plan, id: u32, f: *const F) bool {
        if (p.lookup(id) != null) return true;
        if (p.count == max_states or f.insts.len > max_insts - p.size or f.blocks.items.len == 0) return false;
        if (f.attrs.inlining == .never or f.attrs.cold or f.convention != .system or f.ret_type.isPair()) return false;
        if (f.blocks.items[0].preds_len != 0) return false;
        for (f.param_types[0..f.param_count]) |ty| if (!ty.isInt() and ty != .ptr and !ty.isFloat()) return false;
        p.states[p.count] = .{ .id = id, .base = p.blocks, .first = p.size };
        p.count += 1;
        p.size += @intCast(f.insts.len);
        p.blocks += @intCast(f.blocks.items.len);
        return true;
    }

    fn discover(p: *Plan, fs: []const F, root: u32) bool {
        if (!p.include(root, &fs[root])) return false;
        var cycle = false;
        var index: usize = 0;
        while (index < p.count) : (index += 1) {
            const f = &fs[p.states[index].id];
            for (f.insts.items(.op), 0..) |op, i| {
                // A pointer to this activation may be carried by another
                // argument or published in memory. Never infer nonescape here.
                if (op == .stack_alloc or op == .argument_area or op == .call_indirect or op == .unwind) return false;
                if (op != .call) continue;
                const call = f.insts.get(i);
                if (call.aux >= fs.len or !returnsCall(f, i)) return false;
                const target = &fs[call.aux];
                if (call.ty != f.ret_type or call.ty != target.ret_type or call.rhs != target.param_count) return false;
                for (f.callArgsOf(i), target.param_types[0..target.param_count]) |arg, ty| {
                    if (f.insts.items(.ty)[arg] != ty) return false;
                }
                if (!p.include(call.aux, target)) return false;
                cycle = cycle or call.aux == root;
            }
        }
        return cycle;
    }

    // Map all definitions before filling any phi. Entry parameters become
    // simultaneous phis, including those fed by a later block or themselves.
    fn number(p: *Plan, fs: []const F) void {
        var next: u32 = 2 + @as(u32, fs[p.states[0].id].param_count);
        for (p.states[0..p.count]) |s| {
            const f = &fs[s.id];
            const map = p.values[s.first..][0..f.insts.len];
            map[0] = next;
            next += 1;
            for (f.insts.items(.op), 0..) |op, i| {
                if (op != .param) continue;
                map[i] = next;
                next += 1;
            }
            for (f.insts.items(.op)[1..], 1..) |op, i| {
                if (op == .param) continue;
                map[i] = next;
                if (op != .call) next += 1;
            }
        }
    }

    fn parameters(p: *const Plan, a: A, fs: []const F, out: *F, s: State) !void {
        const f = &fs[s.id];
        for (f.insts.items(.op), 0..) |op, i| {
            if (op != .param) continue;
            const arg = f.insts.items(.aux)[i];
            const start: u32 = @intCast(out.phi_incomings.items.len);
            if (s.base == 1) try out.phi_incomings.append(a, .{ .block = 0, .value = 1 + arg });
            for (p.states[0..p.count]) |src| {
                const from = &fs[src.id];
                for (from.blocks.items, 0..) |b, j| {
                    const site = b.inst_end - 2;
                    if (from.insts.items(.op)[site] != .call or from.insts.items(.aux)[site] != s.id) continue;
                    const val = from.callArgsOf(site)[arg];
                    try out.phi_incomings.append(a, .{
                        .block = src.base + @as(u32, @intCast(j)),
                        .value = p.values[src.first + val],
                    });
                }
            }
            std.debug.assert(out.insts.len == p.values[s.first + i]);
            try out.insts.append(a, .{
                .op = .phi,
                .ty = f.param_types[arg],
                .aux = s.base,
                .lhs = start,
                .rhs = @intCast(out.phi_incomings.items.len - start),
            });
        }
    }

    fn build(p: *Plan, a: A, fs: []const F) !F {
        p.number(fs);
        var out = fs[p.states[0].id].emptyBody();
        errdefer out.deinit(a);
        try out.insts.append(a, .{ .op = .block, .ty = .void, .aux = 0 });
        for (out.param_types[0..out.param_count], 0..) |ty, i| {
            try out.insts.append(a, .{ .op = .param, .ty = ty, .aux = @intCast(i) });
        }
        try out.insts.append(a, .{ .op = .jump, .ty = .void, .aux = 1 });
        try out.blocks.append(a, .{ .inst_end = @intCast(out.insts.len) });
        for (p.states[0..p.count]) |s| {
            const f = &fs[s.id];
            const map = p.values[s.first..][0..f.insts.len];
            for (f.blocks.items, 0..) |b, j| {
                const start: u32 = @intCast(out.insts.len);
                for (b.inst_start..b.inst_end) |i| {
                    var x = f.insts.get(i);
                    if (x.op == .param) continue;
                    std.debug.assert(map[i] == out.insts.len);
                    if (x.op == .call) {
                        try out.insts.append(a, .{ .op = .jump, .ty = .void, .aux = p.lookup(x.aux).?.base });
                        break;
                    }
                    // A scoped input proof belongs to the original activation.
                    if (x.op == .copy) x.rhs = NONE;
                    try @import("inliner.zig").relocate(a, &out, f, i, &x, map, .{ .base = s.base });
                    // An arm that now jumps to a state no longer supplies
                    // the shared return. Preserve all other incoming edges.
                    if (x.op == .phi) {
                        var kept = x.lhs;
                        for (f.phiArgsOf(i), out.phi_incomings.items[x.lhs..]) |old, inc| {
                            if (f.insts.items(.op)[f.blocks.items[old.block].inst_end - 2] == .call) continue;
                            out.phi_incomings.items[kept] = inc;
                            kept += 1;
                        }
                        out.phi_incomings.items.len = kept;
                        x.rhs = kept - x.lhs;
                    }
                    try out.insts.append(a, x);
                    if (j == 0 and i == 0) try p.parameters(a, fs, &out, s);
                }
                try out.blocks.append(a, .{ .inst_start = start, .inst_end = @intCast(out.insts.len) });
            }
        }
        try cfg.rebuildPreds(a, &out);
        _ = try cfg.simplify(a, &out, a, null);
        _ = try @import("dce_layout.zig").orderBlocks(a, &out, &.{}, true);
        return out;
    }
};

fn returnsCall(f: *const F, site: usize) bool {
    const next = f.insts.get(site + 1);
    const result = if (f.ret_type == .void) NONE else site;
    if (next.op == .ret) return next.lhs == result;
    if (next.op != .jump) return false;
    const b = f.blocks.items[next.aux];
    const end = f.terminator(next.aux);
    if (end.op != .ret) return false;
    if (b.inst_end == b.inst_start + 2) return end.lhs == result and (result == NONE or b.preds_len == 1);
    const phi = b.inst_start + 1;
    if (b.inst_end != phi + 2 or end.lhs != phi or f.insts.items(.op)[phi] != .phi) return false;
    for (f.phiArgsOf(phi)) |inc| {
        if (f.blocks.items[inc.block].inst_end == site + 2) return inc.value == site;
    }
    return false;
}

pub fn run(a: A, scratch: A, module: *ssa.Module, dirty: []bool) !void {
    return runRestricted(a, scratch, module, dirty, null);
}

pub fn runRestricted(a: A, scratch: A, module: *ssa.Module, dirty: []bool, restrict: ?[]const bool) !void {
    const Change = struct { id: u32, body: F };
    var changes: std.ArrayList(Change) = .empty;
    defer changes.deinit(scratch);
    errdefer for (changes.items) |*c| c.body.deinit(a);
    const fs = module.functions.items;
    for (fs, 0..) |*f, i| {
        if (restrict) |r| if (i >= r.len or !r[i]) continue;
        if (f.insts.len > max_insts or std.mem.findScalar(ssa.Op, f.insts.items(.op), .call) == null) continue;
        var plan: Plan = .{};
        const id: u32 = @intCast(i);
        if (!plan.discover(fs, id)) continue;
        try changes.ensureUnusedCapacity(scratch, 1);
        changes.appendAssumeCapacity(.{ .id = id, .body = try plan.build(a, fs) });
    }
    // Publish together so every root sees the same source graph.
    for (changes.items) |c| {
        fs[c.id].deinit(a);
        fs[c.id] = c.body;
        dirty[c.id] = true;
    }
}

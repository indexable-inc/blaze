const std = @import("std");
const Trace = @import("../explain.zig").Trace;
const ssa = @import("../ssa/mod.zig");
const A = std.mem.Allocator;
const Function = ssa.Function;
const Inst = ssa.Inst;
const NONE = ssa.NONE;

/// Distinct successors, the one to lay out next first.
pub fn edges(t: Inst) [2]u32 {
    var copy = t;
    const other, const next = copy.targets();
    const last = (next orelse return .{ NONE, NONE }).*;
    const first = (other orelse return .{ last, NONE }).*;
    return .{ last, if (first == last) NONE else first };
}

/// Lets a callee that cannot unwind return without its landing pad. The caller of this rebuilds
/// the predecessors, which leaves the pad unreachable.
pub fn dropPad(f: *Function, call: usize) void {
    std.debug.assert(f.unwinds(call));
    f.insts.items(.op)[call + 1] = .jump;
    f.insts.items(.rhs)[call + 1] = NONE;
}

pub fn rebuildPreds(a: A, f: *Function) !void {
    const blocks = f.blocks.items;
    for (blocks) |*b| b.preds_len = 0;
    for (blocks) |b| {
        for (edges(f.insts.get(b.inst_end - 1))) |dst| {
            if (dst != NONE) blocks[dst].preds_len += 1;
        }
    }
    var total: u32 = 0;
    for (blocks) |*b| {
        b.preds_start = total;
        total += b.preds_len;
        b.preds_len = 0;
    }
    try f.block_preds.resize(a, total);
    for (blocks, 0..) |b, i| {
        for (edges(f.insts.get(b.inst_end - 1))) |dst| {
            if (dst == NONE) continue;
            const d = &blocks[dst];
            f.block_preds.items[d.preds_start + d.preds_len] = @intCast(i);
            d.preds_len += 1;
        }
    }
}

fn fold(f: *const Function, t: Inst) Inst {
    if (t.op != .branch) return t;
    if (t.rhs == t.aux) return .{ .op = .jump, .ty = .void, .aux = t.aux };
    if (t.lhs >= f.insts.len or f.insts.items(.op)[t.lhs] != .const_u64) return t;
    return .{ .op = .jump, .ty = .void, .aux = if (f.insts.get(t.lhs).constVal() != 0) t.rhs else t.aux };
}

fn trampoline(f: *const Function, id: u32, t: Inst) bool {
    const b = f.blocks.items[id];
    if (id == 0 or b.inst_end != b.inst_start + 2 or t.op != .jump or t.aux == id) return false;
    return f.insts.items(.op)[f.blocks.items[t.aux].inst_start + 1] != .phi;
}

// Borrow redundant block header IDs as DFS stack links. An untouched header
// points to itself, a discovered one to another block or NONE. Restore on exit.
fn walk(f: *Function, terms: ?[]const Inst, ids: ?[]u32) bool {
    const blocks = f.blocks.items;
    const aux = f.insts.items(.aux);
    var top: u32 = 0;
    aux[blocks[0].inst_start] = NONE;
    var changed = false;
    while (top != NONE) {
        const id = top;
        const b = blocks[id];
        top = aux[b.inst_start];
        const t = if (terms) |ts| ts[id] else f.insts.get(b.inst_end - 1);
        if (terms == null and (fold(f, t).op != t.op or trampoline(f, id, t))) changed = true;
        for (edges(t)) |dst| {
            if (dst == NONE) continue;
            const next = &aux[blocks[dst].inst_start];
            if (next.* != dst) continue;
            next.* = top;
            top = dst;
        }
    }
    var count: u32 = 0;
    for (blocks, 0..) |b, i| {
        if (aux[b.inst_start] != i) {
            if (ids) |map| map[i] = count;
            count += 1;
            aux[b.inst_start] = @intCast(i);
        } else if (ids) |map| map[i] = NONE;
    }
    return changed or count != blocks.len;
}

fn thread(f: *const Function, terms: []Inst, dest: []u32, path: []u32) void {
    // Compress chains once, reducing each pure jump cycle to one self-loop.
    const visiting = NONE - 1;
    for (terms, 0..) |*t, i| {
        t.* = fold(f, f.insts.get(f.blocks.items[i].inst_end - 1));
        dest[i] = if (trampoline(f, @intCast(i), t.*)) NONE else @intCast(i);
    }
    for (0..terms.len) |i| {
        var cur: u32 = @intCast(i);
        var len: usize = 0;
        while (dest[cur] == NONE) {
            dest[cur] = visiting;
            path[len] = cur;
            len += 1;
            cur = terms[cur].aux;
        }
        const target = if (dest[cur] == visiting) cur else dest[cur];
        for (path[0..len]) |id| dest[id] = target;
    }
    for (terms) |*t| {
        // A landing pad starts with `caught`, so it is never a trampoline and keeps its place.
        for (t.targets()) |target| if (target) |id| {
            id.* = dest[id.*];
        };
        t.* = fold(f, t.*);
    }
}

pub fn simplifyCfg(a: A, f: *Function) !bool {
    return simplifyCfgWithScratch(a, f, a);
}

pub fn simplifyCfgWithScratch(a: A, f: *Function, scratch: A) !bool {
    return simplifyTracked(a, f, scratch, null);
}

pub fn simplifyTracked(a: A, f: *Function, scratch: A, trace: ?*Trace) !bool {
    const n = f.blocks.items.len;
    if (n == 0 or !walk(f, null, null)) return false;
    const terms = try scratch.alloc(Inst, n);
    defer scratch.free(terms);
    const ids = try scratch.alloc(u32, n);
    defer scratch.free(ids);
    const values = try scratch.alloc(u32, f.insts.len);
    defer scratch.free(values);
    thread(f, terms, ids, values);
    _ = walk(f, terms, ids);
    if (trace != null) @memset(values, NONE);

    var out: Function = .{ .name = f.name, .attrs = f.attrs, .param_noalias_mask = f.param_noalias_mask, .param_types = f.param_types, .param_count = f.param_count, .ret_type = f.ret_type, .convention = f.convention };
    errdefer out.deinit(a);
    try out.insts.ensureTotalCapacity(a, f.insts.len);
    var copies: std.ArrayListUnmanaged(u32) = .empty;
    defer copies.deinit(scratch);
    for (f.blocks.items, ids, 0..) |b, id, old| {
        if (id == NONE) continue;
        const start: u32 = @intCast(out.insts.len);
        if (trace != null) values[b.inst_start] = start;
        out.insts.appendAssumeCapacity(.{ .op = .block, .ty = .void, .aux = id });
        // Emit trivial copies after the full surviving phi group.
        copies.clearRetainingCapacity();
        var i = b.inst_start + 1;
        while (f.insts.items(.op)[i] == .phi) : (i += 1) {
            const phi = f.insts.get(i);
            const base: u32 = @intCast(out.phi_incomings.items.len);
            var same = true;
            var first: u32 = NONE;
            for (f.phi_incomings.items[phi.lhs..][0..phi.rhs]) |inc| {
                if (ids[inc.block] == NONE) continue;
                // A reachable predecessor may have lost just this edge.
                const e = edges(terms[inc.block]);
                if (e[0] != old and e[1] != old) continue;
                if (first == NONE) first = inc.value;
                same = same and first == inc.value;
                try out.phi_incomings.append(a, .{ .block = ids[inc.block], .value = inc.value });
            }
            if (same and first != NONE and old != 0 and (first < b.inst_start or first >= b.inst_end)) {
                out.phi_incomings.items.len = base;
                try copies.append(scratch, i);
                values[i] = first;
            } else {
                values[i] = @intCast(out.insts.len);
                out.insts.appendAssumeCapacity(.{ .op = .phi, .ty = phi.ty, .lhs = base, .rhs = @intCast(out.phi_incomings.items.len - base), .aux = id });
            }
        }
        for (copies.items) |p| {
            out.insts.appendAssumeCapacity(.{ .op = .copy, .ty = f.insts.items(.ty)[p], .lhs = values[p] });
            values[p] = @intCast(out.insts.len - 1);
        }
        while (i < b.inst_end) : (i += 1) {
            var inst = if (i == b.inst_end - 1) terms[old] else f.insts.get(i);
            for (inst.targets()) |target| if (target) |block| {
                block.* = ids[block.*];
            };
            switch (inst.op) {
                .call, .call_indirect, .syscall => {
                    const args = f.call_args.items[inst.lhs..][0..inst.rhs];
                    inst.lhs = @intCast(out.call_args.items.len);
                    try out.call_args.appendSlice(a, args);
                },
                else => {},
            }
            values[i] = @intCast(out.insts.len);
            out.insts.appendAssumeCapacity(inst);
        }
        try out.blocks.append(a, .{ .inst_start = start, .inst_end = @intCast(out.insts.len) });
    }
    @import("remap.zig").values(&out, values);
    try rebuildPreds(a, &out);
    if (trace) |t| try t.mapped(&out, values, ids, "cfg");
    f.deinit(a);
    f.* = out;
    return true;
}

/// Coalesce fallthroughs exposed by projection inlining and folded checks.
/// A single predecessor and no phi keep every instruction in original order.
pub fn joinAdjacent(a: A, f: *Function) !void {
    return joinTracked(a, f, null);
}

pub fn joinTracked(a: A, f: *Function, trace: ?*Trace) !void {
    const blocks = f.blocks.items;
    const ids = try a.alloc(u32, blocks.len);
    defer a.free(ids);
    const values = try a.alloc(u32, f.insts.len);
    defer a.free(values);
    var count: u32 = 0;
    var next: u32 = 0;
    for (blocks, 0..) |b, i| {
        const first = b.inst_start;
        const last = b.inst_end;
        const join = i > 0 and b.preds_len == 1 and f.insts.items(.op)[first + 1] != .phi and
            f.insts.items(.op)[next - 1] == .jump and f.insts.items(.aux)[next - 1] == i;
        if (join) {
            next -= 1;
        } else {
            blocks[count] = b;
            blocks[count].inst_start = next;
            count += 1;
        }
        ids[i] = count - 1;
        for (first + @as(u32, @intFromBool(join))..last) |old| {
            var x = f.insts.get(old);
            if (x.op == .block or x.op == .phi) x.aux = ids[i];
            values[old] = next;
            f.insts.set(next, x);
            next += 1;
        }
        blocks[count - 1].inst_end = next;
    }
    if (count == blocks.len) return;
    f.insts.len = next;
    f.blocks.items.len = count;
    for (f.blocks.items) |b| {
        var last = f.insts.get(b.inst_end - 1);
        for (last.targets()) |target| if (target) |id| {
            id.* = ids[id.*];
        };
        f.insts.set(b.inst_end - 1, last);
    }
    for (f.phi_incomings.items) |*inc| inc.block = ids[inc.block];
    @import("remap.zig").values(f, values);
    try rebuildPreds(a, f);
    if (trace) |t| {
        const old = t.states.getLast().f;
        for (old.blocks.items, 0..) |b, i| if (i != 0 and ids[i] == ids[i - 1]) {
            values[b.inst_start] = NONE;
            values[old.blocks.items[i - 1].inst_end - 1] = NONE;
        };
        try t.mapped(f, values, ids, "join");
    }
}

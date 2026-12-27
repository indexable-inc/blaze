//! Resolve function addresses in SSA. Never infer a closed world from the
//! module's address-taken set: arguments and loads can supply foreign targets.
const std = @import("std");
const ssa = @import("../ssa/mod.zig");
const inliner = @import("inliner.zig");
const Address = @import("address.zig");
const Allocator = std.mem.Allocator;
const Id = ssa.ValueId;

const Domain = struct {
    module: *const ssa.Module,
    fuel: u8 = 48,
    target: ?u32 = null,
    exact: bool = true,

    fn found(d: *Domain, target: u32) void {
        if (d.target == null) d.target = target;
        if (d.target.? != target) d.exact = false;
    }

    fn visit(d: *Domain, f: *const ssa.Function, id: Id) void {
        if (d.fuel == 0 or id >= f.insts.len) {
            d.exact = false;
            return;
        }
        d.fuel -= 1;
        const v = f.insts.get(id);
        if (v.ty != .ptr and v.ty != .u64) {
            d.exact = false;
            return;
        }
        switch (v.op) {
            .copy, .reinterpret => d.visit(f, v.lhs),
            .fn_ptr => d.found(v.aux),
            .add => if (method(d.module, f, id)) |id_| d.found(id_) else {
                d.exact = false;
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

/// The function that an entry of a vtable leads to, if `sum` adds the distance that is stored there to where it is
/// stored. So a call through `&dyn Trait` whose type is known after all is a call of one function.
fn method(m: *const ssa.Module, f: *const ssa.Function, sum: Id) ?u32 {
    const address = Address.of(f, sum) orelse return null;
    if (address.scale != 1) return null;
    for (address.parts, [_]Id{ address.parts[1], address.parts[0] }) |distance, table| {
        const signed = f.insts.get(distance);
        if (signed.op != .asr or !by32(f, signed)) continue;
        const wide = f.insts.get(signed.lhs);
        if (wide.op != .shl or !by32(f, wide)) continue;
        const load = f.insts.get(wide.lhs);
        if (load.op != .load32) continue;
        const at = (constantPlace(f, load.lhs) orelse continue) + load.rhs;
        const start = f.insts.get(table);
        if (start.op != .str_ptr or start.lhs +% address.at != at) continue;
        const entries = m.vtable_entries.items;
        const i = std.sort.partitionPoint(ssa.VtableEntry, entries, at, struct {
            fn before(place: u64, e: ssa.VtableEntry) bool {
                return e.rodata_offset < place;
            }
        }.before);
        if (i != entries.len and entries[i].rodata_offset == at) return entries[i].callee;
    }
    return null;
}

fn by32(f: *const ssa.Function, shift: ssa.Inst) bool {
    return f.insts.items(.op)[shift.rhs] == .const_u64 and f.constValueAt(shift.rhs) == 32;
}

/// How far into the constants of the module an address is.
fn constantPlace(f: *const ssa.Function, address: Id) ?u64 {
    const place = Address.known(f, address);
    const x = f.insts.get(place.from);
    return if (x.op == .str_ptr and place.at <= x.rhs) x.lhs + place.at else null;
}

pub fn run(a: Allocator, m: *ssa.Module, id: usize) !u32 {
    return promote(a, m, id, true);
}

pub fn promote(a: Allocator, m: *ssa.Module, id: usize, speculate: bool) !u32 {
    return promoteWith(a, m, id, m.functions.items, speculate);
}

/// Like `promote`, but reads callee signatures from the immutable `funcs` snapshot so callers
/// can run concurrently without racing against in-place updates to other functions.
pub fn promoteWith(
    a: Allocator,
    m: *ssa.Module,
    id: usize,
    funcs: []const ssa.Function,
    speculate: bool,
) !u32 {
    const f = &m.functions.items[id];
    if (std.mem.findScalar(ssa.Op, f.insts.items(.op), .call_indirect) == null) return 0;
    var count: u32 = 0;
    var candidate: ?struct { site: usize, target: u32 } = null;
    for (f.insts.items(.op), 0..) |*op, i| {
        if (op.* != .call_indirect) continue;
        var domain: Domain = .{ .module = m };
        domain.visit(f, f.insts.items(.aux)[i]);
        const target = domain.target orelse continue;
        if (target >= funcs.len) continue;
        const callee = &funcs[target];
        const args = f.physicalArgs(i);
        if (callee.param_count != args.len or callee.ret_type != f.insts.items(.ty)[i]) continue;
        for (args, 0..) |arg, j| {
            if (arg >= f.insts.len or f.insts.items(.ty)[arg] != callee.param_types[j]) break;
        } else {
            if (domain.exact) {
                op.* = .call;
                f.insts.items(.aux)[i] = target;
                count += 1;
            } else if (speculate and
                candidate == null and
                f.insts.items(.ty)[f.insts.items(.aux)[i]] == .ptr and
                !f.unwinds(i) and
                id != target and
                f.insts.len <= 4096 and
                callee.insts.len <= 155 and
                callee.blocks.items.len != 0)
            {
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
                try out.insts.append(a, .{
                    .op = .phi,
                    .ty = call.ty,
                    .lhs = @intCast(out.phi_incomings.items.len),
                    .rhs = 2,
                    .aux = base + 3,
                });
                try out.phi_incomings.appendSlice(a, &arms);
            }
        }
        try out.blocks.append(a, .{ .inst_start = start, .inst_end = @intCast(out.insts.len) });
    }
    try @import("cfg.zig").rebuildPreds(a, &out);
    f.deinit(a);
    f.* = out;
}

test "a method that comes from a constant vtable is called by name" {
    const t = std.testing;
    const a = t.allocator;
    // Which entry the distance is read from, and to which the program adds it.
    // The number of that place is added to the start of the constants, or at last.
    for ([_][2]u32{ .{ 0, 0 }, .{ 1, 1 }, .{ 0, 1 }, .{ 2, 2 } }) |entry| {
        for ([_]bool{ false, true }) |last| {
            var m: ssa.Module = .{};
            defer m.deinit(a);
            for ([_][]const u8{ "drop", "write" }) |name| {
                var g = try ssa.SsaBuilder.init(a, name, &.{.u64}, .u64);
                defer g.deinit();
                g.switchToBlock(try g.createBlock());
                try g.ret(try g.param(0));
                _ = try m.addFunction(a, try g.finish());
            }
            const table = try m.addVtable(a, &@as([16]u8, @splat(0)), &.{ 0, 1 });
            var b = try ssa.SsaBuilder.init(a, "calls", &.{.u64}, .u64);
            defer b.deinit();
            b.switchToBlock(try b.createBlock());
            const base = try b.reinterpret(try b.strPtr(table, 24), .u64);
            const by = try b.constU64(32);
            const far = try b.asr(try b.shl(try b.load32(base, 16 + 4 * entry[0]), by), by);
            const place = try b.constU64(16 + 4 * entry[1]);
            const to = if (last) try b.add(try b.add(base, far), place) else try b.add(try b.add(base, place), far);
            try b.ret(try b.callIndirect(to, .u64, &.{try b.param(0)}));
            const id = try m.addFunction(a, try b.finish());
            const known = entry[0] == entry[1] and entry[0] < 2;
            try t.expectEqual(@intFromBool(known), try run(a, &m, id));
            const f = &m.functions.items[id];
            const call = std.mem.findScalar(ssa.Op, f.insts.items(.op), .call);
            try t.expectEqual(known, call != null);
            if (call) |i| try t.expectEqual(entry[0], f.insts.items(.aux)[i]);
        }
    }
}

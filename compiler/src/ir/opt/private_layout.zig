//! Change private storage only. The canonical layout remains the answer for
//! constants, ABI, pointer arithmetic and every other observer of a type.
const std = @import("std");
const ssa = @import("../ssa/mod.zig");
const remap = ssa.remap;
const Tree = @import("loop_tree.zig");
const Address = @import("address.zig");
const A = std.mem.Allocator;
const F = ssa.Function;
const none = ssa.NONE;

const Heat = struct {
    depth: u8 = 0,
    header: u32 = none,

    fn at(tree: []const Tree.Node, block: u32) Heat {
        const h = if (tree[block].header) block else tree[block].parent;
        var hot: Heat = .{ .header = h };
        var p = h;
        while (p != none and hot.depth < 16) : (p = tree[p].parent) hot.depth += 1;
        return hot;
    }

    fn before(x: Heat, y: Heat) bool {
        if (x.depth != y.depth) return x.depth > y.depth;
        return x.header < y.header;
    }
};

fn offset(x: *ssa.Inst) *u32 {
    return if (x.op.isStore()) &x.aux else &x.rhs;
}

const Buffer = @import("sroa.zig").Buffer;

/// One observation per distinct field of a row in a loop block. The
/// diagonal counts all such reads. Off-diagonal entries count shared reads.
pub const Reads = struct {
    alone: [32]u32 = @splat(0),
    together: [32][32]u32 = @splat(@splat(0)),
    sequential: [32]u32 = @splat(0),
    groups: u32 = 0,

    fn count(r: *Reads, mask: u32, unit: bool) void {
        r.groups += 1;
        var left = mask;
        while (left != 0) : (left &= left - 1) {
            const i = @ctz(left);
            if (@popCount(mask) == 1) r.alone[i] += 1;
            if (unit) r.sequential[i] += 1;
            var right = mask;
            while (right != 0) : (right &= right - 1) r.together[i][@ctz(right)] += 1;
        }
    }

    fn sparse(r: *const Reads, fields: usize) bool {
        var cells: u64 = 0;
        for (0..fields) |i| cells += r.together[i][i];
        return r.groups != 0 and cells * 2 <= @as(u64, r.groups) * fields;
    }
};

const Group = struct { row: u32, mask: u32 = 0 };

pub const Pin = struct {
    instruction: u32,
    reason: enum { extent, call, address, stride, access },

    pub fn remedy(p: Pin) []const u8 {
        return switch (p.reason) {
            .extent => "Keep a fixed buffer with known size and alignment.",
            .call => "Pass the fields read by the callee or export a separate copy.",
            .address => "Keep the row address local and pass field values instead.",
            .stride => "Use one row stride throughout the buffer.",
            .access => "Keep byte views separate from aligned field accesses.",
        };
    }
};

pub const Report = struct {
    pin: ?Pin = null,
    reads: Reads = .{},
    columns: bool = false,
    cell_bytes: u32 = 0,
};

const Storage = struct {
    buffer: ?Buffer = null,
    slot: u32,
    size: u32,
    width: u32 = 0,
    stride: u32 = 0,
    rank: [32]u32 = undefined,

    /// Where `id` is `slot + row + at`. Whoever writes the address anew leaves `at` to the accesses.
    const Displacement = struct { row: u32, at: u32 };

    fn displacement(s: *const Storage, f: *const F, id: usize) ?Displacement {
        const x = f.insts.get(id);
        if (x.op != .add or x.ty != .u64) return null;
        const sum = Address.of(f, @intCast(id)) orelse return null;
        if (sum.scale != 1 or sum.at >= s.size) return null;
        const row = if (sum.parts[0] == s.slot) sum.parts[1] else if (sum.parts[1] == s.slot) sum.parts[0] else return null;
        return .{ .row = row, .at = @intCast(sum.at) };
    }

    /// How far behind the slot or its row an access is.
    fn within(s: *const Storage, f: *const F, x: *ssa.Inst) u64 {
        return offset(x).* + @as(u64, if (s.displacement(f, x.lhs)) |d| d.at else 0);
    }

    fn address(s: *const Storage, f: *const F, v: u32) bool {
        return v == s.slot or (v < f.insts.len and s.displacement(f, v) != null);
    }

    fn rowStride(f: *const F, id: u32) ?u32 {
        if (id >= f.insts.len) return null;
        const x = f.insts.get(id);
        if (x.ty != .u64 or (x.op != .shl and x.op != .mul)) return null;
        if (x.rhs >= f.insts.len) return null;
        const literal = f.insts.get(x.rhs);
        if (literal.op != .const_u64) return null;
        const n = literal.constVal();
        if (x.op == .shl) return if (n <= 8) @as(u32, 1) << @intCast(n) else null;
        if (n == 0 or n > 256 or n & (n - 1) != 0) return null;
        return @intCast(n);
    }

    // Only the original heap base may reach a matching free or null test. A
    // call, phi, atomic or storing the address as data leaves the entire slot alone.
    fn pin(s: *Storage, f: *F, funcs: []const F) ?Pin {
        var end: u32 = 0;
        for (0..f.insts.len) |i| {
            var x = f.insts.get(i);
            if (x.op == .phi) {
                for (f.phiArgsOf(i)) |p| if (s.address(f, p.value)) return .{ .instruction = @intCast(i), .reason = .address };
            }
            // Inlining can leave unused argument slices in the side table.
            const kind = x.op.operands();
            if (kind == .arguments or kind == .indirect) {
                for (f.callArgsOf(i)) |arg| {
                    if (!s.address(f, arg)) continue;
                    const buffer = s.buffer orelse return .{ .instruction = @intCast(i), .reason = .call };
                    if (!buffer.releases(f, funcs, i, s.slot)) return .{ .instruction = @intCast(i), .reason = .call };
                }
            }
            if (s.buffer != null and (x.op == .cmp_eq or x.op == .cmp_ne) and (x.lhs == s.slot or x.rhs == s.slot)) {
                const other = f.insts.get(if (x.lhs == s.slot) x.rhs else x.lhs);
                if (other.op == .const_u64 and other.constVal() == 0) continue;
            }
            for (remap.inputs(&x)) |input| {
                const id = input orelse continue;
                if (!s.address(f, id.*)) continue;
                if (s.displacement(f, i)) |d| {
                    const stride = rowStride(f, d.row) orelse return .{ .instruction = @intCast(i), .reason = .stride };
                    if (s.stride != 0 and s.stride != stride) return .{ .instruction = @intCast(i), .reason = .stride };
                    s.stride = stride;
                    continue;
                }
                const w = x.op.accessWidth();
                if (id != &x.lhs or w == 0) return .{ .instruction = @intCast(i), .reason = .address };
                if (s.width != 0 and s.width != w) return .{ .instruction = @intCast(i), .reason = .access };
                s.width = w;
                const off = s.within(f, &x);
                if (off % w != 0 or off > s.size - w) return .{ .instruction = @intCast(i), .reason = .access };
                if (id.* != s.slot) end = @max(end, @as(u32, @intCast(off)) + w);
            }
        }
        if (s.stride == 0) s.stride = s.size;
        if (s.size % s.stride != 0 or end > s.stride or s.width == 0) return .{ .instruction = s.slot, .reason = .extent };
        if (s.stride % s.width != 0 or s.stride / s.width > s.rank.len) return .{ .instruction = s.slot, .reason = .stride };
        return null;
    }

    fn unitStride(f: *const F, header: u32, index: u32) bool {
        const preds = f.predsOf(header);
        if (preds.len != 2) return false;
        for (preds) |latch| {
            for (f.phiArgsOf(index)) |arg| {
                if (arg.block != latch) continue;
                const next = f.insts.get(arg.value);
                if (next.op == .add and next.lhs == index and f.insts.items(.op)[next.rhs] == .const_u64 and f.constValueAt(next.rhs) == 1) return true;
            }
        }
        return false;
    }

    // Group fields by the deepest loop that reads them. Source offsets
    // break ties. Uniform aligned cells give a bijection even across casts.
    fn order(s: *Storage, f: *const F, tree: []const Tree.Node, reads: *Reads) bool {
        var heat: [32]Heat = @splat(.{});

        for (f.blocks.items, 0..) |block, b| {
            const hot = Heat.at(tree, @intCast(b));
            if (hot.depth == 0) continue;
            var groups: [32]Group = undefined;
            var count: usize = 0;
            for (block.inst_start..block.inst_end) |i| {
                const x = f.insts.get(i);
                if (x.op.accessWidth() == 0 or x.op.isStore() or !s.address(f, x.lhs)) continue;
                var access = x;
                const cell = (s.within(f, &access) % s.stride) / s.width;
                if (hot.before(heat[cell])) heat[cell] = hot;
                if (s.size == s.stride or x.lhs == s.slot or x.lhs < block.inst_start or x.lhs >= block.inst_end) continue;
                const bit = @as(u32, 1) << @intCast(cell);
                for (groups[0..count]) |*g| {
                    if (g.row != x.lhs) continue;
                    g.mask |= bit;
                    break;
                } else {
                    if (count == groups.len) return false;
                    groups[count] = .{ .row = x.lhs, .mask = bit };
                    count += 1;
                }
            }
            for (groups[0..count]) |g| {
                const index = f.insts.get(s.displacement(f, g.row).?.row).lhs;
                reads.count(g.mask, unitStride(f, hot.header, index));
            }
        }
        const fields = heat[0 .. s.stride / s.width];
        if (s.size != s.stride) {
            if (s.size / s.stride < 8 or !reads.sparse(fields.len)) return false;
        }
        var changed = s.size != s.stride;
        for (fields, 0..) |x, i| {
            var rank: u32 = 0;
            for (fields, 0..) |y, j| {
                if (y.before(x) or (j < i and !x.before(y))) rank += 1;
            }
            s.rank[i] = rank;
            changed = changed or rank != i;
        }
        return changed;
    }

    // One common width keeps every indexed address shared. Narrow only
    // when the existing byte proof covers every writer and a sequential
    // scan can use a zero-extending load with no unpack instructions.
    fn cellBytes(s: *const Storage, f: *F, scratch: A, reads: *const Reads) !u32 {
        if (s.buffer == null or s.width == 1 or s.size < 4096) return s.width;
        for (reads.sequential) |count| {
            if (count != 0) break;
        } else return s.width;
        var bytes = try @import("sroa.zig").byteFacts(scratch, f);
        defer bytes.deinit(scratch);
        var written = false;
        for (f.insts.items(.op), 0..) |op, i| {
            if (op.accessWidth() == 0) continue;
            const x = f.insts.get(i);
            if (!s.address(f, x.lhs)) continue;
            if (op.isStore()) {
                if (f.insts.items(.ty)[x.rhs] != .u64 or !bytes.get(x.rhs)) return s.width;
                written = true;
            } else if (x.ty != .u64) return s.width;
        }
        return if (written) 1 else s.width;
    }

    fn apply(s: *const Storage, f: *F, a: A, scratch: A, cell_bytes: u32) !void {
        std.debug.assert(cell_bytes == s.width or cell_bytes == 1);
        var plan: @import("rewrite.zig") = .{ .a = scratch, .base = f.insts.len };
        defer plan.deinit();
        const rows = s.size / s.stride;
        for (0..f.insts.len) |i| {
            var x = f.insts.get(i);
            if (s.displacement(f, i)) |d| {
                if (rows == 1 and d.at == 0) continue;
                // Divide the original byte displacement, preserving wrap in
                // the index multiply. Its low stride bits are known zero.
                _ = try plan.binary(.add, s.slot, if (rows == 1) d.row else try plan.immediate(.lsr, d.row, @ctz(s.stride / cell_bytes)));
            } else {
                if (x.op.accessWidth() == 0 or !s.address(f, x.lhs)) continue;
                const off = offset(&x);
                const from: u32 = @intCast(s.within(f, &x));
                const field = (from % s.stride) / s.width;
                const at = (s.rank[field] * rows + from / s.stride) * cell_bytes;
                if (cell_bytes != s.width) {
                    x.op = if (x.op.isStore()) .store8 else .load8;
                } else if (at == off.*) continue;
                off.* = at;
                _ = try plan.emit(x);
            }
            try plan.stage(@intCast(i), .replace);
        }
        _ = try plan.commit(a, f);
    }
};

pub fn run(a: A, f: *F, scratch: A) !bool {
    return choose(a, f, scratch, null);
}

/// Run once after inlining, outside the function-local cache. Only here
/// can the proof rely on the resolved targets of allocation and release.
pub fn heap(a: A, f: *F, scratch: A, funcs: []const F) !bool {
    return choose(a, f, scratch, funcs);
}

fn inspect(s: *Storage, f: *F, scratch: A, funcs: []const F, report: *Report) !bool {
    report.pin = s.pin(f, funcs);
    if (report.pin != null) return false;
    if (s.buffer) |buffer| {
        if (buffer.alignment < s.width or s.size == s.stride) {
            report.pin = .{ .instruction = s.slot, .reason = .extent };
            return false;
        }
    }
    if (f.attrs.cold or f.blocks.items.len < 2) return false;
    var d = try @import("../ssa/mod.zig").computeDominators(scratch, f);
    defer d.deinit(scratch);
    const tree = try Tree.build(scratch, f, &d);
    defer scratch.free(tree);
    const change = s.order(f, tree, &report.reads);
    report.columns = change and s.size != s.stride;
    report.cell_bytes = if (report.columns) try s.cellBytes(f, scratch, &report.reads) else s.width;
    return change;
}

/// Query one allocation in the final caller, without changing instructions.
pub fn explain(scratch: A, f: *F, funcs: []const F, at: u32) !Report {
    const unknown: Report = .{ .pin = .{ .instruction = at, .reason = .extent } };
    if (at >= f.insts.len) return unknown;
    const buffer = Buffer.fromCall(f, funcs, at) orelse return unknown;
    if (buffer.size < 64) return unknown;
    var s: Storage = .{ .slot = at, .size = buffer.size, .buffer = buffer };
    var report: Report = .{};
    _ = try inspect(&s, f, scratch, funcs, &report);
    return report;
}

fn choose(a: A, f: *F, scratch: A, program: ?[]const F) !bool {
    // A zero sample count marks the function cold. Function samples
    // cannot distinguish two loops in the same function.
    if (f.attrs.cold or f.blocks.items.len < 2) return false;
    var budget: u32 = 4;
    for (f.insts.items(.op), 0..) |op, i| {
        var s: Storage = .{ .slot = @intCast(i), .size = 0 };
        if (program) |funcs| {
            if (op != .call) continue;
            const buffer = Buffer.fromCall(f, funcs, i) orelse continue;
            s.buffer = buffer;
            s.size = buffer.size;
        } else {
            if (op != .stack_alloc) continue;
            const slot = f.insts.get(i);
            if (slot.aux != none) continue;
            s.size = slot.lhs;
        }
        if (s.size < 64) continue;
        if (budget == 0) break;
        budget -= 1;
        var report: Report = .{};
        if (!try inspect(&s, f, scratch, program orelse &.{}, &report)) continue;
        try s.apply(f, a, scratch, report.cell_bytes);
        return true;
    }
    return false;
}

const std = @import("std");
const Allocator = std.mem.Allocator;
const ssa = @import("../ssa.zig");
const l1 = @import("../../l1_frontier.zig");
const Module = ssa.Module;
const NONE = ssa.NONE;

/// Returns a caller-owned old-to-new function map. NONE denotes a removed function.
/// Roots must include all external entry points. An empty list disables pruning.
pub fn pruneUnreachableFunctions(allocator: Allocator, module: *Module, roots: []const ssa.FnId) ![]ssa.FnId {
    const functions = module.functions.items;
    const remap = try allocator.alloc(ssa.FnId, functions.len);
    errdefer allocator.free(remap);
    if (roots.len == 0) {
        for (remap, 0..) |*id, i| id.* = @intCast(i);
        return remap;
    }
    @memset(remap, NONE);

    const Queue = struct {
        ids: []ssa.FnId,
        marks: []ssa.FnId,
        len: usize = 0,

        fn visit(self: *@This(), id: ssa.FnId) !void {
            if (id >= self.marks.len) return error.InvalidCallTarget;
            if (self.marks[id] != NONE) return;
            self.marks[id] = 0;
            self.ids[self.len] = id;
            self.len += 1;
        }
    };
    var queue = Queue{ .ids = try allocator.alloc(ssa.FnId, functions.len), .marks = remap };
    defer allocator.free(queue.ids);
    for (roots) |root| try queue.visit(root);

    const Slot = struct {
        off: u32,
        index: usize,

        fn find(next_unvisited: []usize, from: usize) usize {
            var root = from;
            while (next_unvisited[root] != root) root = next_unvisited[root];
            var i = from;
            while (i != root) {
                const next = next_unvisited[i];
                next_unvisited[i] = root;
                i = next;
            }
            return root;
        }

        fn less(_: void, a: @This(), b: @This()) bool {
            return a.off < b.off;
        }

        fn compare(off: u32, slot: @This()) std.math.Order {
            return std.math.order(off, slot.off);
        }
    };
    const entries = module.vtable_entries.items;
    const slots = try allocator.alloc(Slot, entries.len);
    defer allocator.free(slots);
    var referenced = try l1.DenseBitset.init(allocator, entries.len);
    defer referenced.deinit(allocator);
    for (entries, slots, 0..) |entry, *slot, i| slot.* = .{ .off = entry.rodata_offset, .index = i };
    std.mem.sortUnstable(Slot, slots, {}, Slot.less);
    const next_unvisited = try allocator.alloc(usize, slots.len + 1);
    defer allocator.free(next_unvisited);
    for (next_unvisited, 0..) |*next, i| next.* = i;

    const Address = struct { resolved: bool = false, offset: ?u64 = null };
    var addresses: std.ArrayListUnmanaged(Address) = .empty;
    defer addresses.deinit(allocator);
    var path: std.ArrayListUnmanaged(usize) = .empty;
    defer path.deinit(allocator);
    var head: usize = 0;
    while (head < queue.len) : (head += 1) {
        l1.FrontierPrefetch.prefetchBfsAhead(functions, queue.ids, head, queue.len);
        const func = &functions[queue.ids[head]];
        const insts = func.insts.slice();
        if (slots.len == 0) {
            var edges = @import("remap.zig").Edges{ .ops = insts.items(.op) };
            while (edges.next(true)) |i| try queue.visit(insts.items(.aux)[i]);
            continue;
        }
        addresses.clearRetainingCapacity();
        for (insts.items(.op), 0..) |op, i| switch (op) {
            .call, .fn_ptr => try queue.visit(insts.items(.aux)[i]),
            .str_ptr, .gep, .load8, .load32, .load64 => {
                const ops = insts.items(.op);
                const lhs = insts.items(.lhs);
                const rhs = insts.items(.rhs);
                const width: u64 = switch (op) {
                    .str_ptr => @max(rhs[i], 1),
                    .load32 => 4,
                    .load64 => 8,
                    else => 1,
                };
                // Track the actual byte address even beyond the literal's declared range.
                const is_load = op != .str_ptr and op != .gep;
                const base = if (is_load) lhs[i] else i;
                if (base >= ops.len) continue;
                var addr: u64 = if (is_load) rhs[i] else 0;
                if (ops[base] == .str_ptr) {
                    addr +%= lhs[base];
                } else {
                    if (ops[base] != .gep and ops[base] != .copy) continue;
                    // Memoize chains including non-rodata bases, independent of block order.
                    if (addresses.items.len == 0) {
                        try addresses.resize(allocator, ops.len);
                        @memset(addresses.items, .{});
                    }
                    var ptr = base;
                    while (ptr < ops.len and !addresses.items[ptr].resolved) {
                        addresses.items[ptr].resolved = true;
                        if (ops[ptr] == .str_ptr) {
                            addresses.items[ptr].offset = lhs[ptr];
                            break;
                        }
                        if (ops[ptr] == .gep) {
                            if (rhs[ptr] >= ops.len or ops[rhs[ptr]] != .const_u64) break;
                        } else if (ops[ptr] != .copy) break;
                        try path.append(allocator, ptr);
                        ptr = lhs[ptr];
                    }
                    var offset = if (ptr < ops.len) addresses.items[ptr].offset else null;
                    while (path.pop()) |node| {
                        if (offset) |*value| {
                            if (ops[node] == .gep) value.* +%= func.constValueAt(rhs[node]) *% insts.items(.aux)[node];
                        }
                        addresses.items[node].offset = offset;
                    }
                    addr +%= offset orelse continue;
                }
                if (addr > std.math.maxInt(u32)) continue;
                const off: u32 = @intCast(addr);
                const end = addr + width;
                // A four-byte slot starting up to three bytes earlier also overlaps.
                const start = std.sort.lowerBound(Slot, slots, off -| 3, Slot.compare);
                var cursor = Slot.find(next_unvisited, start);
                while (cursor < slots.len and slots[cursor].off < end) {
                    const slot = slots[cursor];
                    referenced.set(slot.index);
                    try queue.visit(entries[slot.index].callee);
                    next_unvisited[cursor] = Slot.find(next_unvisited, cursor + 1);
                    cursor = next_unvisited[cursor];
                }
            },
            else => {},
        };
    }

    // Finish all fallible work before moving ownership or rewriting edges.
    var live: ssa.FnId = 0;
    for (remap) |*id| {
        if (id.* == NONE) continue;
        id.* = live;
        live += 1;
    }
    if (live == functions.len and referenced.popCount() == entries.len) return remap;
    for (functions, remap) |*func, id| {
        if (id == NONE) {
            func.deinit(allocator);
            continue;
        }
        var edges = @import("remap.zig").Edges{ .ops = func.insts.items(.op) };
        while (edges.next(true)) |i| {
            const aux = &func.insts.items(.aux)[i];
            aux.* = remap[aux.*];
        }
        functions[id] = func.*;
    }
    module.functions.items.len = live;
    var kept: usize = 0;
    for (entries, 0..) |entry, index| {
        if (!referenced.get(index)) continue;
        entries[kept] = .{ .rodata_offset = entry.rodata_offset, .callee = remap[entry.callee] };
        kept += 1;
    }
    module.vtable_entries.items.len = kept;
    return remap;
}

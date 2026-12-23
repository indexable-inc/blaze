const std = @import("std");
const Allocator = std.mem.Allocator;
const ssa = @import("../ssa/mod.zig");
const l1 = @import("../../l1_frontier.zig");
const Module = ssa.Module;
const NONE = ssa.NONE;

const pool = @import("../../fast/work_pool.zig");
const poly = @import("poly_dedup.zig");

// Resolve address chains once per body, before the serial graph walk.
// Only the walk may mark a function reachable or pin an address.
const Ref = union(enum) {
    call: u32,
    pointer: u32,
    span: struct { off: u32, width: u32 },
};
const Row = struct { refs: []const Ref, key: u64 };
const Lane = struct {
    arena: std.heap.ArenaAllocator,
    addresses: std.ArrayListUnmanaged(struct { resolved: bool = false, offset: ?u64 = null }) = .empty,
    path: std.ArrayListUnmanaged(usize) = .empty,
    has_slots: bool,
    failure: ?error{OutOfMemory} = null,

    fn scan(self: *Lane, func: *const ssa.Function) !Row {
        const a = self.arena.allocator();
        const insts = func.insts.slice();
        var refs: std.ArrayListUnmanaged(Ref) = .empty;
        self.addresses.clearRetainingCapacity();
        if (func.machine) |m| for (m.refs) |r| try refs.append(a, switch (r.kind) {
            .call => |id| .{ .call = id },
            .function => |id| .{ .pointer = id },
            .rodata => |off| .{ .span = .{ .off = off, .width = 1 } },
            .global, .external => continue,
        });
        for (insts.items(.op), 0..) |op, i| switch (op) {
            .call, .fn_ptr => try refs.append(a, if (op == .call) .{ .call = insts.items(.aux)[i] } else .{ .pointer = insts.items(.aux)[i] }),
            .str_ptr, .gep, .load8, .load16, .load32, .load64, .load128 => {
                if (!self.has_slots) continue;
                const ops = insts.items(.op);
                const lhs = insts.items(.lhs);
                const rhs = insts.items(.rhs);
                const width: u64 = switch (op) {
                    .str_ptr => @max(rhs[i], 1),
                    .load16 => 2,
                    .load32 => 4,
                    .load64 => 8,
                    .load128 => 16,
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
                    if (self.addresses.items.len == 0) {
                        try self.addresses.resize(a, ops.len);
                        @memset(self.addresses.items, .{});
                    }
                    var ptr = base;
                    while (ptr < ops.len and !self.addresses.items[ptr].resolved) {
                        self.addresses.items[ptr].resolved = true;
                        if (ops[ptr] == .str_ptr) {
                            self.addresses.items[ptr].offset = lhs[ptr];
                            break;
                        }
                        if (ops[ptr] == .gep) {
                            if (rhs[ptr] >= ops.len or ops[rhs[ptr]] != .const_u64) break;
                        } else if (ops[ptr] != .copy) break;
                        try self.path.append(a, ptr);
                        ptr = lhs[ptr];
                    }
                    var offset = if (ptr < ops.len) self.addresses.items[ptr].offset else null;
                    while (self.path.pop()) |node| {
                        if (offset) |*value| {
                            if (ops[node] == .gep) value.* +%= func.constValueAt(rhs[node]) *% insts.items(.aux)[node];
                        }
                        self.addresses.items[node].offset = offset;
                    }
                    addr +%= offset orelse continue;
                }
                if (addr > std.math.maxInt(u32)) continue;
                const off: u32 = @intCast(addr);
                try refs.append(a, .{ .span = .{ .off = off, .width = @intCast(width) } });
            },
            else => {},
        };
        var hash: u64 = func.blocks.items.len;
        inline for (.{ .op, .aux, .lhs, .rhs }) |field| {
            hash = std.hash.Wyhash.hash(hash, std.mem.sliceAsBytes(insts.items(field)));
        }
        return .{ .refs = refs.items, .key = hash };
    }
};

const Scan = struct {
    functions: []const ssa.Function,
    lanes: []Lane,
    rows: []Row,
    fn run(self: *Scan, i: usize, wc: *pool.WorkerCtx) void {
        const lane = &self.lanes[wc.worker_id];
        if (lane.failure != null) return;
        self.rows[i] = lane.scan(&self.functions[i]) catch |err| {
            lane.failure = err;
            return;
        };
    }
};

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
    if (module.personality) |id| try queue.visit(id);
    // Nothing here follows data, so whatever it names stays.
    for (module.data_pointers.items) |p| if (p.target == .function) try queue.visit(p.target.function);
    for (module.definitions.items) |d| if (d.at == .code) try queue.visit(d.at.code.function);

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

    const lease = if (functions.len >= 512) try pool.acquireSharedPool() else null;
    defer if (lease) |l| l.release();
    const team = if (lease) |l| l.pool else null;
    const lanes = try allocator.alloc(Lane, if (team) |t| t.threadCount() else 1);
    defer allocator.free(lanes);
    for (lanes) |*lane| lane.* = .{ .arena = .init(std.heap.smp_allocator), .has_slots = slots.len != 0 };
    defer for (lanes) |*lane| lane.arena.deinit();
    const rows = try allocator.alloc(Row, functions.len);
    defer allocator.free(rows);
    var scan = Scan{ .functions = functions, .lanes = lanes, .rows = rows };
    if (team) |t| {
        t.parallelForSteal(rows.len, &scan, Scan.run);
        for (lanes) |lane| if (lane.failure) |err| return err;
    } else {
        for (functions, rows) |*f, *row| row.* = try lanes[0].scan(f);
    }
    const pinned = try allocator.alloc(bool, functions.len);
    defer allocator.free(pinned);
    @memset(pinned, false);
    for (roots) |root| pinned[root] = true;
    if (module.personality) |id| pinned[id] = true;
    for (module.data_pointers.items) |p| if (p.target == .function) {
        pinned[p.target.function] = true;
    };
    const Marks = struct {
        slots: []const Slot,
        next_unvisited: []usize,
        entries: @TypeOf(entries),
        referenced: *l1.DenseBitset,
        pinned: []bool,
        queue: *Queue,

        /// Keeps the functions of every slot that overlaps these bytes.
        fn span(m: @This(), off: u32, width: u32) !void {
            const list = m.slots;
            const end = @as(u64, off) + width;
            if (list.len == 0 or off > list[list.len - 1].off +| 3 or end <= list[0].off) return;
            // A four-byte slot starting up to three bytes earlier also overlaps.
            const start = std.sort.lowerBound(Slot, list, off -| 3, Slot.compare);
            var cursor = Slot.find(m.next_unvisited, start);
            while (cursor < list.len and list[cursor].off < end) {
                const slot = list[cursor];
                m.referenced.set(slot.index);
                try m.queue.visit(m.entries[slot.index].callee);
                m.pinned[m.entries[slot.index].callee] = true;
                m.next_unvisited[cursor] = Slot.find(m.next_unvisited, cursor + 1);
                cursor = m.next_unvisited[cursor];
            }
        }
    };
    const marks: Marks = .{ .slots = slots, .next_unvisited = next_unvisited, .entries = entries, .referenced = &referenced, .pinned = pinned, .queue = &queue };
    for (module.data_pointers.items) |p| if (p.tables.len != 0) try marks.span(p.tables.offset, p.tables.len);
    var head: usize = 0;
    while (head < queue.len) : (head += 1) {
        for (rows[queue.ids[head]].refs) |ref| switch (ref) {
            .call => |id| try queue.visit(id),
            .pointer => |id| {
                try queue.visit(id);
                pinned[id] = true;
            },
            .span => |span| try marks.span(span.off, span.width),
        };
    }

    // Dedup compares original IDs. The live-owner map is injective
    // before folding, so pruning cannot change equality of retained bodies.
    const keys = try allocator.alloc(u64, rows.len);
    defer allocator.free(keys);
    for (keys, rows) |*key, row| key.* = row.key;
    const aliases = try poly.foldReachable(allocator, module, pinned, keys, remap, team);
    defer allocator.free(aliases);
    var kept: usize = 0;
    for (entries, 0..) |entry, index| {
        if (!referenced.get(index)) continue;
        entries[kept] = .{ .rodata_offset = entry.rodata_offset, .callee = aliases[entry.callee] };
        kept += 1;
    }
    module.vtable_entries.items.len = kept;
    if (module.personality) |*id| id.* = aliases[id.*];
    for (module.data_pointers.items) |*p| if (p.target == .function) {
        p.target.function = aliases[p.target.function];
    };
    for (module.definitions.items) |*d| if (d.at == .code) {
        d.at.code.function = aliases[d.at.code.function];
    };
    return remap;
}

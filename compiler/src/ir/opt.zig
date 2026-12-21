//! Fast Dominator-Scoped `aegraph` Optimizer (GVN / CSE / Constant Folding /
//! Algebraic Simplification / Strength Reduction / DCE / Small-Fn Inlining)
//! and Rattle-Style `O(n)` Linear SSA Validator.

const std = @import("std");
const l1 = @import("../l1_frontier.zig");

pub const DomInfo = @import("opt/dom.zig").DomInfo;
pub const computeDominators = @import("opt/dom.zig").computeDominators;
pub const ValidateError = @import("opt/validate.zig").ValidateError;
pub const validateFunc = @import("opt/validate.zig").validateFunc;
pub const validateModule = @import("opt/validate.zig").validateModule;
const ssa = @import("ssa.zig");
const poly = @import("opt/poly_dedup.zig");

const pool = @import("../fast/work_pool.zig");

// Demand lowering usually emits only reachable functions. Prove that
// directly, using literal spans as a lower bound on vtable references.
// When indirect address arithmetic matters, use the full pruning analysis.
fn allReachable(a: std.mem.Allocator, module: *const ssa.Module, roots: []const ssa.FnId, edges: []const []u32) !?[]ssa.FnId {
    const functions = module.functions.items;
    const entries = module.vtable_entries.items;
    if (edges.len == 0 or entries.len == 0) return null;
    const Queue = struct {
        ids: []ssa.FnId,
        map: []ssa.FnId,
        len: usize = 0,
        fn add(q: *@This(), id: ssa.FnId) !void {
            if (id >= q.map.len) return error.InvalidCallTarget;
            if (q.map[id] != ssa.NONE) return;
            q.map[id] = id;
            q.ids[q.len] = id;
            q.len += 1;
        }
    };
    const ids = try a.alloc(ssa.FnId, functions.len);
    defer a.free(ids);
    const map = try a.alloc(ssa.FnId, functions.len);
    errdefer a.free(map);
    @memset(map, ssa.NONE);
    var queue = Queue{ .ids = ids, .map = map };
    for (roots) |root| try queue.add(root);
    const by_offset = struct {
        fn less(_: void, x: ssa.VtableEntry, y: ssa.VtableEntry) bool {
            return x.rodata_offset < y.rodata_offset;
        }
        fn compare(off: u32, entry: ssa.VtableEntry) std.math.Order {
            return std.math.order(off, entry.rodata_offset);
        }
    };
    const slots = try a.dupe(ssa.VtableEntry, entries);
    defer a.free(slots);
    std.mem.sortUnstable(ssa.VtableEntry, slots, {}, by_offset.less);
    var remaining = slots.len;
    var head: usize = 0;
    while (head < queue.len) : (head += 1) {
        const insts = functions[ids[head]].insts.slice();
        for (edges[ids[head]]) |i| switch (insts.items(.op)[i]) {
            .call, .fn_ptr => try queue.add(insts.items(.aux)[i]),
            .str_ptr => {
                if (remaining == 0) continue;
                const start = insts.items(.lhs)[i];
                const end = @as(u64, start) + @max(1, insts.items(.rhs)[i]);
                if (start > slots[slots.len - 1].rodata_offset or end <= slots[0].rodata_offset) continue;
                var j = std.sort.lowerBound(ssa.VtableEntry, slots, start, by_offset.compare);
                while (j < slots.len and slots[j].rodata_offset < end) : (j += 1) {
                    if (slots[j].callee == ssa.NONE) break;
                    try queue.add(slots[j].callee);
                    slots[j].callee = ssa.NONE;
                    remaining -= 1;
                }
            },
            else => unreachable,
        };
    }
    if (queue.len == functions.len and remaining == 0) return map;
    a.free(map);
    return null;
}

/// Compact the closed graph while every external handle is still available.
/// The returned map describes surviving owners, including all named roots.
pub fn pruneUnreachableFunctions(a: std.mem.Allocator, module: *ssa.Module, roots: []const ssa.FnId) ![]ssa.FnId {
    const input = module.functions.items;
    if (input.len < 2 or roots.len == 0) return @import("opt/prune.zig").pruneUnreachableFunctions(a, module, roots);
    const fingerprints = try a.alloc(u64, input.len);
    defer a.free(fingerprints);
    // Collect the sparse reachability frontier in the same parallel pass
    // that reads instruction columns. Each row owns disjoint scratch.
    const edges = try a.alloc([]u32, if (input.len >= 512 and module.vtable_entries.items.len != 0) input.len else 0);
    defer a.free(edges);
    var count: usize = 0;
    if (edges.len != 0) for (input) |*f| {
        count = try std.math.add(usize, count, f.insts.len);
    };
    const space = try a.alloc(u32, count);
    defer a.free(space);
    var cursor: usize = 0;
    for (edges, 0..) |*row, i| {
        row.* = space[cursor..][0..input[i].insts.len];
        cursor += row.len;
    }
    const Filter = struct {
        functions: []const ssa.Function,
        keys: []u64,
        edges: [][]u32,
        fn run(self: *@This(), i: usize, _: *pool.WorkerCtx) void {
            const f = &self.functions[i];
            self.keys[i] = fingerprint(f);
            if (self.edges.len == 0) return;
            const row = self.edges[i];
            var n: usize = 0;
            for (f.insts.items(.op), 0..) |op, j| switch (op) {
                .call, .fn_ptr, .str_ptr => {
                    row[n] = @intCast(j);
                    n += 1;
                },
                else => {},
            };
            self.edges[i] = row[0..n];
        }
        fn fingerprint(f: *const ssa.Function) u64 {
            const insts = f.insts.slice();
            var hash: u64 = f.blocks.items.len;
            inline for (.{ .op, .aux, .lhs, .rhs }) |field| {
                hash = std.hash.Wyhash.hash(hash, std.mem.sliceAsBytes(insts.items(field)));
            }
            return hash;
        }
    };
    if (input.len >= 512) {
        const lease = try pool.acquireSharedPool();
        defer lease.release();
        var filter = Filter{ .functions = input, .keys = fingerprints, .edges = edges };
        lease.pool.parallelForSteal(input.len, &filter, Filter.run);
    } else {
        for (input, fingerprints) |*f, *key| key.* = Filter.fingerprint(f);
    }
    const map = try allReachable(a, module, roots, edges) orelse try @import("opt/prune.zig").pruneUnreachableFunctions(a, module, roots);
    errdefer a.free(map);
    const funcs = module.functions.items;
    if (funcs.len < 2) return map;
    // Pruning is injective on retained IDs, so equality of call targets
    // survives stable compaction. Move the fingerprints along with owners.
    if (map.len != funcs.len) for (map, 0..) |id, i| {
        if (id != ssa.NONE) fingerprints[id] = fingerprints[i];
    };
    const keys = fingerprints[0..funcs.len];

    // Only repeated instruction streams need full body hashing. Collisions
    // merely admit extra candidates to poly's exact column comparison.
    const pins = try a.alloc(ssa.FnId, roots.len + funcs.len);
    defer a.free(pins);
    for (roots, 0..) |root, i| pins[i] = map[root];
    var n = roots.len;
    var counts: std.AutoHashMapUnmanaged(u64, bool) = .empty;
    defer counts.deinit(a);
    try counts.ensureTotalCapacity(a, @intCast(funcs.len));

    for (keys) |key| {
        const entry = counts.getOrPutAssumeCapacity(key);
        entry.value_ptr.* = entry.found_existing;
    }
    if (counts.count() == funcs.len) return map;
    for (keys, 0..) |key, i| {
        if (counts.get(key).?) continue;
        pins[n] = @intCast(i);
        n += 1;
    }
    const result = try poly.deduplicateModule(a, module, .{ .roots = pins[0..n] });
    defer result.deinit(a);
    if (result.folded == 0) return map;

    // A folded body's calls were redirected internally. Returning its alias
    // here would overwrite the canonical owner's dirty bit and debug origin.
    var next: ssa.FnId = 0;
    for (map) |*id| {
        if (id.* == ssa.NONE) continue;
        const dest = result.aliases[id.*];
        id.* = if (dest < next) ssa.NONE else dest;
        if (dest == next) next += 1;
    }
    return map;
}
pub const orderHotColdBlocks = @import("opt/dce_layout.zig").orderHotColdBlocks;
pub const inlineSmallFunctions = @import("opt/inliner.zig").inlineSmallFunctions;
pub const OptStats = @import("opt/driver.zig").OptStats;
pub const optimizeFunc = @import("opt/driver.zig").optimizeFunc;
pub const optimizeFuncDev = @import("opt/driver.zig").optimizeFuncDev;
pub const OptLevel = @import("opt/driver.zig").OptLevel;
pub const OptimizeOptions = @import("opt/driver.zig").OptimizeOptions;
pub const optimizeModule = @import("opt/driver.zig").optimizeModule;
pub const optimizeModuleWithOptions = @import("opt/driver.zig").optimizeModuleWithOptions;

test {
    std.testing.refAllDecls(l1);
    _ = @import("opt/tests.zig");
}

test "closed graph compaction preserves root and canonical metadata positions" {
    const a = std.testing.allocator;
    var module: ssa.Module = .{};
    defer module.deinit(a);
    for (0..5) |i| {
        var b = try ssa.SsaBuilder.init(a, "instance", &.{}, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        if (i == 4) {
            const left = try b.call(1, .u64, &.{});
            const right = try b.call(2, .u64, &.{});
            try b.ret(try b.add(left, right));
        } else try b.ret(try b.constU64(21));
        var f = try b.finish();
        errdefer f.deinit(a);
        _ = try module.addFunction(a, f);
    }
    const map = try pruneUnreachableFunctions(a, &module, &.{ 3, 4 });
    defer a.free(map);
    try std.testing.expectEqualSlices(ssa.FnId, &.{ ssa.NONE, 0, ssa.NONE, 1, 2 }, map);
    const caller = &module.functions.items[2];
    for (caller.insts.items(.op), caller.insts.items(.aux)) |op, target| {
        if (op == .call) try std.testing.expectEqual(0, target);
    }
}

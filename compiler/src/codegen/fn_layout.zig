//! HFSort / Call-Chain Clustering (`C^3`, Ottoni & Maher CGO 2017) function layout.
//! Separates cold functions to the tail of `.text` and packs hot caller-callee chains
//! into cache-sized clusters ordered by call density (calls per byte).
const std = @import("std");
const ssa = @import("../ir/ssa/mod.zig");
const Bitset = @import("../fast/bitset.zig").Bitset;
const Allocator = std.mem.Allocator;
const assert = std.debug.assert;
const mem = std.mem;
const NONE = ssa.NONE;

pub const default_max_cluster_bytes: u32 = 8192;
pub const max_density_ratio: u64 = 8;
const max_cold_passes: usize = 8;
const max_weight: u64 = 1 << 48;

pub const Options = struct {
    max_cluster_bytes: u32 = default_max_cluster_bytes,
};

/// Returns a deterministic permutation of `0..fn_sizes.len` placing hot call-chain
/// clusters first (by descending call density), cold functions at the tail, and
/// empty/absent functions last.
pub fn order(scratch: Allocator, module: *const ssa.Module, fn_sizes: []const u32) Allocator.Error![]u32 {
    return orderWithOptions(scratch, module, fn_sizes, .{});
}

pub fn orderWithOptions(
    scratch: Allocator,
    module: *const ssa.Module,
    fn_sizes: []const u32,
    opts: Options,
) Allocator.Error![]u32 {
    const count = module.functions.items.len;
    assert(fn_sizes.len == count);
    assert(opts.max_cluster_bytes > 0);
    const result = try scratch.alloc(u32, count);
    if (count <= 2) {
        for (result, 0..) |*slot, i| slot.* = @intCast(i);
        return result;
    }

    var cold = try Bitset.init(scratch, count);
    var addr_taken = try Bitset.init(scratch, count);
    try classifyCold(scratch, module, fn_sizes, &cold, &addr_taken);

    var any_profile = false;
    for (module.functions.items) |*f| {
        if (f.profile_count != 0) {
            any_profile = true;
            break;
        }
    }

    const best_caller = try scratch.alloc(u32, count);
    const best_weight = try scratch.alloc(u64, count);
    const samples = try scratch.alloc(u64, count);
    @memset(best_caller, NONE);
    @memset(best_weight, 0);
    @memset(samples, 0);

    try buildCallWeights(scratch, module, fn_sizes, cold, addr_taken, any_profile, best_caller, best_weight, samples);
    try clusterAndEmit(scratch, count, fn_sizes, cold, best_caller, samples, opts.max_cluster_bytes, result);
    return result;
}

fn markAddressTaken(module: *const ssa.Module, count: usize, addr_taken: *Bitset) void {
    if (module.entries) |entries| {
        for (entries) |id| if (id < count) addr_taken.set(id);
    }
    for (module.exports) |exp| if (exp.function < count) addr_taken.set(exp.function);
    for (module.definitions.items) |def| switch (def.at) {
        .code => |c| if (c.function < count) addr_taken.set(c.function),
        .global => {},
    };
    for (module.data_pointers.items) |dp| switch (dp.target) {
        .function => |id| if (id < count) addr_taken.set(id),
        else => {},
    };
    for (module.vtable_entries.items) |ve| if (ve.callee < count) addr_taken.set(ve.callee);
    for (module.functions.items) |*f| {
        if (f.machine) |machine| {
            for (machine.refs) |ref| switch (ref.kind) {
                .function => |id| if (id < count) addr_taken.set(id),
                else => {},
            };
            continue;
        }
        const ops = f.insts.items(.op);
        const auxs = f.insts.items(.aux);
        for (ops, auxs) |op, aux| {
            if (op == .fn_ptr and aux < count) addr_taken.set(aux);
        }
    }
}

fn isColdBlockIn(f: *const ssa.Function, blk_idx: usize, cold: Bitset) bool {
    const blk = f.blocks.items[blk_idx];
    if (blk.inst_end <= blk.inst_start) return false;
    if (f.isRare(@intCast(blk_idx))) return true;
    const ops = f.insts.items(.op);
    const auxs = f.insts.items(.aux);
    if (ops[blk.inst_end - 1] == .trap) return true;
    for (blk.inst_start..blk.inst_end) |i| {
        if (ops[i] == .syscall and auxs[i] == 1) return true;
        if (ops[i] == .call and auxs[i] < cold.bit_len and cold.get(auxs[i])) return true;
    }
    return false;
}

fn classifyCold(
    scratch: Allocator,
    module: *const ssa.Module,
    fn_sizes: []const u32,
    cold: *Bitset,
    addr_taken: *Bitset,
) Allocator.Error!void {
    const funcs = module.functions.items;
    const count = funcs.len;
    assert(fn_sizes.len == count);
    assert(cold.bit_len == count);
    markAddressTaken(module, count, addr_taken);

    if (module.personality) |pid| {
        if (pid < count and funcs[pid].profile_count == 0) cold.set(pid);
    }
    for (funcs, fn_sizes, 0..) |*f, size, i| {
        if (size == 0 or f.profile_count != 0) continue;
        if (f.attrs.cold or f.attrs.noreturn_) cold.set(i);
    }
    for (funcs, fn_sizes, 0..) |*f, size, i| {
        if (size == 0 or f.profile_count != 0 or cold.get(i)) continue;
        if (f.machine == null and f.blocks.items.len != 0 and isColdBlockIn(f, 0, cold.*)) {
            cold.set(i);
        }
    }

    const has_hot_caller = try scratch.alloc(bool, count);
    const has_cold_caller = try scratch.alloc(bool, count);

    // Propagate coldness to non-address-taken callees reached only from cold functions or cold blocks.
    for (0..max_cold_passes) |_| {
        @memset(has_hot_caller, false);
        @memset(has_cold_caller, false);
        for (funcs, fn_sizes, 0..) |*f, size, u| {
            if (size == 0) continue;
            const caller_cold = cold.get(u);
            if (f.machine) |machine| {
                for (machine.refs) |ref| switch (ref.kind) {
                    .call => |v| {
                        if (v >= count or v == u) continue;
                        if (caller_cold) has_cold_caller[v] = true else has_hot_caller[v] = true;
                    },
                    else => {},
                };
                continue;
            }
            const ops = f.insts.items(.op);
            const auxs = f.insts.items(.aux);
            for (f.blocks.items, 0..) |blk, b_idx| {
                const site_cold = caller_cold or isColdBlockIn(f, b_idx, cold.*);
                for (blk.inst_start..blk.inst_end) |idx| {
                    if (ops[idx] != .call) continue;
                    const v = auxs[idx];
                    if (v >= count or v == u) continue;
                    if (site_cold) has_cold_caller[v] = true else has_hot_caller[v] = true;
                }
            }
        }
        var changed = false;
        for (funcs, fn_sizes, 0..) |*f, size, v| {
            if (size == 0 or cold.get(v) or addr_taken.get(v) or f.profile_count != 0) continue;
            if (has_cold_caller[v] and !has_hot_caller[v]) {
                cold.set(v);
                changed = true;
            }
        }
        if (!changed) break;
    }
}

fn loopWeight(depth: u32) u64 {
    return switch (@min(depth, 5)) {
        0 => 1,
        1 => 10,
        2 => 100,
        3 => 1000,
        4 => 10_000,
        else => 100_000,
    };
}

fn buildCallWeights(
    scratch: Allocator,
    module: *const ssa.Module,
    fn_sizes: []const u32,
    cold: Bitset,
    addr_taken: Bitset,
    any_profile: bool,
    best_caller: []u32,
    best_weight: []u64,
    samples: []u64,
) Allocator.Error!void {
    const funcs = module.functions.items;
    const count = funcs.len;
    assert(best_caller.len == count);
    assert(samples.len == count);

    var max_blocks: usize = 0;
    for (funcs, fn_sizes, 0..) |*f, size, u| {
        if (size != 0 and !cold.get(u) and f.machine == null) {
            max_blocks = @max(max_blocks, f.blocks.items.len);
        }
    }
    const work = try scratch.alloc(ssa.BlockId, max_blocks);
    const depths = try scratch.alloc(u32, max_blocks);

    // Dense per-callee accumulator reset only on touched targets: O(deg(u)) per caller.
    const edge_weights = try scratch.alloc(u64, count);
    @memset(edge_weights, 0);
    var targets: std.ArrayListUnmanaged(u32) = .empty;

    for (funcs, fn_sizes, 0..) |*f, size, u| {
        if (size == 0 or cold.get(u)) continue;
        targets.clearRetainingCapacity();

        const caller_scale: u64 = if (any_profile) @max(@as(u64, 1), @min(f.profile_count, 1 << 30)) else 1;
        if (f.machine) |machine| {
            for (machine.refs) |ref| switch (ref.kind) {
                .call => |v| {
                    if (v >= count or v == u or fn_sizes[v] == 0 or cold.get(v)) continue;
                    const callee_scale: u64 = if (any_profile)
                        @max(@as(u64, 1), @min(funcs[v].profile_count, 1 << 30))
                    else
                        1;
                    const w = @min(max_weight, @min(caller_scale, callee_scale));
                    try addEdge(scratch, edge_weights, &targets, v, w);
                },
                else => {},
            };
        } else {
            const n_blocks = f.blocks.items.len;
            if (n_blocks > 1) {
                try ssa.loopDepths(scratch, f, work[0..n_blocks], depths[0..n_blocks]);
            } else if (n_blocks == 1) {
                depths[0] = 0;
            }
            const ops = f.insts.items(.op);
            const auxs = f.insts.items(.aux);
            for (f.blocks.items, 0..) |blk, b_idx| {
                if (isColdBlockIn(f, b_idx, cold)) continue;
                const site_base = loopWeight(depths[b_idx]);
                for (blk.inst_start..blk.inst_end) |idx| {
                    if (ops[idx] != .call) continue;
                    const v = auxs[idx];
                    if (v >= count or v == u or fn_sizes[v] == 0 or cold.get(v)) continue;
                    const scale: u64 = if (any_profile)
                        @min(caller_scale, @max(@as(u64, 1), @min(funcs[v].profile_count, 1 << 30)))
                    else
                        1;
                    const w = @min(max_weight, site_base *| scale);
                    try addEdge(scratch, edge_weights, &targets, v, w);
                }
            }
        }

        for (targets.items) |v| {
            const w = edge_weights[v];
            edge_weights[v] = 0;
            samples[v] = @min(max_weight, samples[v] +| w);
            if (w > best_weight[v] or (w == best_weight[v] and u < best_caller[v])) {
                best_weight[v] = w;
                best_caller[v] = @intCast(u);
            }
        }
    }

    for (funcs, fn_sizes, 0..) |*f, size, i| {
        if (size == 0 or cold.get(i)) continue;
        if (any_profile) {
            samples[i] = @max(samples[i], @min(max_weight, f.profile_count));
        }
        if (samples[i] == 0 and addr_taken.get(i)) samples[i] = 1;
    }
}

fn addEdge(
    scratch: Allocator,
    edge_weights: []u64,
    targets: *std.ArrayListUnmanaged(u32),
    callee: u32,
    weight: u64,
) Allocator.Error!void {
    assert(weight > 0);
    if (edge_weights[callee] == 0) {
        edge_weights[callee] = weight;
        try targets.append(scratch, callee);
    } else {
        edge_weights[callee] = @min(max_weight, edge_weights[callee] +| weight);
    }
}

fn findCluster(parent: []u32, id_in: u32) u32 {
    var root = id_in;
    var steps: usize = 0;
    while (parent[root] != root) : (steps += 1) {
        assert(steps < parent.len);
        root = parent[root];
    }
    var cur = id_in;
    while (parent[cur] != root) {
        const next = parent[cur];
        parent[cur] = root;
        cur = next;
    }
    return root;
}

const ClusterState = struct {
    parent: []u32,
    head: []u32,
    tail: []u32,
    next_fn: []u32,
    size_bytes: []u32,
    calls: []u64,
    alive: []bool,
};

fn mergeC3Clusters(
    state: ClusterState,
    hot_ids: []const u32,
    best_caller: []const u32,
    max_cluster_bytes: u32,
) void {
    assert(max_cluster_bytes > 0);
    // C^3: greedily attach each hot callee's cluster onto its hottest caller's cluster.
    for (hot_ids) |v| {
        const pred = best_caller[v];
        if (pred == NONE) continue;
        const dst = findCluster(state.parent, pred);
        const src = findCluster(state.parent, v);
        if (dst == src) continue;
        const merged_size = @as(u64, state.size_bytes[dst]) + state.size_bytes[src];
        if (merged_size > max_cluster_bytes) continue;
        const merged_calls: u128 = @as(u128, state.calls[dst]) + state.calls[src];
        if (state.calls[src] != 0 and
            merged_calls * state.size_bytes[src] * max_density_ratio < @as(u128, state.calls[src]) * merged_size)
        {
            continue;
        }
        state.next_fn[state.tail[dst]] = state.head[src];
        state.tail[dst] = state.tail[src];
        state.size_bytes[dst] = @intCast(merged_size);
        state.calls[dst] = @min(max_weight, state.calls[dst] +| state.calls[src]);
        state.parent[src] = dst;
        state.alive[src] = false;
    }
}

fn emitClusters(
    scratch: Allocator,
    state: ClusterState,
    hot_ids: []const u32,
    fn_sizes: []const u32,
    cold: Bitset,
    result: []u32,
) Allocator.Error!void {
    const count = fn_sizes.len;
    assert(result.len == count);
    const clusters = try scratch.alloc(u32, hot_ids.len);
    var cluster_count: usize = 0;
    for (hot_ids) |id| {
        if (state.alive[id]) {
            clusters[cluster_count] = id;
            cluster_count += 1;
        }
    }
    const ClusterCtx = struct {
        calls: []const u64,
        sizes: []const u32,
        heads: []const u32,

        fn lessThan(ctx: @This(), a: u32, b: u32) bool {
            const lhs: u128 = @as(u128, ctx.calls[a]) * @max(@as(u32, 1), ctx.sizes[b]);
            const rhs: u128 = @as(u128, ctx.calls[b]) * @max(@as(u32, 1), ctx.sizes[a]);
            if (lhs != rhs) return lhs > rhs;
            return ctx.heads[a] < ctx.heads[b];
        }
    };
    mem.sort(
        u32,
        clusters[0..cluster_count],
        ClusterCtx{ .calls = state.calls, .sizes = state.size_bytes, .heads = state.head },
        ClusterCtx.lessThan,
    );

    var cursor: usize = 0;
    for (clusters[0..cluster_count]) |root| {
        var cur = state.head[root];
        var steps: usize = 0;
        while (cur != NONE) : (steps += 1) {
            assert(steps < count);
            assert(cursor < count);
            result[cursor] = cur;
            cursor += 1;
            cur = state.next_fn[cur];
        }
    }
    for (0..count) |i| {
        if (fn_sizes[i] != 0 and cold.get(i)) {
            result[cursor] = @intCast(i);
            cursor += 1;
        }
    }
    for (0..count) |i| {
        if (fn_sizes[i] == 0) {
            result[cursor] = @intCast(i);
            cursor += 1;
        }
    }
    assert(cursor == count);
}

fn clusterAndEmit(
    scratch: Allocator,
    count: usize,
    fn_sizes: []const u32,
    cold: Bitset,
    best_caller: []const u32,
    samples: []const u64,
    max_cluster_bytes: u32,
    result: []u32,
) Allocator.Error!void {
    assert(result.len == count);
    assert(max_cluster_bytes > 0);
    const state: ClusterState = .{
        .parent = try scratch.alloc(u32, count),
        .head = try scratch.alloc(u32, count),
        .tail = try scratch.alloc(u32, count),
        .next_fn = try scratch.alloc(u32, count),
        .size_bytes = try scratch.alloc(u32, count),
        .calls = try scratch.alloc(u64, count),
        .alive = try scratch.alloc(bool, count),
    };
    const hot_ids = try scratch.alloc(u32, count);
    var hot_count: usize = 0;
    for (0..count) |i| {
        const id: u32 = @intCast(i);
        state.parent[i] = id;
        state.head[i] = id;
        state.tail[i] = id;
        state.next_fn[i] = NONE;
        state.size_bytes[i] = fn_sizes[i];
        state.calls[i] = samples[i];
        const is_hot = fn_sizes[i] != 0 and !cold.get(i);
        state.alive[i] = is_hot;
        if (is_hot) {
            hot_ids[hot_count] = id;
            hot_count += 1;
        }
    }
    const HotCtx = struct {
        samples: []const u64,

        fn lessThan(ctx: @This(), a: u32, b: u32) bool {
            if (ctx.samples[a] != ctx.samples[b]) return ctx.samples[a] > ctx.samples[b];
            return a < b;
        }
    };
    mem.sort(u32, hot_ids[0..hot_count], HotCtx{ .samples = samples }, HotCtx.lessThan);
    mergeC3Clusters(state, hot_ids[0..hot_count], best_caller, max_cluster_bytes);
    try emitClusters(scratch, state, hot_ids[0..hot_count], fn_sizes, cold, result);
}

test "fn_layout clusters hot caller-callee chains and moves cold functions to the tail" {
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var m: ssa.Module = .{};

    // 0: explicit cold/noreturn panic stub
    var f0 = try ssa.SsaBuilder.init(a, "abort_stub", &.{}, .u64);
    f0.switchToBlock(try f0.createBlock());
    try f0.trap();
    var panic_fn = try f0.finish();
    panic_fn.attrs.noreturn_ = true;
    _ = try m.addFunction(a, panic_fn);

    // 1: cold-only helper (only called from trap block in fn 2)
    var f1 = try ssa.SsaBuilder.init(a, "format_error", &.{}, .u64);
    f1.switchToBlock(try f1.createBlock());
    try f1.ret(try f1.constU64(1));
    _ = try m.addFunction(a, try f1.finish());

    // 2: hot driver calling fn 4 in a loop and fn 1 in a trap block
    var f2 = try ssa.SsaBuilder.init(a, "driver", &.{.u64}, .u64);
    const entry = try f2.createBlock();
    const head = try f2.createBlock();
    const bad = try f2.createBlock();
    const exit = try f2.createBlock();
    f2.switchToBlock(entry);
    const n = try f2.param(0);
    try f2.branch(n, head, bad);
    f2.switchToBlock(head);
    _ = try f2.call(4, .u64, &.{n});
    try f2.branch(n, head, exit);
    f2.switchToBlock(bad);
    _ = try f2.call(1, .u64, &.{});
    try f2.trap();
    f2.switchToBlock(exit);
    try f2.ret(n);
    _ = try m.addFunction(a, try f2.finish());

    // 3: explicit cold helper
    var f3 = try ssa.SsaBuilder.init(a, "rare_helper", &.{}, .u64);
    f3.switchToBlock(try f3.createBlock());
    try f3.ret(try f3.constU64(3));
    var cold_fn = try f3.finish();
    cold_fn.attrs.cold = true;
    _ = try m.addFunction(a, cold_fn);

    // 4: hot middle calling fn 5
    var f4 = try ssa.SsaBuilder.init(a, "middle", &.{.u64}, .u64);
    f4.switchToBlock(try f4.createBlock());
    try f4.ret(try f4.call(5, .u64, &.{try f4.param(0)}));
    _ = try m.addFunction(a, try f4.finish());

    // 5: hot leaf
    var f5 = try ssa.SsaBuilder.init(a, "leaf", &.{.u64}, .u64);
    f5.switchToBlock(try f5.createBlock());
    try f5.ret(try f5.param(0));
    _ = try m.addFunction(a, try f5.finish());

    const sizes = [_]u32{ 64, 128, 256, 96, 160, 64 };
    const placed = try order(a, &m, &sizes);
    const again = try order(a, &m, &sizes);
    try t.expectEqualSlices(u32, placed, again);
    // Hot chain [2, 4, 5] must pack contiguously before the cold tail [0, 1, 3].
    try t.expectEqualSlices(u32, &.{ 2, 4, 5, 0, 1, 3 }, placed);
}

test "fn_layout respects cluster size budgets and orders hotter PGO clusters first" {
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var m: ssa.Module = .{};

    // Cluster A (warm): 0 -> 1 (profile_count = 10, sizes 200 + 200)
    // Cluster B (hot):  2 -> 3 (profile_count = 1000, sizes 100 + 100)
    // Function 4: oversized callee called by 2, exceeds 512-byte budget so stays separate.
    for (0..5) |i| {
        var b = try ssa.SsaBuilder.init(a, "f", &.{}, .u64);
        b.switchToBlock(try b.createBlock());
        switch (i) {
            0 => try b.ret(try b.call(1, .u64, &.{})),
            2 => {
                _ = try b.call(3, .u64, &.{});
                try b.ret(try b.call(4, .u64, &.{}));
            },
            else => try b.ret(try b.constU64(i)),
        }
        var f = try b.finish();
        f.profile_count = switch (i) {
            0, 1 => 10,
            2, 3 => 1000,
            4 => 50,
            else => unreachable,
        };
        _ = try m.addFunction(a, f);
    }

    const sizes = [_]u32{ 200, 200, 100, 100, 450 };
    const placed = try orderWithOptions(a, &m, &sizes, .{ .max_cluster_bytes = 512 });
    // Hot cluster [2, 3] first (density 2000/200=10), then 4 (50/450=0.11), then [0, 1] (20/400=0.05).
    try t.expectEqualSlices(u32, &.{ 2, 3, 4, 0, 1 }, placed);
}

test "fn_layout + ext-tsp emit valid deterministic ELF64, Mach-O, and PE/COFF binaries" {
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const x86 = @import("x86_64.zig");
    const arm = @import("aarch64/module.zig");
    const elf64 = @import("elf64.zig");
    const macho = @import("macho.zig");
    const pe_coff = @import("pe_coff.zig");
    const dce_layout = @import("../ir/opt.zig").testing;

    var m: ssa.Module = .{};

    // 0: cold noreturn panic handler
    var f0 = try ssa.SsaBuilder.init(a, "panic_stub", &.{}, .u64);
    f0.switchToBlock(try f0.createBlock());
    try f0.trap();
    var fn0 = try f0.finish();
    fn0.attrs.noreturn_ = true;
    _ = try m.addFunction(a, fn0);

    // 1: cold helper called only from panic path
    var f1 = try ssa.SsaBuilder.init(a, "err_msg", &.{.u64}, .u64);
    f1.switchToBlock(try f1.createBlock());
    try f1.ret(try f1.add(try f1.param(0), try f1.constU64(7)));
    _ = try m.addFunction(a, try f1.finish());

    // 2: hot loop driver (reordered with Ext-TSP!) calling fn 3 in a loop and fn 1/0 on error
    var f2 = try ssa.SsaBuilder.init(a, "main", &.{.u64}, .u64);
    const entry = try f2.createBlock();
    const cold_err = try f2.createBlock();
    const head = try f2.createBlock();
    const body = try f2.createBlock();
    const exit = try f2.createBlock();
    f2.switchToBlock(entry);
    const n = try f2.param(0);
    try f2.writeVar(0, entry, try f2.constU64(0));
    try f2.branch(try f2.cmp(.cmp_eq, n, try f2.constU64(0)), cold_err, head);
    f2.switchToBlock(cold_err);
    _ = try f2.call(1, .u64, &.{n});
    _ = try f2.call(0, .u64, &.{});
    try f2.trap();
    f2.switchToBlock(head);
    const i = try f2.readVar(0, head);
    try f2.branch(try f2.cmp(.cmp_ult, i, n), body, exit);
    f2.switchToBlock(body);
    const step = try f2.call(3, .u64, &.{i});
    try f2.writeVar(0, body, step);
    try f2.jump(head);
    f2.switchToBlock(exit);
    try f2.ret(i);
    var fn2 = try f2.finish();
    _ = try dce_layout.orderHotColdBlocks(a, &fn2, &.{.{ .noreturn_ = true }});
    _ = try m.addFunction(a, fn2);

    // 3: hot callee called in loop by fn 2, calls fn 4
    var f3 = try ssa.SsaBuilder.init(a, "hot_step", &.{.u64}, .u64);
    f3.switchToBlock(try f3.createBlock());
    try f3.ret(try f3.call(4, .u64, &.{try f3.param(0)}));
    _ = try m.addFunction(a, try f3.finish());

    // 4: hot leaf
    var f4 = try ssa.SsaBuilder.init(a, "hot_leaf", &.{.u64}, .u64);
    f4.switchToBlock(try f4.createBlock());
    try f4.ret(try f4.add(try f4.param(0), try f4.constU64(1)));
    _ = try m.addFunction(a, try f4.finish());

    try ssa.validateModule(a, &m);
    // 5: absent trailing function (as produced by reachability pruning; must not emit phantom symbols)
    _ = try m.addFunction(a, .{ .name = "absent_fn" });
    const sym_names = [_][]const u8{ "panic_stub", "err_msg", "main", "hot_step", "hot_leaf", "absent_fn" };

    // x86-64 ELF64: order, determinism, relocated call target, and exact ELF symtab entries
    var x86_a = try x86.compileStoredWithLayout(a, &m, .native, .{}, null, true);
    var x86_b = try x86.compileStoredWithLayout(a, &m, .native, .{}, null, true);
    x86_a.names = &sym_names;
    x86_b.names = &sym_names;
    try t.expect(x86_a.fn_byte_offsets.items[2] < x86_a.fn_byte_offsets.items[3]);
    try t.expect(x86_a.fn_byte_offsets.items[3] < x86_a.fn_byte_offsets.items[4]);
    try t.expect(x86_a.fn_byte_offsets.items[4] < x86_a.fn_byte_offsets.items[0]);
    try t.expect(x86_a.fn_byte_offsets.items[4] < x86_a.fn_byte_offsets.items[1]);
    try t.expectEqual(@as(u32, 0), x86_a.fn_byte_lens.items[5]);
    // Verify relocated x86-64 `call rel32` inside hot_step (fn 3) lands on hot_leaf (fn 4).
    const step_bytes = x86_a.functionBytes(3);
    var found_x64_call = false;
    for (0..step_bytes.len) |pc| {
        if (step_bytes[pc] == 0xE8 and pc + 5 <= step_bytes.len) {
            const rel = mem.readInt(i32, step_bytes[pc + 1 ..][0..4], .little);
            const target: i64 = @as(i64, x86_a.fn_byte_offsets.items[3] + @as(u32, @intCast(pc)) + 5) + rel;
            if (target == x86_a.fn_byte_offsets.items[4]) found_x64_call = true;
        }
    }
    try t.expect(found_x64_call);
    const elf_x64_a = try elf64.emitExecutable(a, .{ .x86_64 = &x86_a }, 2);
    const elf_x64_b = try elf64.emitExecutable(a, .{ .x86_64 = &x86_b }, 2);
    try t.expectEqualSlices(u8, elf_x64_a, elf_x64_b);
    try t.expectEqualStrings("\x7fELF", elf_x64_a[0..4]);
    // Verify ELF symtab has 5 symbols (absent_fn skipped) with exact non-zero sizes.
    const elf = std.elf;
    const ehdr = mem.bytesToValue(elf.Elf64_Ehdr, elf_x64_a[0..64]);
    const shdrs = mem.bytesAsSlice(
        elf.Elf64_Shdr,
        elf_x64_a[@intCast(ehdr.e_shoff)..][0 .. @as(usize, ehdr.e_shnum) * 64],
    );
    var symtab_checked = false;
    for (shdrs) |sh| {
        if (sh.sh_type != elf.SHT_SYMTAB) continue;
        // 1 null symbol + 5 present functions (absent_fn excluded)
        try t.expectEqual(@as(u64, 6 * 24), sh.sh_size);
        symtab_checked = true;
    }
    try t.expect(symtab_checked);

    // x86-64 Windows PE/COFF
    var x86_win = try x86.compileStoredWithLayout(a, &m, .native_windows, .{}, null, true);
    const pe_bytes = try pe_coff.emitExecutable(a, &x86_win, 2);
    _ = try pe_coff.verifyPe32Plus(pe_bytes);

    // AArch64 Mach-O, ELF64, relocated BL target, and reordered Mach-O delta patching
    var arm_a = try arm.compileStoredWithLayout(a, &m, .native, .{}, null, true);
    var arm_b = try arm.compileStoredWithLayout(a, &m, .native, .{}, null, true);
    arm_a.names = &sym_names;
    arm_b.names = &sym_names;
    try t.expect(arm_a.fn_byte_offsets.items[2] < arm_a.fn_byte_offsets.items[3]);
    try t.expect(arm_a.fn_byte_offsets.items[3] < arm_a.fn_byte_offsets.items[4]);
    try t.expect(arm_a.fn_byte_offsets.items[4] < arm_a.fn_byte_offsets.items[0]);
    try t.expect(arm_a.fn_byte_offsets.items[4] < arm_a.fn_byte_offsets.items[1]);
    try t.expectEqual(@as(u32, 0), arm_a.fn_byte_lens.items[5]);
    // Verify relocated AArch64 `BL` inside hot_step (fn 3) targets hot_leaf (fn 4).
    const arm_step_base = arm_a.fn_byte_offsets.items[3] / 4;
    const arm_step_words = arm_a.words.items[arm_step_base..][0 .. arm_a.fn_byte_lens.items[3] / 4];
    var found_arm_bl = false;
    for (arm_step_words, 0..) |word, w_idx| {
        if ((word >> 26) == 0b100101) {
            const imm26: i26 = @bitCast(@as(u26, @truncate(word)));
            const target_word: i64 = @as(i64, arm_step_base + @as(u32, @intCast(w_idx))) + imm26;
            if (target_word == arm_a.fn_byte_offsets.items[4] / 4) found_arm_bl = true;
        }
    }
    try t.expect(found_arm_bl);
    const macho_a = try macho.emitExecutable(a, &arm_a, 2, "layout_test");
    const macho_b = try macho.emitExecutable(a, &arm_b, 2, "layout_test");
    try t.expectEqualSlices(u8, macho_a, macho_b);
    const elf_arm = try elf64.emitExecutable(a, .{ .aarch64 = &arm_a }, 2);
    try t.expectEqualStrings("\x7fELF", elf_arm[0..4]);

    // Verify Mach-O delta patching succeeds across reordered functions (fn 0 after fn 4 in .text).
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    const dir_path = try tmp.dir.realPathFileAlloc(t.io, ".", a);
    const base_path = try std.fs.path.join(a, &.{ dir_path, "base" });
    const out_path = try std.fs.path.join(a, &.{ dir_path, "patched" });
    const delta_layout = try macho.writeDeltaBase(a, t.io, base_path, &arm_a, 2, "layout_delta");
    try t.expectEqual(@as(usize, 0), delta_layout.slots[5].capacity);
    const leaf_bytes = mem.sliceAsBytes(
        arm_a.words.items[arm_a.fn_byte_offsets.items[4] / 4 ..][0 .. arm_a.fn_byte_lens.items[4] / 4],
    );
    const panic_bytes = mem.sliceAsBytes(
        arm_a.words.items[arm_a.fn_byte_offsets.items[0] / 4 ..][0 .. arm_a.fn_byte_lens.items[0] / 4],
    );
    const delta_stats = try macho.patchDeltaExecutable(a, t.io, base_path, out_path, delta_layout, &.{
        .{ .fn_id = 0, .code = panic_bytes },
        .{ .fn_id = 4, .code = leaf_bytes },
    });
    try t.expect(delta_stats.dirty_pages >= 1);

    // Verify unwind personality + landing pads stay strictly address-sorted after HFSort reordering.
    var um: ssa.Module = .{ .personality = 0 };
    var p_builder = try ssa.SsaBuilder.init(a, "personality", &.{}, .u64);
    p_builder.switchToBlock(try p_builder.createBlock());
    try p_builder.ret(try p_builder.constU64(0));
    _ = try um.addFunction(a, try p_builder.finish());

    var u_leaf = try ssa.SsaBuilder.init(a, "u_leaf", &.{.u64}, .u64);
    u_leaf.switchToBlock(try u_leaf.createBlock());
    try u_leaf.ret(try u_leaf.add(try u_leaf.param(0), try u_leaf.constU64(1)));
    _ = try um.addFunction(a, try u_leaf.finish());

    var u_caller = try ssa.SsaBuilder.init(a, "u_caller", &.{.u64}, .u64);
    const u_entry = try u_caller.createBlock();
    const u_norm = try u_caller.createBlock();
    const u_pad = try u_caller.createBlock();
    u_caller.switchToBlock(u_entry);
    const u_res = try u_caller.call(1, .u64, &.{try u_caller.param(0)});
    try u_caller.unwind(u_norm, u_pad);
    u_caller.switchToBlock(u_norm);
    try u_caller.ret(u_res);
    u_caller.switchToBlock(u_pad);
    _ = try u_caller.caught(.cleanup);
    try u_caller.trap();
    _ = try um.addFunction(a, try u_caller.finish());

    const ux64 = try x86.compileStoredWithLayout(a, &um, .native, .{}, null, true);
    const uarm = try arm.compileStoredWithLayout(a, &um, .native, .{}, null, true);
    try t.expect(ux64.unwind.pads);
    try t.expect(uarm.unwind.pads);
    // Personality (fn 0) is sunk to cold tail while unwind entries remain sorted by function start offset.
    try t.expect(ux64.fn_byte_offsets.items[2] < ux64.fn_byte_offsets.items[0]);
    try t.expect(uarm.fn_byte_offsets.items[2] < uarm.fn_byte_offsets.items[0]);
    for (1..ux64.unwind.entries.len) |idx| {
        try t.expect(ux64.unwind.entries[idx].function >= ux64.unwind.entries[idx - 1].function);
    }
    for (1..uarm.unwind.entries.len) |idx| {
        try t.expect(uarm.unwind.entries[idx].function >= uarm.unwind.entries[idx - 1].function);
    }
    _ = try elf64.emitExecutable(a, .{ .x86_64 = &ux64 }, 2);
    _ = try macho.emitExecutable(a, &uarm, 2, "unwind_layout");
}

//! Immutable facts for one optimization batch. Incoming flags never prove effects.
const std = @import("std");
const ssa = @import("../ssa/mod.zig");
const Attrs = ssa.Attributes;
const derived = @import("derived.zig");
const work_pool = @import("../../fast/work_pool.zig");
const Allocator = std.mem.Allocator;
const ArrayListUnmanaged = std.ArrayListUnmanaged;
const heap = std.heap;
const mem = std.mem;
const math = std.math;

fn baseAttr(f: *const ssa.Function) Attrs {
    return .{
        .cold = f.attrs.cold,
        .noreturn_ = f.attrs.noreturn_,
        .inlining = f.attrs.inlining,
        .made = made(f),
    };
}

fn computeOne(
    f: *const ssa.Function,
    module: *const ssa.Module,
    facts: ssa.CalleeFacts,
    from: []derived.Mask,
) Attrs {
    var out = analyze(f, module, facts, baseAttr(f));
    borrows(f, module, facts, from, &out);
    return out;
}

/// Incremental, parallel callee-effect cache across optimization rounds.
/// Produces attributes bit-identical to a fresh `infer()` on every call graph, including cycles:
/// - Acyclic functions are peeled bottom-up by Kahn's algorithm in parallel waves.
/// - Any residual cyclic subgraph (upward-closed under callers) is evaluated in the exact `0..n-1` DFS order.
pub const Cache = struct {
    arena: heap.ArenaAllocator,
    facts: ArrayListUnmanaged(Attrs) = .empty,
    callees: ArrayListUnmanaged([]const u32) = .empty,
    /// True if `u` can reach a cycle in the full call graph (used to detect cycle-entry edge changes).
    was_residual: ArrayListUnmanaged(bool) = .empty,
    /// True if `u` was itself inside a cyclic SCC (size > 1 or self-loop) on the previous refresh.
    in_cycle: ArrayListUnmanaged(bool) = .empty,
    /// Previous DFS entry node of `u`'s cyclic SCC (or `NONE_U32` when acyclic).
    scc_entry: ArrayListUnmanaged(u32) = .empty,
    /// Previous `0..n-1` DFS root that first discovered `u`'s cyclic SCC (or `NONE_U32` when acyclic).
    scc_root: ArrayListUnmanaged(u32) = .empty,
    /// Previous structural digest of `u`'s cyclic SCC members and intra-SCC edges.
    scc_sig: ArrayListUnmanaged(u64) = .empty,
    /// Optional per-function mask of Build-1 cyclic SCC entry nodes preserved during cross-round replay.
    replay_scc_seed: []const bool = &.{},
    callers_offsets: []usize = &.{},
    callers_data: []u32 = &.{},
    callers_dirty: bool = true,
    initialized: bool = false,

    pub fn init() Cache {
        return .{ .arena = heap.ArenaAllocator.init(heap.smp_allocator) };
    }

    pub fn deinit(c: *Cache) void {
        if (c.callers_offsets.len != 0) heap.smp_allocator.free(c.callers_offsets);
        if (c.callers_data.len != 0) heap.smp_allocator.free(c.callers_data);
        c.arena.deinit();
        c.* = undefined;
    }

    /// Refresh facts for `module`. When `dirty` is null or this is the first call, evaluates all functions.
    /// Otherwise `dirty[i]` must be true for every function whose body changed since the previous call.
    pub fn refresh(
        c: *Cache,
        module: *const ssa.Module,
        dirty: ?[]const bool,
        team: ?*work_pool.WorkPool,
    ) !ssa.CalleeFacts {
        return c.refreshRestricted(module, dirty, null, team);
    }

    /// Like `refresh`, but when `restrict` is non-null, only scans and evaluates functions in `restrict`
    /// (which must be downward-closed under calls, or have pre-seeded `c.facts` for external callees).
    pub fn refreshRestricted(
        c: *Cache,
        module: *const ssa.Module,
        dirty: ?[]const bool,
        restrict: ?[]const bool,
        team: ?*work_pool.WorkPool,
    ) !ssa.CalleeFacts {
        const funcs = module.functions.items;
        const n = funcs.len;
        const ca = c.arena.allocator();
        const old_n = c.facts.items.len;
        if (n > old_n) {
            try c.facts.ensureTotalCapacity(ca, n);
            try c.callees.ensureTotalCapacity(ca, n);
            try c.was_residual.ensureTotalCapacity(ca, n);
            try c.in_cycle.ensureTotalCapacity(ca, n);
            try c.scc_entry.ensureTotalCapacity(ca, n);
            try c.scc_root.ensureTotalCapacity(ca, n);
            try c.scc_sig.ensureTotalCapacity(ca, n);
            c.facts.items.len = n;
            c.callees.items.len = n;
            c.was_residual.items.len = n;
            c.in_cycle.items.len = n;
            c.scc_entry.items.len = n;
            c.scc_root.items.len = n;
            c.scc_sig.items.len = n;
            @memset(c.callees.items[old_n..n], &.{});
            @memset(c.was_residual.items[old_n..n], false);
            @memset(c.in_cycle.items[old_n..n], false);
            @memset(c.scc_entry.items[old_n..n], math.maxInt(u32));
            @memset(c.scc_root.items[old_n..n], math.maxInt(u32));
            @memset(c.scc_sig.items[old_n..n], 0);
            for (funcs[old_n..n], c.facts.items[old_n..n]) |*f, *out| out.* = baseAttr(f);
            c.callers_dirty = true;
        } else if (n < old_n) {
            c.facts.items.len = n;
            c.callees.items.len = n;
            c.was_residual.items.len = n;
            c.in_cycle.items.len = n;
            c.scc_entry.items.len = n;
            c.scc_root.items.len = n;
            c.scc_sig.items.len = n;
            c.callers_dirty = true;
        }
        if (n == 0) {
            c.initialized = true;
            return c.facts.items;
        }

        const full = !c.initialized or dirty == null;
        var scratch_arena = heap.ArenaAllocator.init(heap.smp_allocator);
        defer scratch_arena.deinit();
        const s = scratch_arena.allocator();

        const is_dirty = try s.alloc(bool, n);
        var any_dirty = false;
        if (full) {
            if (restrict) |r| {
                for (0..n) |i| {
                    const ok = i < r.len and r[i];
                    is_dirty[i] = ok;
                    if (ok) any_dirty = true;
                }
            } else {
                @memset(is_dirty, true);
                any_dirty = true;
            }
        } else {
            const mask = dirty.?;
            for (0..n) |i| {
                const in_r = if (restrict) |r| (i < r.len and r[i]) else true;
                const d = in_r and ((i >= old_n) or (i < mask.len and mask[i]));
                is_dirty[i] = d;
                if (d) any_dirty = true;
            }
        }
        if (!any_dirty) {
            c.initialized = true;
            return c.facts.items;
        }

        // Refresh deduplicated direct callee lists for dirty functions.
        var seen_mark = try s.alloc(u32, n);
        @memset(seen_mark, 0);
        var mark_epoch: u32 = 0;
        var tmp_edges: ArrayListUnmanaged(u32) = .empty;
        var residual_edge_changed = false;
        for (funcs, 0..) |*f, i| {
            if (!is_dirty[i]) continue;
            if (full) c.facts.items[i] = baseAttr(f);
            tmp_edges.clearRetainingCapacity();
            if (f.insts.len != 0) {
                mark_epoch +%= 1;
                if (mark_epoch == 0) {
                    @memset(seen_mark, 0);
                    mark_epoch = 1;
                }
                const ops = f.insts.items(.op);
                const auxs = f.insts.items(.aux);
                var pos: usize = 0;
                while (mem.findScalarPos(ssa.Op, ops, pos, .call)) |ci| {
                    pos = ci + 1;
                    const id = auxs[ci];
                    if (id >= n or seen_mark[id] == mark_epoch) continue;
                    seen_mark[id] = mark_epoch;
                    try tmp_edges.append(s, id);
                }
            }
            if (!mem.eql(u32, c.callees.items[i], tmp_edges.items)) {
                const old_edges = c.callees.items[i];
                const next_edges = if (tmp_edges.items.len == 0) &.{} else try ca.dupe(u32, tmp_edges.items);
                c.callees.items[i] = next_edges;
                c.callers_dirty = true;
                if (!full and !residual_edge_changed) {
                    if (c.was_residual.items[i]) {
                        residual_edge_changed = residualEdgesDiffer(old_edges, next_edges, c.was_residual.items);
                    } else {
                        for (next_edges) |v| {
                            if (c.was_residual.items[v]) {
                                residual_edge_changed = true;
                                break;
                            }
                        }
                    }
                }
            }
        }

        if (c.callers_dirty) {
            try c.rebuildCallers(s, n);
            c.callers_dirty = false;
        }

        // Upward closure of dirty nodes under reverse call edges (`candidates`). If a residual node's outgoing edges
        // changed, include all prior residual nodes so DFS cycle entry order stays exact.
        const in_cand = try s.alloc(bool, n);
        var cand_list: ArrayListUnmanaged(u32) = .empty;
        if (full) {
            if (restrict) |r| {
                @memset(in_cand, false);
                for (0..n) |i| {
                    if (i < r.len and r[i]) {
                        in_cand[i] = true;
                        try cand_list.append(s, @intCast(i));
                    }
                }
            } else {
                @memset(in_cand, true);
                try cand_list.ensureTotalCapacity(s, n);
                for (0..n) |i| cand_list.appendAssumeCapacity(@intCast(i));
            }
        } else {
            @memset(in_cand, false);
            for (0..n) |i| {
                if (!is_dirty[i] and !(residual_edge_changed and c.was_residual.items[i])) continue;
                if (restrict) |r| if (i >= r.len or !r[i]) continue;
                in_cand[i] = true;
                try cand_list.append(s, @intCast(i));
            }
            var head: usize = 0;
            while (head < cand_list.items.len) : (head += 1) {
                const u = cand_list.items[head];
                const start = c.callers_offsets[u];
                const end = c.callers_offsets[u + 1];
                for (c.callers_data[start..end]) |caller| {
                    if (in_cand[caller]) continue;
                    if (restrict) |r| if (caller >= r.len or !r[caller]) continue;
                    in_cand[caller] = true;
                    try cand_list.append(s, caller);
                }
            }
        }

        // Kahn's peeling over `candidates`: count unresolved callees inside `candidates`.
        const rem = try s.alloc(u32, n);
        @memset(rem, 0);
        const need_eval = try s.alloc(bool, n);
        @memset(need_eval, false);
        var wave: ArrayListUnmanaged(u32) = .empty;
        var next_wave: ArrayListUnmanaged(u32) = .empty;
        try wave.ensureTotalCapacity(s, cand_list.items.len);
        try next_wave.ensureTotalCapacity(s, cand_list.items.len);

        for (cand_list.items) |u| {
            if (is_dirty[u]) need_eval[u] = true;
            var deg: u32 = 0;
            for (c.callees.items[u]) |v| {
                if (in_cand[v]) deg += 1;
            }
            rem[u] = deg;
            if (deg == 0) wave.appendAssumeCapacity(u);
        }

        const eval_list = try s.alloc(u32, cand_list.items.len);
        const eval_out = try s.alloc(Attrs, cand_list.items.len);
        var peeled: usize = 0;
        var max_insts: usize = 0;
        for (cand_list.items) |u| max_insts = @max(max_insts, funcs[u].insts.len);
        const serial_from = try s.alloc(derived.Mask, max_insts);

        while (wave.items.len != 0) {
            var eval_count: usize = 0;
            for (wave.items) |u| {
                if (c.in_cycle.items[u]) {
                    need_eval[u] = true;
                    c.in_cycle.items[u] = false;
                    c.scc_entry.items[u] = math.maxInt(u32);
                    c.scc_sig.items[u] = 0;
                }
                // Preserve full-graph cycle reachability: `u` still reaches a cycle iff any callee does.
                var reaches_cycle = false;
                for (c.callees.items[u]) |v| {
                    if (c.was_residual.items[v]) {
                        reaches_cycle = true;
                        break;
                    }
                }
                c.was_residual.items[u] = reaches_cycle;
                if (need_eval[u]) {
                    eval_list[eval_count] = u;
                    eval_count += 1;
                }
            }
            if (eval_count != 0) {
                try evalWave(
                    s,
                    module,
                    c.facts.items,
                    eval_list[0..eval_count],
                    eval_out[0..eval_count],
                    serial_from,
                    team,
                );
                for (eval_list[0..eval_count], eval_out[0..eval_count]) |id, next_fact| {
                    const changed = full or !std.meta.eql(c.facts.items[id], next_fact);
                    c.facts.items[id] = next_fact;
                    if (changed) {
                        const start = c.callers_offsets[id];
                        const end = c.callers_offsets[id + 1];
                        for (c.callers_data[start..end]) |caller| {
                            if (in_cand[caller]) need_eval[caller] = true;
                        }
                    }
                }
            }
            next_wave.clearRetainingCapacity();
            for (wave.items) |u| {
                peeled += 1;
                const start = c.callers_offsets[u];
                const end = c.callers_offsets[u + 1];
                for (c.callers_data[start..end]) |caller| {
                    if (!in_cand[caller] or rem[caller] == 0) continue;
                    rem[caller] -= 1;
                    if (rem[caller] == 0) next_wave.appendAssumeCapacity(caller);
                }
            }
            const swap = wave;
            wave = next_wave;
            next_wave = swap;
        }

        // Residual subgraph (`rem[u] != 0`): decompose into SCCs so only actual cyclic SCCs run
        // in serial DFS order, while all acyclic callers above cycles evaluate in parallel waves.
        if (peeled < cand_list.items.len) {
            try c.evalResidualCondensation(
                s,
                module,
                cand_list.items,
                rem,
                need_eval,
                eval_list,
                eval_out,
                serial_from,
                full,
                team,
            );
        }

        c.initialized = true;
        return c.facts.items;
    }

    fn residualEdgesDiffer(old: []const u32, new: []const u32, was_residual: []const bool) bool {
        var oi: usize = 0;
        var ni: usize = 0;
        while (true) {
            while (oi < old.len and !was_residual[old[oi]]) oi += 1;
            while (ni < new.len and !was_residual[new[ni]]) ni += 1;
            if (oi == old.len and ni == new.len) return false;
            if (oi == old.len or ni == new.len) return true;
            if (old[oi] != new[ni]) return true;
            oi += 1;
            ni += 1;
        }
    }

    fn evalWave(
        s: Allocator,
        module: *const ssa.Module,
        facts: []const Attrs,
        ids: []const u32,
        out: []Attrs,
        serial_from: []derived.Mask,
        team: ?*work_pool.WorkPool,
    ) !void {
        const funcs = module.functions.items;
        if (team != null and ids.len >= 8) {
            var wave_max: usize = 0;
            for (ids) |id| {
                const f = &funcs[id];
                if (!f.absent() and f.machine == null and f.convention == .system) {
                    wave_max = @max(wave_max, f.insts.len);
                }
            }
            const threads = team.?.threadCount();
            const worker_buf = try s.alloc(derived.Mask, threads * wave_max);
            const Batch = struct {
                module: *const ssa.Module,
                facts: ssa.CalleeFacts,
                ids: []const u32,
                out: []Attrs,
                worker_buf: []derived.Mask,
                stride: usize,

                fn run(self: *const @This(), idx: usize, ctx: *work_pool.WorkerCtx) void {
                    const id = self.ids[idx];
                    const f = &self.module.functions.items[id];
                    if (f.absent() or f.machine != null or f.convention != .system) {
                        self.out[idx] = baseAttr(f);
                        return;
                    }
                    const from = self.worker_buf[ctx.worker_id * self.stride ..][0..f.insts.len];
                    self.out[idx] = computeOne(f, self.module, self.facts, from);
                }
            };
            const batch: Batch = .{
                .module = module,
                .facts = facts,
                .ids = ids,
                .out = out,
                .worker_buf = worker_buf,
                .stride = wave_max,
            };
            team.?.parallelFor(ids.len, &batch, Batch.run);
        } else {
            for (ids, 0..) |id, idx| {
                const f = &funcs[id];
                out[idx] = if (f.absent() or f.machine != null or f.convention != .system)
                    baseAttr(f)
                else
                    computeOne(f, module, facts, serial_from[0..f.insts.len]);
            }
        }
    }

    /// Evaluates the residual subgraph (`rem[u] != 0`) using Tarjan SCC condensation + exact
    /// `0..n-1` DFS discovery ranks for cyclic SCC entry nodes. Acyclic callers above cycles
    /// run in parallel waves and skip recomputation unless a callee's `Attrs` actually changed.
    fn evalResidualCondensation(
        c: *Cache,
        s: Allocator,
        module: *const ssa.Module,
        cand_items: []const u32,
        rem: []const u32,
        need_eval: []bool,
        eval_list: []u32,
        eval_out: []Attrs,
        serial_from: []derived.Mask,
        full: bool,
        team: ?*work_pool.WorkPool,
    ) !void {
        const funcs = module.functions.items;
        const n = funcs.len;
        const NONE_U32: u32 = math.maxInt(u32);

        const in_res = try s.alloc(bool, n);
        @memset(in_res, false);
        var res_count: usize = 0;
        for (cand_items) |u| {
            if (rem[u] != 0) {
                in_res[u] = true;
                c.was_residual.items[u] = true;
                res_count += 1;
            }
        }

        // 1. Lightweight edge-only `0..n-1` DFS over `in_res` to record exact discovery rank
        // (determines the exact entry node of every cyclic SCC as in full `infer()`).
        const disc_rank = try s.alloc(u32, n);
        const disc_root = try s.alloc(u32, n);
        @memset(disc_rank, NONE_U32);
        @memset(disc_root, NONE_U32);
        {
            const Frame = struct { id: u32, next: usize = 0 };
            const stack = try s.alloc(Frame, res_count);
            var next_rank: u32 = 0;
            for (0..n) |root| {
                if (!in_res[root] or disc_rank[root] != NONE_U32) continue;
                const root_u32: u32 = @intCast(root);
                disc_rank[root] = next_rank;
                disc_root[root] = root_u32;
                next_rank += 1;
                stack[0] = .{ .id = root_u32 };
                var depth: usize = 1;
                while (depth != 0) {
                    const top = &stack[depth - 1];
                    const edges = c.callees.items[top.id];
                    while (top.next < edges.len) {
                        const v = edges[top.next];
                        top.next += 1;
                        if (!in_res[v] or disc_rank[v] != NONE_U32) continue;
                        disc_rank[v] = next_rank;
                        disc_root[v] = root_u32;
                        next_rank += 1;
                        stack[depth] = .{ .id = v };
                        depth += 1;
                        break;
                    } else {
                        depth -= 1;
                    }
                }
            }
        }

        // 2. Iterative Tarjan's SCC over `in_res`.
        const index_of = try s.alloc(u32, n);
        const lowlink = try s.alloc(u32, n);
        const on_stack = try s.alloc(bool, n);
        const scc_of = try s.alloc(u32, n);
        @memset(index_of, NONE_U32);
        @memset(on_stack, false);
        @memset(scc_of, NONE_U32);

        const TarjanFrame = struct { id: u32, next: usize = 0 };
        const call_stack = try s.alloc(TarjanFrame, res_count);
        const tarjan_stack = try s.alloc(u32, res_count);
        var ts_len: usize = 0;
        var next_idx: u32 = 0;

        var scc_offsets: ArrayListUnmanaged(u32) = .empty;
        var scc_members: ArrayListUnmanaged(u32) = .empty;
        var scc_cyclic: ArrayListUnmanaged(bool) = .empty;
        var scc_entry: ArrayListUnmanaged(u32) = .empty;
        try scc_members.ensureTotalCapacity(s, res_count);
        try scc_offsets.append(s, 0);

        for (cand_items) |root| {
            if (!in_res[root] or index_of[root] != NONE_U32) continue;
            index_of[root] = next_idx;
            lowlink[root] = next_idx;
            next_idx += 1;
            tarjan_stack[ts_len] = root;
            ts_len += 1;
            on_stack[root] = true;
            call_stack[0] = .{ .id = root };
            var depth: usize = 1;
            while (depth != 0) {
                const top = &call_stack[depth - 1];
                const u = top.id;
                const edges = c.callees.items[u];
                if (top.next < edges.len) {
                    const v = edges[top.next];
                    top.next += 1;
                    if (!in_res[v]) continue;
                    if (index_of[v] == NONE_U32) {
                        index_of[v] = next_idx;
                        lowlink[v] = next_idx;
                        next_idx += 1;
                        tarjan_stack[ts_len] = v;
                        ts_len += 1;
                        on_stack[v] = true;
                        call_stack[depth] = .{ .id = v };
                        depth += 1;
                    } else if (on_stack[v]) {
                        lowlink[u] = @min(lowlink[u], index_of[v]);
                    }
                    continue;
                }
                if (lowlink[u] == index_of[u]) {
                    const cid: u32 = @intCast(scc_cyclic.items.len);
                    const start: u32 = @intCast(scc_members.items.len);
                    var best_entry: u32 = u;
                    var best_rank: u32 = disc_rank[u];
                    var seeded_entry: u32 = NONE_U32;
                    var seeded_count: u32 = 0;
                    while (true) {
                        ts_len -= 1;
                        const w = tarjan_stack[ts_len];
                        on_stack[w] = false;
                        scc_of[w] = cid;
                        scc_members.appendAssumeCapacity(w);
                        if (w < c.replay_scc_seed.len and c.replay_scc_seed[w]) {
                            seeded_entry = w;
                            seeded_count += 1;
                        }
                        if (disc_rank[w] < best_rank) {
                            best_rank = disc_rank[w];
                            best_entry = w;
                        }
                        if (w == u) break;
                    }
                    if (seeded_count == 1) best_entry = seeded_entry;
                    const end: u32 = @intCast(scc_members.items.len);
                    var is_cyc = (end - start) > 1;
                    if (!is_cyc) {
                        for (c.callees.items[u]) |v| {
                            if (v == u) {
                                is_cyc = true;
                                break;
                            }
                        }
                    }
                    try scc_offsets.append(s, end);
                    try scc_cyclic.append(s, is_cyc);
                    try scc_entry.append(s, best_entry);
                }
                depth -= 1;
                if (depth != 0) {
                    const parent = call_stack[depth - 1].id;
                    lowlink[parent] = @min(lowlink[parent], lowlink[u]);
                }
            }
        }

        // 3. Build condensation DAG in-degree (count of distinct callee SCCs in `in_res`) + reverse SCC callers,
        // then peel SCC waves bottom-up so acyclic singleton SCCs run in parallel across `team`.
        const n_scc = scc_cyclic.items.len;
        const scc_rem = try s.alloc(u32, n_scc);
        @memset(scc_rem, 0);
        const scc_caller_counts = try s.alloc(u32, n_scc);
        @memset(scc_caller_counts, 0);
        const scc_seen = try s.alloc(u32, n_scc);
        @memset(scc_seen, 0);
        var epoch: u32 = 0;

        for (0..n_scc) |cid| {
            epoch +%= 1;
            if (epoch == 0) {
                @memset(scc_seen, 0);
                epoch = 1;
            }
            const start = scc_offsets.items[cid];
            const end = scc_offsets.items[cid + 1];
            for (scc_members.items[start..end]) |u| {
                for (c.callees.items[u]) |v| {
                    if (!in_res[v]) continue;
                    const vcid = scc_of[v];
                    if (vcid == cid or scc_seen[vcid] == epoch) continue;
                    scc_seen[vcid] = epoch;
                    scc_rem[cid] += 1;
                    scc_caller_counts[vcid] += 1;
                }
            }
        }
        const scc_caller_off = try s.alloc(usize, n_scc + 1);
        var total_scc_edges: usize = 0;
        for (scc_caller_counts, 0..) |cnt, cid| {
            scc_caller_off[cid] = total_scc_edges;
            total_scc_edges += cnt;
        }
        scc_caller_off[n_scc] = total_scc_edges;
        const scc_caller_data = try s.alloc(u32, total_scc_edges);
        const scc_cursor = try s.dupe(usize, scc_caller_off[0..n_scc]);
        for (0..n_scc) |cid| {
            epoch +%= 1;
            if (epoch == 0) {
                @memset(scc_seen, 0);
                epoch = 1;
            }
            const start = scc_offsets.items[cid];
            const end = scc_offsets.items[cid + 1];
            for (scc_members.items[start..end]) |u| {
                for (c.callees.items[u]) |v| {
                    if (!in_res[v]) continue;
                    const vcid = scc_of[v];
                    if (vcid == cid or scc_seen[vcid] == epoch) continue;
                    scc_seen[vcid] = epoch;
                    scc_caller_data[scc_cursor[vcid]] = @intCast(cid);
                    scc_cursor[vcid] += 1;
                }
            }
        }

        var scc_wave: ArrayListUnmanaged(u32) = .empty;
        var scc_next: ArrayListUnmanaged(u32) = .empty;
        try scc_wave.ensureTotalCapacity(s, n_scc);
        try scc_next.ensureTotalCapacity(s, n_scc);
        for (0..n_scc) |cid| {
            if (scc_rem[cid] == 0) scc_wave.appendAssumeCapacity(@intCast(cid));
        }

        const dfs_seen = try s.alloc(bool, n);
        @memset(dfs_seen, true);
        const CycleFrame = struct { id: u32, next: usize = 0 };
        var cyc_stack: ArrayListUnmanaged(CycleFrame) = .empty;
        var old_buf: ArrayListUnmanaged(Attrs) = .empty;

        while (scc_wave.items.len != 0) {
            var eval_count: usize = 0;
            for (scc_wave.items) |cid| {
                const start = scc_offsets.items[cid];
                const end = scc_offsets.items[cid + 1];
                if (!scc_cyclic.items[cid]) {
                    const u = scc_members.items[start];
                    if (c.in_cycle.items[u]) {
                        need_eval[u] = true;
                        c.in_cycle.items[u] = false;
                        c.scc_entry.items[u] = NONE_U32;
                        c.scc_root.items[u] = NONE_U32;
                        c.scc_sig.items[u] = 0;
                    }
                    if (need_eval[u]) {
                        eval_list[eval_count] = u;
                        eval_count += 1;
                    }
                    continue;
                }
                const members = scc_members.items[start..end];
                const entry = scc_entry.items[cid];
                var h = std.hash.Wyhash.init(0);
                h.update(mem.asBytes(&entry));
                const mlen: u32 = @intCast(members.len);
                h.update(mem.asBytes(&mlen));
                for (members) |u| {
                    h.update(mem.asBytes(&u));
                    for (c.callees.items[u]) |v| {
                        if (in_res[v] and scc_of[v] == cid) h.update(mem.asBytes(&v));
                    }
                    h.update(mem.asBytes(&NONE_U32));
                }
                const sig = h.final();
                var eval_cyc = full;
                for (members) |u| {
                    if (need_eval[u] or
                        !c.in_cycle.items[u] or
                        c.scc_entry.items[u] != entry or
                        c.scc_sig.items[u] != sig)
                    {
                        eval_cyc = true;
                    }
                    c.in_cycle.items[u] = true;
                    c.scc_entry.items[u] = entry;
                    c.scc_root.items[u] = disc_root[entry];
                    c.scc_sig.items[u] = sig;
                }
                if (!eval_cyc) continue;

                old_buf.clearRetainingCapacity();
                try old_buf.ensureTotalCapacity(s, members.len);
                for (members) |u| {
                    old_buf.appendAssumeCapacity(c.facts.items[u]);
                    c.facts.items[u] = baseAttr(&funcs[u]);
                    dfs_seen[u] = false;
                }
                try cyc_stack.ensureTotalCapacity(s, members.len);
                dfs_seen[entry] = true;
                cyc_stack.clearRetainingCapacity();
                cyc_stack.appendAssumeCapacity(.{ .id = entry });
                while (cyc_stack.items.len != 0) {
                    const top = &cyc_stack.items[cyc_stack.items.len - 1];
                    const edges = c.callees.items[top.id];
                    while (top.next < edges.len) {
                        const v = edges[top.next];
                        top.next += 1;
                        if (dfs_seen[v]) continue;
                        dfs_seen[v] = true;
                        cyc_stack.appendAssumeCapacity(.{ .id = v });
                        break;
                    } else {
                        const f = &funcs[top.id];
                        c.facts.items[top.id] = analyze(f, module, c.facts.items, c.facts.items[top.id]);
                        borrows(f, module, c.facts.items, serial_from[0..f.insts.len], &c.facts.items[top.id]);
                        cyc_stack.items.len -= 1;
                    }
                }
                for (members, old_buf.items) |u, old_fact| {
                    if (full or !std.meta.eql(c.facts.items[u], old_fact)) {
                        const cs = c.callers_offsets[u];
                        const ce = c.callers_offsets[u + 1];
                        for (c.callers_data[cs..ce]) |caller| {
                            if (in_res[caller] and scc_of[caller] != cid) need_eval[caller] = true;
                        }
                    }
                }
            }

            if (eval_count != 0) {
                try evalWave(
                    s,
                    module,
                    c.facts.items,
                    eval_list[0..eval_count],
                    eval_out[0..eval_count],
                    serial_from,
                    team,
                );
                for (eval_list[0..eval_count], eval_out[0..eval_count]) |id, next_fact| {
                    const changed = full or !std.meta.eql(c.facts.items[id], next_fact);
                    c.facts.items[id] = next_fact;
                    if (changed) {
                        const cs = c.callers_offsets[id];
                        const ce = c.callers_offsets[id + 1];
                        for (c.callers_data[cs..ce]) |caller| {
                            if (in_res[caller]) need_eval[caller] = true;
                        }
                    }
                }
            }

            scc_next.clearRetainingCapacity();
            for (scc_wave.items) |cid| {
                const cs = scc_caller_off[cid];
                const ce = scc_caller_off[cid + 1];
                for (scc_caller_data[cs..ce]) |caller_cid| {
                    scc_rem[caller_cid] -= 1;
                    if (scc_rem[caller_cid] == 0) scc_next.appendAssumeCapacity(caller_cid);
                }
            }
            const swap = scc_wave;
            scc_wave = scc_next;
            scc_next = swap;
        }
    }

    fn rebuildCallers(c: *Cache, s: Allocator, n: usize) !void {
        const counts = try s.alloc(usize, n);
        @memset(counts, 0);
        for (c.callees.items[0..n]) |edges| {
            for (edges) |v| counts[v] += 1;
        }
        const offsets = try heap.smp_allocator.alloc(usize, n + 1);
        errdefer heap.smp_allocator.free(offsets);
        var total: usize = 0;
        for (counts, 0..) |cnt, i| {
            offsets[i] = total;
            total += cnt;
        }
        offsets[n] = total;
        const data: []u32 = if (total == 0) &.{} else try heap.smp_allocator.alloc(u32, total);
        errdefer if (data.len != 0) heap.smp_allocator.free(data);
        const cursor = try s.dupe(usize, offsets[0..n]);
        for (c.callees.items[0..n], 0..) |edges, u| {
            for (edges) |v| {
                data[cursor[v]] = @intCast(u);
                cursor[v] += 1;
            }
        }
        if (c.callers_offsets.len != 0) heap.smp_allocator.free(c.callers_offsets);
        if (c.callers_data.len != 0) heap.smp_allocator.free(c.callers_data);
        c.callers_offsets = offsets;
        c.callers_data = data;
    }
};

/// An explicit stack bounds depth even for long call chains. An edge to an
/// unfinished ancestor sees no guarantees, so cycles cannot prove themselves.
pub fn infer(a: Allocator, module: *const ssa.Module) !ssa.CalleeFacts {
    const funcs = module.functions.items;
    const facts = try a.alloc(Attrs, funcs.len);
    errdefer a.free(facts);
    const seen = try a.alloc(bool, funcs.len);
    defer a.free(seen);
    @memset(seen, false);
    const Frame = struct { id: usize, next: usize = 0 };
    const stack = try a.alloc(Frame, funcs.len);
    defer a.free(stack);
    var most: usize = 0;
    for (funcs) |*f| most = @max(most, f.insts.len);
    const from = try a.alloc(derived.Mask, most);
    defer a.free(from);
    for (funcs, facts) |*f, *out| out.* = .{
        .cold = f.attrs.cold,
        .noreturn_ = f.attrs.noreturn_,
        .inlining = f.attrs.inlining,
        .made = made(f),
    };
    for (funcs, 0..) |_, root| {
        if (seen[root]) continue;
        seen[root] = true;
        stack[0] = .{ .id = root };
        var depth: usize = 1;
        while (depth != 0) {
            const frame = &stack[depth - 1];
            const f = &funcs[frame.id];
            while (mem.findScalarPos(ssa.Op, f.insts.items(.op), frame.next, .call)) |i| {
                frame.next = i + 1;
                const id = f.insts.items(.aux)[i];
                if (id >= funcs.len or seen[id]) continue;
                seen[id] = true;
                stack[depth] = .{ .id = id };
                depth += 1;
                break;
            } else {
                facts[frame.id] = analyze(f, module, facts, facts[frame.id]);
                borrows(f, module, facts, from[0..f.insts.len], &facts[frame.id]);
                depth -= 1;
            }
        }
    }
    return facts;
}

fn made(f: *const ssa.Function) u7 {
    if (f.param_count == 0 or f.convention != .system or f.ret_type.isPair()) return 0;
    for (f.insts.items(.op), f.insts.items(.aux), 0..) |op, index, i| {
        if (op != .param or index != 0) continue;
        const claim = f.borrow(@intCast(i)) orelse return 0;
        return if (claim.made) @intCast(@min(claim.whole(), 127)) else 0;
    }
    return 0;
}

const PtrOrigin = enum { local, arg0, other };

/// `at` is the distance behind the first argument, if it is known.
const Origin = struct { of: PtrOrigin, at: ?u64 = null };

fn ptrOrigin(f: *const ssa.Function, ptr: Id) Origin {
    const memory = @import("memory_ssa.zig");
    const place = memory.Place.of(f, ptr, true);
    const x = f.insts.get(place.from);
    if (x.op == .stack_alloc) return .{ .of = .local };
    if (x.op != .param or x.aux != 0) return .{ .of = .other };
    if (place.known) return .{ .of = .arg0, .at = place.at };
    return .{ .of = if (memory.Access.isPointer(f, place.from)) .arg0 else .other };
}

/// The bytes behind the first argument that a function writes.
const Written = struct {
    first: u64 = math.maxInt(u64),
    end: u64 = 0,
    lost: bool = false,

    fn add(w: *Written, at: ?u64, width: u64) void {
        const first = at orelse return w.lose();
        if (width == 0) return;
        if (first > 255 or width > 255 - first) return w.lose();
        w.first = @min(w.first, first);
        w.end = @max(w.end, first + width);
    }

    fn lose(w: *Written) void {
        w.lost = true;
    }

    fn tell(w: Written, out: *Attrs) void {
        if (!out.writes_only_arg0 or w.lost or w.end == 0 or w.end > 255) return;
        out.written_first = @intCast(w.first);
        out.written_end = @intCast(w.end);
    }
};

fn analyze(f: *const ssa.Function, module: *const ssa.Module, facts: ssa.CalleeFacts, unknown: Attrs) Attrs {
    if (f.machine != null or f.blocks.items.len == 0 or f.convention != .system) return unknown;
    const is_pair = f.ret_type.isPair();
    var out = unknown;
    out.pure = !is_pair;
    out.readonly = !is_pair;
    out.writes_only_arg0 = true;
    out.nounwind = true;
    out.removable = !is_pair and !f.attrs.noreturn_;
    var written: Written = .{};
    const ops = f.insts.items(.op);
    // Forward edges give a cheap termination proof. Even a side-effect-free
    // loop must run when its result is unused.
    for (f.blocks.items, 0..) |block, index| {
        if (block.inst_end <= block.inst_start or block.inst_end > ops.len) return unknown;
        const end = block.inst_end - 1;
        switch (ops[end].terminator() orelse return unknown) {
            .ret => {},
            .jump, .branch => {
                for (f.insts.get(end).edges()) |target| {
                    if (target != ssa.NONE and (target <= index or target >= f.blocks.items.len)) out.removable = false;
                }
            },
            .trap => {
                out.pure = false;
                out.nounwind = false;
                out.removable = false;
            },
            .unwind => return unknown,
        }
    }
    for (f.blocks.items) |block| {
        const is_trap_blk = ops[block.inst_end - 1] == .trap;
        for (block.inst_start..block.inst_end) |idx| {
            const op = ops[idx];
            const lhs = f.insts.items(.lhs)[idx];
            const target = f.insts.items(.aux)[idx];
            switch (op) {
                .block, .branch, .jump, .ret, .phi, .param, .nop, .copy, .const_u64, .reinterpret, .select, .gep => {},
                .str_ptr, .global_addr, .extern_addr, .fn_ptr, .stack_alloc => {},
                .v128,
                .add,
                .sub,
                .mul,
                .umulh,
                .smulh,
                .adds_c,
                .subs_b,
                .bit_and,
                .bit_or,
                .bit_xor,
                .shl,
                .lsr,
                .asr,
                .ror,
                .ror32,
                => {},
                .cmp_eq, .cmp_ne, .cmp_lt, .cmp_le, .cmp_ult, .cmp_ule => {},
                .fadd, .fsub, .fmul, .fdiv, .fcmp_eq, .fcmp_ne, .fcmp_lt, .fcmp_le, .fneg, .fsqrt => {},
                .u64_to_f64, .i64_to_f64, .f64_to_u64, .f64_to_i64, .float_resize => {},
                .trap => {
                    out.pure = false;
                    out.nounwind = false;
                    out.removable = false;
                },
                .call => {
                    if (is_trap_blk) {
                        out.pure = false;
                        out.nounwind = false;
                        out.removable = false;
                        continue;
                    }
                    if (target >= facts.len) return unknown;
                    const callee = facts[target];
                    if (callee.noreturn_) {
                        out.pure = false;
                        out.nounwind = false;
                        out.removable = false;
                    } else {
                        out.pure = out.pure and callee.pure;
                        out.nounwind = out.nounwind and callee.nounwind;
                        out.removable = out.removable and callee.removable;
                        if (callee.readonly) {
                            // Read-only callee preserves both readonly and writes_only_arg0.
                        } else if (callee.writes_only_arg0) {
                            const cargs = f.callArgsOf(idx);
                            const place: Origin = if (cargs.len >= 1) ptrOrigin(f, cargs[0]) else .{ .of = .other };
                            const orig = place.of;
                            if (orig != .local) out.readonly = false;
                            if (orig == .arg0) {
                                // The first operand of a call with two results is the caller's slot, not an argument.
                                if (callee.written_end == 0 or f.insts.items(.ty)[idx].isPair()) {
                                    written.lose();
                                } else {
                                    written.add(
                                        if (place.at) |n| n +| callee.written_first else null,
                                        callee.written_end - callee.written_first,
                                    );
                                }
                            }
                            if (orig == .other or (is_pair and orig == .arg0)) out.writes_only_arg0 = false;
                        } else {
                            out.readonly = false;
                            out.writes_only_arg0 = false;
                        }
                    }
                },
                .load8, .load16, .load32, .load64, .load128, .peek128, .memchr => {
                    out.pure = false;
                    out.removable = false;
                },
                .store8, .store16, .store32, .store64, .store128 => {
                    out.pure = false;
                    out.removable = false;
                    const place = ptrOrigin(f, lhs);
                    switch (place.of) {
                        .local => {},
                        .arg0 => {
                            written.add(if (place.at) |n| n +| target else null, op.accessWidth());
                            out.readonly = false;
                            if (is_pair) out.writes_only_arg0 = false;
                        },
                        .other => {
                            out.readonly = false;
                            out.writes_only_arg0 = false;
                        },
                    }
                },
                .vector => {
                    out.pure = false;
                    out.readonly = false;
                    out.writes_only_arg0 = false;
                    out.removable = false;
                },
                // Division can trap even though it neither unwinds nor touches memory.
                .udiv, .sdiv, .urem => out.removable = false,
                // Removable would let a call of it run before the test that the processor has the instruction.
                .encoded, .vfma => out.removable = false,
                .call_indirect => {
                    if (f.unwinds(idx)) return unknown;
                    // Blaze guarantees canonical C-library semantics for `derived.library` (see `derived.zig` & `cfg.zig`).
                    const kind = derived.library(module, f, idx) orelse return unknown;
                    out.pure = false;
                    out.removable = false;
                    if (kind.isReadOnly()) continue;
                    const cargs = f.callArgsOf(idx);
                    const place: Origin = if (cargs.len >= 1) ptrOrigin(f, cargs[0]) else .{ .of = .other };
                    switch (place.of) {
                        .local => {},
                        .arg0 => {
                            if (cargs.len >= 3 and f.insts.items(.op)[cargs[2]] == .const_u64) {
                                const len = f.constValueAt(cargs[2]);
                                if (len != 0) written.add(place.at, len);
                            } else written.lose();
                            out.readonly = false;
                            if (is_pair) out.writes_only_arg0 = false;
                        },
                        .other => {
                            out.readonly = false;
                            out.writes_only_arg0 = false;
                        },
                    }
                },
                .argument_area, .thread_addr => return unknown,
                .caught,
                .unwind,
                .syscall,
                .sfi_load8,
                .sfi_load64,
                .sfi_store8,
                .sfi_store64,
                => return unknown,
                .atomic_load, .atomic_store, .atomic_cas, .atomic_fence, .atomic_rmw_xchg => return unknown,
                .atomic_rmw_add, .atomic_rmw_sub, .atomic_rmw_and, .atomic_rmw_or, .atomic_rmw_xor => return unknown,
            }
        }
    }
    written.tell(&out);
    return out;
}

/// `Attributes.lent` and `Attributes.unwritten`.
fn borrows(
    f: *const ssa.Function,
    module: *const ssa.Module,
    facts: ssa.CalleeFacts,
    from: []derived.Mask,
    out: *Attrs,
) void {
    if (f.machine != null or f.blocks.items.len == 0 or f.convention != .system) return;
    // A parameter without an instruction is one that nobody reads, such as the `&self` of an allocator without fields.
    const all: derived.Mask = (@as(derived.Mask, 1) << @min(f.param_count, 32)) - 1;
    for (f.insts.items(.op), f.insts.items(.aux), from) |op, aux, *mask| {
        if (op == .argument_area) return;
        mask.* = if (op == .param and aux < 32) @as(derived.Mask, 1) << @intCast(aux) else 0;
    }
    derived.spread(f, module, from);
    const fate = derived.fate(f, module, facts, from);
    out.lent = @truncate(all & ~fate.kept);
    out.unwritten = @truncate(all & ~fate.kept & ~fate.written);
}

const Access = @import("memory_ssa.zig").Access;
const Id = ssa.ValueId;

/// The instruction ids refer to the unmodified function. A barrier names
/// a missing proof, not a claim that every execution observes both effects.
pub const Edge = struct {
    before: Id,
    after: Id,
    reason: enum {
        value,
        overlap,
        possible_alias,
        fault,
        call,
        capability,
        row,
        control,
        floating_environment,
        observable,
    },
};

pub const Answer = union(enum) {
    ordered: []const Edge,
    independent,
    missing_line,
    control_flow,
    limit,
};

/// Query the implicit graph without building a quadratic table. The caller
/// owns an ordered path. Zero is reserved for instructions without a line.
pub fn whyOrdered(
    a: Allocator,
    module: *const ssa.Module,
    function: ssa.FnId,
    lines: []const u32,
    left: u32,
    right: u32,
) !Answer {
    return explain(a, module, &module.functions.items[function], lines, left, right, .{});
}

/// Source observations can veto motion. Empty rows never certify a call.
pub const Observations = struct {
    rows: []const u10 = &.{},
    capabilities: []const u16 = &.{},
};

pub fn explain(
    a: Allocator,
    module: *const ssa.Module,
    f: *const ssa.Function,
    lines: []const u32,
    left: u32,
    right: u32,
    observations: Observations,
) !Answer {
    std.debug.assert(f.insts.len == lines.len);
    if (left == 0 or right == 0 or left == right) return .missing_line;
    var first: usize = lines.len;
    var last: usize = 0;
    var found_left = false;
    var found_right = false;
    for (lines, 0..) |line, i| {
        if (line != left and line != right) continue;
        first = @min(first, i);
        last = i;
        found_left = found_left or line == left;
        found_right = found_right or line == right;
    }
    if (!found_left or !found_right) return .missing_line;
    if (last - first >= 1024) return .limit;
    for (f.blocks.items, 0..) |block, index| {
        if (block.inst_end <= first or block.inst_end > last) continue;
        const term = f.insts.get(block.inst_end - 1);
        if (term.op != .jump or term.aux != index + 1 or f.blocks.items[index + 1].preds_len != 1) return .control_flow;
    }
    const facts = try infer(a, module);
    defer a.free(facts);
    const graph = Graph{
        .f = f,
        .facts = facts,
        .lines = lines[first .. last + 1],
        .base = @intCast(first),
        .observations = observations,
    };
    const parents = try a.alloc(?Edge, graph.lines.len);
    defer a.free(parents);
    if (try graph.path(a, parents, left, right)) |p| return .{ .ordered = p };
    if (try graph.path(a, parents, right, left)) |p| return .{ .ordered = p };
    return .independent;
}

const Graph = struct {
    f: *const ssa.Function,
    facts: []const Attrs,
    observations: Observations,
    lines: []const u32,
    base: Id,

    fn path(g: Graph, a: Allocator, parents: []?Edge, from: u32, to: u32) !?[]const Edge {
        @memset(parents, null);
        for (g.lines, 0..) |line, j| {
            if (line == from) continue;
            for (g.lines[0..j], 0..) |prior, i| {
                if (prior != from and parents[i] == null) continue;
                parents[j] = g.edge(g.base + @as(Id, @intCast(i)), g.base + @as(Id, @intCast(j))) orelse continue;
                if (line != to) break;
                var count: usize = 0;
                var k = j;
                while (parents[k]) |e| {
                    std.debug.assert(e.before < e.after);
                    k = e.before - g.base;
                    count += 1;
                }
                const result = try a.alloc(Edge, count);
                k = j;
                while (parents[k]) |e| {
                    count -= 1;
                    result[count] = e;
                    k = e.before - g.base;
                }
                return result;
            }
        }
        return null;
    }

    fn edge(g: Graph, i: Id, j: Id) ?Edge {
        const x = g.f.insts.get(i);
        const y = g.f.insts.get(j);
        const uses = switch (y.op.operands()) {
            .none => false,
            .lhs => y.lhs == i,
            .pair => y.lhs == i or y.rhs == i,
            .triple => y.lhs == i or y.rhs == i or y.aux == i,
            .arguments, .indirect => (y.op == .call_indirect and y.aux == i) or
                mem.findScalar(Id, g.f.callArgsOf(j), i) != null,
        };
        var result = Edge{ .before = i, .after = j, .reason = .value };
        if (uses) return result;
        const before = g.effect(i, x) orelse return null;
        const after = g.effect(j, y) orelse return null;
        result.reason = if (before == .observable) after else before;
        if (x.op.accessWidth() != 0 and y.op.accessWidth() != 0) {
            const p = address(g.f, x);
            const q = address(g.f, y);
            if ((x.op.isStore() or y.op.isStore()) and p.overlapsExact(q, g.f)) {
                result.reason = if (p.ptr == q.ptr) .overlap else .possible_alias;
            } else if (safe(g.f, p) and safe(g.f, q)) return null else result.reason = .fault;
        }
        return result;
    }

    fn address(f: *const ssa.Function, inst: ssa.Inst) Access {
        return Access.init(f, inst.lhs, if (inst.op.isStore()) inst.aux else inst.rhs, inst.op.accessWidth());
    }

    fn safe(f: *const ssa.Function, addr: Access) bool {
        if (addr.base == .slot or addr.safe(f)) return true;
        const proof = f.borrow(addr.ptr) orelse return false;
        return @as(u64, addr.offset) + addr.width <= proof.whole();
    }

    fn effect(g: Graph, i: Id, inst: ssa.Inst) ?@FieldType(Edge, "reason") {
        return switch (inst.op) {
            .block, .jump, .phi, .param, .nop, .copy, .const_u64, .reinterpret, .select, .gep, .v128 => null,
            .add,
            .sub,
            .mul,
            .umulh,
            .smulh,
            .adds_c,
            .subs_b,
            .bit_and,
            .bit_or,
            .bit_xor,
            .shl,
            .lsr,
            .asr,
            .ror,
            .ror32,
            => null,
            .cmp_eq, .cmp_ne, .cmp_lt, .cmp_le, .cmp_ult, .cmp_ule => null,
            .str_ptr, .global_addr, .extern_addr, .thread_addr, .fn_ptr => null,
            .branch, .ret, .unwind, .trap => .control,
            .call => blk: {
                const obs = g.observations;
                if (inst.aux < obs.capabilities.len and obs.capabilities[inst.aux] != 0) break :blk .capability;
                if (inst.aux < obs.rows.len and obs.rows[inst.aux] != 0) break :blk .row;
                break :blk if (Attrs.movable(g.facts, g.f, i)) null else .call;
            },
            .call_indirect => .call,
            .udiv,
            .sdiv,
            .urem,
            .encoded,
            .vfma,
            .memchr,
            .peek128,
            .sfi_load8,
            .sfi_load64,
            .sfi_store8,
            .sfi_store64,
            => .fault,
            .load8,
            .load16,
            .load32,
            .load64,
            .load128,
            .store8,
            .store16,
            .store32,
            .store64,
            .store128,
            => .observable,
            .stack_alloc, .argument_area, .vector, .caught, .syscall => .observable,
            .atomic_load, .atomic_store, .atomic_cas, .atomic_fence, .atomic_rmw_xchg => .observable,
            .atomic_rmw_add, .atomic_rmw_sub, .atomic_rmw_and, .atomic_rmw_or, .atomic_rmw_xor => .observable,
            .fadd, .fsub, .fmul, .fdiv, .fcmp_eq, .fcmp_ne, .fcmp_lt, .fcmp_le, .fneg, .fsqrt => .floating_environment,
            .u64_to_f64, .i64_to_f64, .f64_to_u64, .f64_to_i64, .float_resize => .floating_environment,
        };
    }
};

test "a function tells which bytes behind its first argument it writes" {
    const t = std.testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var m: ssa.Module = .{};
    // Two fields, the same through a call for a part of a larger value, and a place that is not known.
    for (0..3) |k| {
        var b = try ssa.SsaBuilder.init(a, "writes", &.{ .ptr, .u64 }, .void);
        b.switchToBlock(try b.createBlock());
        const p = try b.param(0);
        const n = try b.param(1);
        switch (k) {
            0 => {
                try b.store32(p, n, 8);
                try b.store64(try b.add(p, try b.constU64(16)), n, 0);
            },
            1 => _ = try b.call(0, .void, &.{ try b.add(p, try b.constU64(32)), n }),
            else => try b.store64(try b.gep(p, n, 8), n, 0),
        }
        try b.ret(null);
        try m.functions.append(a, try b.finish());
    }
    const facts = try infer(a, &m);
    for (facts, [_][2]u8{ .{ 8, 24 }, .{ 40, 56 }, .{ 0, 0 } }) |fact, range| {
        try t.expect(fact.writes_only_arg0);
        try t.expectEqual(range, [2]u8{ fact.written_first, fact.written_end });
    }
}

test "a function tells which addresses it does not keep" {
    const t = std.testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var m: ssa.Module = .{};
    // Reads one, stores the other's address, returns the last; then gives all three to that function; then a loop.
    for (0..3) |k| {
        var b = try ssa.SsaBuilder.init(a, "keeps", &.{ .ptr, .ptr, .ptr }, .ptr);
        const entry = try b.createBlock();
        b.switchToBlock(entry);
        try b.sealBlock(entry);
        const p = [_]ssa.ValueId{ try b.param(0), try b.param(1), try b.param(2) };
        switch (k) {
            0 => {
                try b.store64(p[0], try b.add(p[1], try b.load64(p[0], 8)), 0);
                try b.ret(try b.gep(p[2], try b.load64(p[0], 0), 8));
            },
            1 => try b.ret(try b.call(0, .ptr, &.{ p[1], p[2], p[0] })),
            else => {
                const head = try b.createBlock();
                const exit = try b.createBlock();
                try b.writeVar(0, entry, p[0]);
                try b.jump(head);
                b.switchToBlock(head);
                const at = try b.readVar(0, head);
                try b.writeVar(0, head, try b.add(at, try b.load64(p[1], 0)));
                try b.branch(try b.cmp(.cmp_ult, at, p[1]), head, exit);
                try b.sealBlock(head);
                b.switchToBlock(exit);
                try b.sealBlock(exit);
                try b.ret(try b.readVar(0, exit));
            },
        }
        try m.functions.append(a, try b.finish());
    }
    // One that does not look at what it gets.
    var idle = try ssa.SsaBuilder.init(a, "idle", &.{ .ptr, .ptr, .ptr }, .ptr);
    const only = try idle.createBlock();
    idle.switchToBlock(only);
    try idle.sealBlock(only);
    try idle.ret(try idle.param(1));
    try m.functions.append(a, try idle.finish());
    // The third one loses its first parameter, which it returns, and only reads by way of the others.
    for (try infer(a, &m), [_]u16{ 0b001, 0b010, 0b110, 0b101 }, [_]u16{ 0, 0, 0b110, 0b101 }) |fact, kept, read| {
        try t.expectEqual(kept, fact.lent);
        try t.expectEqual(read, fact.unwritten);
    }
}

test "effects infers readonly, nounwind, and arg0 write ranges through memcmp/memcpy/memset" {
    const t = std.testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var m: ssa.Module = .{};
    const s_memcmp = try m.internExternSym(a, "memcmp");
    const s_bcmp = try m.internExternSym(a, "bcmp");
    const s_strlen = try m.internExternSym(a, "strlen");
    const s_memcpy = try m.internExternSym(a, "memcpy");
    const s_memset = try m.internExternSym(a, "memset");
    const s_unknown = try m.internExternSym(a, "custom_fn");
    // 0: memcmp -> readonly + nounwind + writes_only_arg0
    // 1: memcpy into local stack_alloc -> readonly + nounwind + writes_only_arg0
    // 2: memcpy into arg0 + 8 (len 16) -> !readonly + nounwind + writes_only_arg0 + [8, 24)
    // 3: memset into arg1 -> !readonly + nounwind + !writes_only_arg0
    // 4: unknown extern call_indirect -> unknown
    // 5: bcmp -> readonly + nounwind + writes_only_arg0
    // 6: strlen -> readonly + nounwind + writes_only_arg0
    for (0..7) |k| {
        var b = try ssa.SsaBuilder.init(a, "lib", &.{ .ptr, .ptr, .u64 }, .u64);
        b.switchToBlock(try b.createBlock());
        const p0 = try b.param(0);
        const p1 = try b.param(1);
        const n = try b.param(2);
        const slot = try b.stackAlloc(16, 8);
        const res = switch (k) {
            0 => try b.callIndirect(try b.externAddr(s_memcmp), .u64, &.{ p0, p1, n }),
            1 => try b.callIndirect(try b.externAddr(s_memcpy), .u64, &.{ slot, p0, try b.constU64(16) }),
            2 => try b.callIndirect(
                try b.externAddr(s_memcpy),
                .u64,
                &.{ try b.add(p0, try b.constU64(8)), p1, try b.constU64(16) },
            ),
            3 => try b.callIndirect(try b.externAddr(s_memset), .u64, &.{ p1, try b.constU64(0), try b.constU64(16) }),
            4 => try b.callIndirect(try b.externAddr(s_unknown), .u64, &.{ p0, p1, n }),
            5 => try b.callIndirect(try b.externAddr(s_bcmp), .u64, &.{ p0, p1, n }),
            else => try b.callIndirect(try b.externAddr(s_strlen), .u64, &.{p0}),
        };
        try b.ret(res);
        try m.functions.append(a, try b.finish());
    }
    const facts = try infer(a, &m);
    try t.expect(facts[0].readonly and facts[0].nounwind and facts[0].writes_only_arg0);
    try t.expect(facts[1].readonly and facts[1].nounwind and facts[1].writes_only_arg0);
    try t.expect(!facts[2].readonly and facts[2].nounwind and facts[2].writes_only_arg0);
    try t.expectEqual([2]u8{ 8, 24 }, [2]u8{ facts[2].written_first, facts[2].written_end });
    try t.expect(!facts[3].readonly and facts[3].nounwind and !facts[3].writes_only_arg0);
    try t.expect(!facts[4].readonly and !facts[4].nounwind and !facts[4].writes_only_arg0);
    try t.expect(facts[5].readonly and facts[5].nounwind and facts[5].writes_only_arg0);
    try t.expect(facts[6].readonly and facts[6].nounwind and facts[6].writes_only_arg0);

    // Boundary lengths on C-library arg0 writes: 0, 247 (8+247=255), 248 (overflows 255), maxInt(u64) (no u64
    // overflow).
    var m2: ssa.Module = .{};
    const s_set2 = try m2.internExternSym(a, "memset");
    const lens = [_]u64{ 0, 247, 248, math.maxInt(u64) };
    for (lens) |len| {
        var b = try ssa.SsaBuilder.init(a, "len_bound", &.{.ptr}, .u64);
        b.switchToBlock(try b.createBlock());
        const p0 = try b.param(0);
        const res = try b.callIndirect(
            try b.externAddr(s_set2),
            .u64,
            &.{ try b.add(p0, try b.constU64(8)), try b.constU64(0), try b.constU64(len) },
        );
        try b.ret(res);
        try m2.functions.append(a, try b.finish());
    }
    const f2 = try infer(a, &m2);
    try t.expectEqual([2]u8{ 0, 0 }, [2]u8{ f2[0].written_first, f2[0].written_end });
    try t.expectEqual([2]u8{ 8, 255 }, [2]u8{ f2[1].written_first, f2[1].written_end });
    try t.expectEqual([2]u8{ 0, 0 }, [2]u8{ f2[2].written_first, f2[2].written_end });
    try t.expectEqual([2]u8{ 0, 0 }, [2]u8{ f2[3].written_first, f2[3].written_end });
    for (f2) |fact| try t.expect(fact.writes_only_arg0 and fact.nounwind and !fact.readonly);

    // Calling a callee with unknown arg0 range (`written_end == 0`) followed by a known store must keep range lost!
    var m3: ssa.Module = .{};
    {
        var inner = try ssa.SsaBuilder.init(a, "inner", &.{ .ptr, .u64 }, .void);
        inner.switchToBlock(try inner.createBlock());
        const p = try inner.param(0);
        const idx = try inner.param(1);
        try inner.store64(try inner.gep(p, idx, 8), try inner.constU64(42), 0);
        try inner.ret(null);
        try m3.functions.append(a, try inner.finish());
    }
    {
        var wrap = try ssa.SsaBuilder.init(a, "wrapper", &.{ .ptr, .u64 }, .void);
        wrap.switchToBlock(try wrap.createBlock());
        const p = try wrap.param(0);
        const idx = try wrap.param(1);
        _ = try wrap.call(0, .void, &.{ p, idx });
        try wrap.store64(p, try wrap.constU64(1), 0);
        try wrap.ret(null);
        try m3.functions.append(a, try wrap.finish());
    }
    const f3 = try infer(a, &m3);
    try t.expect(f3[1].writes_only_arg0);
    try t.expectEqual([2]u8{ 0, 0 }, [2]u8{ f3[1].written_first, f3[1].written_end });
}

test "effects.Cache matches fresh infer across acyclic, cyclic, and broken-cycle incremental edits" {
    const t = std.testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();

    // Build a 6-function graph:
    // 0 (caller of cycle) -> 1
    // 1 <-> 2 (cycle, 2 reads memory)
    // 3 (acyclic caller) -> 4 -> 5 (pure leaf)
    var m: ssa.Module = .{};
    const makeFn = struct {
        fn build(alloc: Allocator, name: []const u8, callee: ?ssa.FnId, load_mem: bool, store_mem: bool) !ssa.Function {
            var b = try ssa.SsaBuilder.init(alloc, name, &.{ .ptr, .u64 }, .u64);
            b.switchToBlock(try b.createBlock());
            const p = try b.param(0);
            const x = try b.param(1);
            if (store_mem) try b.store64(p, x, 0);
            const v = if (load_mem) try b.load64(p, 0) else try b.add(x, try b.constU64(1));
            const out = if (callee) |cid| try b.call(cid, .u64, &.{ p, v }) else v;
            try b.ret(out);
            return try b.finish();
        }
    }.build;
    _ = try m.addFunction(a, try makeFn(a, "f0", 1, false, false));
    _ = try m.addFunction(a, try makeFn(a, "f1", 2, false, false));
    _ = try m.addFunction(a, try makeFn(a, "f2", 1, true, false));
    _ = try m.addFunction(a, try makeFn(a, "f3", 4, false, false));
    _ = try m.addFunction(a, try makeFn(a, "f4", 5, false, false));
    _ = try m.addFunction(a, try makeFn(a, "f5", null, false, false));

    var cache = Cache.init();
    defer cache.deinit();

    // Initial full build
    const got0 = try cache.refresh(&m, null, null);
    const exp0 = try infer(a, &m);
    try t.expectEqualSlices(Attrs, exp0, got0);

    // Edit 1: make leaf f5 write memory (propagates up to f4 and f3 only)
    const f5_edit = try makeFn(a, "f5", null, false, true);
    m.functions.items[5] = f5_edit;
    var dirty = [_]bool{ false, false, false, false, false, true };
    const got1 = try cache.refresh(&m, &dirty, null);
    const exp1 = try infer(a, &m);
    try t.expectEqualSlices(Attrs, exp1, got1);

    // Edit 2: break cycle 1 <-> 2 by removing f2's call to f1 (f1 and f0 must see f2's new acyclic facts)
    const f2_break = try makeFn(a, "f2", null, false, false);
    m.functions.items[2] = f2_break;
    dirty = .{ false, false, true, false, false, false };
    const got2 = try cache.refresh(&m, &dirty, null);
    const exp2 = try infer(a, &m);
    try t.expectEqualSlices(Attrs, exp2, got2);

    // Edit 3: re-introduce cycle 2 -> 0 (enlarging cycle to 0 -> 1 -> 2 -> 0)
    const f2_cycle = try makeFn(a, "f2", 0, false, false);
    m.functions.items[2] = f2_cycle;
    dirty = .{ false, false, true, false, false, false };
    const got3 = try cache.refresh(&m, &dirty, null);
    const exp3 = try infer(a, &m);
    try t.expectEqualSlices(Attrs, exp3, got3);

    // Edit 4: 0 -> 2 <-> 1, then remove edge 0 -> 2 (flips DFS entry into cycle {1, 2} from 2 to 1),
    // then add edge 0 -> 2 back from previously acyclic 0 (flips DFS entry back from 1 to 2).
    const f0_to2 = try makeFn(a, "f0", 2, false, false);
    const f1_to2 = try makeFn(a, "f1", 2, false, false);
    const f2_to1 = try makeFn(a, "f2", 1, true, false);
    m.functions.items[0] = f0_to2;
    m.functions.items[1] = f1_to2;
    m.functions.items[2] = f2_to1;
    dirty = .{ true, true, true, false, false, false };
    const got4a = try cache.refresh(&m, &dirty, null);
    try t.expectEqualSlices(Attrs, try infer(a, &m), got4a);
    const f0_none = try makeFn(a, "f0", null, false, false);
    m.functions.items[0] = f0_none;
    dirty = .{ true, false, false, false, false, false };
    const got4b = try cache.refresh(&m, &dirty, null);
    try t.expectEqualSlices(Attrs, try infer(a, &m), got4b);
    {
        var b1 = try ssa.SsaBuilder.init(a, "f1_ignore", &.{ .ptr, .u64 }, .u64);
        b1.switchToBlock(try b1.createBlock());
        const slot = try b1.stackAlloc(8, 8);
        const res1 = try b1.call(2, .u64, &.{ slot, try b1.param(1) });
        try b1.ret(res1);
        const f1_ign = try b1.finish();
        m.functions.items[1] = f1_ign;
        var b2 = try ssa.SsaBuilder.init(a, "f2_fwd", &.{ .ptr, .u64 }, .u64);
        b2.switchToBlock(try b2.createBlock());
        const res2 = try b2.call(1, .u64, &.{ try b2.param(0), try b2.param(1) });
        try b2.ret(res2);
        const f2_fwd = try b2.finish();
        m.functions.items[2] = f2_fwd;
        dirty = .{ false, true, true, false, false, false };
        try t.expectEqualSlices(Attrs, try infer(a, &m), try cache.refresh(&m, &dirty, null));
        const f0_readd = try makeFn(a, "f0", 2, false, false);
        m.functions.items[0] = f0_readd;
        dirty = .{ true, false, false, false, false, false };
        try t.expectEqualSlices(Attrs, try infer(a, &m), try cache.refresh(&m, &dirty, null));

        // Edit 5: f0 calls BOTH cycle {1, 2} and acyclic leaf f5; an intermediate edit to f5 must NOT
        // clear `was_residual[0]`, so a subsequent removal of f0 -> 2 still refreshes cycle {1, 2}.
        var b0 = try ssa.SsaBuilder.init(a, "f0_both", &.{ .ptr, .u64 }, .u64);
        b0.switchToBlock(try b0.createBlock());
        const r_cyc = try b0.call(2, .u64, &.{ try b0.param(0), try b0.param(1) });
        const r_leaf = try b0.call(5, .u64, &.{ try b0.param(0), r_cyc });
        try b0.ret(r_leaf);
        const f0_both = try b0.finish();
        m.functions.items[0] = f0_both;
        dirty = .{ true, false, false, false, false, false };
        try t.expectEqualSlices(Attrs, try infer(a, &m), try cache.refresh(&m, &dirty, null));
        // Intermediate edit to unrelated leaf f5 (causes f0 to be peeled in Kahn's wave while {1, 2} stay outside).
        const f5_again = try makeFn(a, "f5", null, false, false);
        m.functions.items[5] = f5_again;
        dirty = .{ false, false, false, false, false, true };
        try t.expectEqualSlices(Attrs, try infer(a, &m), try cache.refresh(&m, &dirty, null));
        // Now remove edge f0 -> 2: DFS entry into {1, 2} flips back from 2 to 1 and must match fresh infer!
        const f0_drop = try makeFn(a, "f0", 5, false, false);
        m.functions.items[0] = f0_drop;
        dirty = .{ true, false, false, false, false, false };
        try t.expectEqualSlices(Attrs, try infer(a, &m), try cache.refresh(&m, &dirty, null));

        // Edit 6: mixed calling convention — a `.win64` caller (f0) calling into a `.system` cycle {1, 2}
        // still drives DFS discovery order in `infer()`, so `Cache` must collect its `.call` edges too.
        var f0_win = try makeFn(a, "f0_win", 2, false, false);
        f0_win.convention = .win64;
        m.functions.items[0] = f0_win;
        dirty = .{ true, false, false, false, false, false };
        try t.expectEqualSlices(Attrs, try infer(a, &m), try cache.refresh(&m, &dirty, null));

        // Edit 7: residual caller f0 adds and removes a non-residual leaf callee (f4 -> f5) without touching
        // its edge into cycle {1, 2}; `residualEdgesDiffer` stays false and cached cyclic facts match `infer()`.
        var b0_leaf = try ssa.SsaBuilder.init(a, "f0_add_leaf", &.{ .ptr, .u64 }, .u64);
        b0_leaf.switchToBlock(try b0_leaf.createBlock());
        const rc = try b0_leaf.call(2, .u64, &.{ try b0_leaf.param(0), try b0_leaf.param(1) });
        const rl = try b0_leaf.call(4, .u64, &.{ try b0_leaf.param(0), rc });
        try b0_leaf.ret(rl);
        const f0_add_leaf = try b0_leaf.finish();
        m.functions.items[0] = f0_add_leaf;
        dirty = .{ true, false, false, false, false, false };
        try t.expectEqualSlices(Attrs, try infer(a, &m), try cache.refresh(&m, &dirty, null));
        const f0_only_cyc = try makeFn(a, "f0_only_cyc", 2, false, false);
        m.functions.items[0] = f0_only_cyc;
        dirty = .{ true, false, false, false, false, false };
        try t.expectEqualSlices(Attrs, try infer(a, &m), try cache.refresh(&m, &dirty, null));

        var cache_fresh = Cache.init();
        defer cache_fresh.deinit();
        try t.expectEqualSlices(Attrs, try infer(a, &m), try cache_fresh.refresh(&m, null, null));
    }
}

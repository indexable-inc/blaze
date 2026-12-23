const Trace = @import("../explain.zig").Trace;
const ssa = @import("../ssa/mod.zig");
const std = @import("std");
const Allocator = std.mem.Allocator;
const l1 = @import("../../l1_frontier.zig");
const Inst = ssa.Inst;
const Module = ssa.Module;
const PhiIncoming = ssa.PhiIncoming;
const ValueId = ssa.ValueId;
const BlockId = ssa.BlockId;
const NONE = ssa.NONE;
const call_graph = @import("call_graph.zig");

const Replacement = union(enum) { none, operation, param: u8, forward };

/// A lowered call can leave a jump to its continuation. The linear
/// remapper can fuse these blocks only in execution order.
fn nativeResult(f: *const ssa.Function) ?Inst {
    if ((f.attrs.inlining != .hint and f.attrs.inlining != .always) or f.attrs.cold or f.attrs.noreturn_ or f.ret_type.isPair()) return null;
    const n: usize = f.param_count;
    if (f.insts.len < n + 2 or f.insts.len > n + 10) return null;
    return linearResult(f, f.ret_type);
}

fn linearResult(f: *const ssa.Function, result_type: ssa.IrType) ?Inst {
    const blocks = f.blocks.items;
    if (blocks.len == 0) return null;
    const end = f.insts.get(f.insts.len - 1);
    if (end.op != .ret or end.lhs == NONE or end.lhs == 0 or f.insts.items(.ty)[end.lhs] != result_type) return null;
    for (blocks[0 .. blocks.len - 1], 1..) |block, next| {
        const jump = f.insts.get(block.inst_end - 1);
        if (jump.op != .jump or jump.aux != next) return null;
    }
    return end;
}

/// The pair ABI passes the caller's destination before the real arguments.
/// Write there only at return, after any possibly aliasing argument access.
fn pairLeaf(f: *const ssa.Function) bool {
    const end = f.insts.len;
    // Same budget as nativeResult plus the slot and two output stores.
    // A zero literal can use the zero register when selecting either word.
    if (f.ret_type != .pair64 or f.attrs.cold or f.attrs.noreturn_ or end < 5 or end > @as(usize, f.param_count) + 14) return false;
    var cost = end;
    const slot = (linearResult(f, .ptr) orelse return false).lhs;
    if (!f.pairSlot(slot, f.ret_type) or f.insts.items(.aux)[slot] != NONE) return false;
    for (0..2) |word| {
        const store = f.insts.get(end - 3 + word);
        if (store.op != .store64 or store.lhs != slot or store.aux != 8 * word or store.rhs == slot) return false;
    }
    // The private slot must not be observed or escape before its final stores.
    for (1..end - 3) |i| {
        if (i == slot) continue;
        const x = f.insts.get(i);
        if (x.op == .const_u64 and x.constVal() == 0) cost -= 1;
        if (x.op == .block or x.op == .jump or x.op == .param) continue;
        if (!substitutable(x.op) and !x.op.isStore()) return false;
        switch (x.op.operands()) {
            .none => {},
            .lhs => if (x.lhs == slot) return false,
            .pair => if (x.lhs == slot or x.rhs == slot) return false,
            .triple => if (x.lhs == slot or x.rhs == slot or x.aux == slot) return false,
            .arguments, .indirect => return false,
        }
    }
    return cost <= @as(usize, f.param_count) + 13;
}

/// Plain reads stay at their original call site, once and in order. This
/// permission is local to substitution: a load is not a pure expression.
fn substitutable(op: ssa.Op) bool {
    return op.isPureValue() or (op.accessWidth() != 0 and !op.isStore());
}

fn singleOperation(f: *const ssa.Function) Replacement {
    const end = nativeResult(f) orelse return .none;
    const n: usize = f.param_count;
    const stop = f.blocks.items[0].inst_end - 1;
    // Every block after the first must be an empty continuation.
    if (stop < n + 1 or stop + 1 + 2 * (f.blocks.items.len - 1) != f.insts.len) return .none;
    for (f.insts.items(.op)[1..][0..n]) |op| if (op != .param) return .none;
    if (stop == n + 1) {
        if (end.lhs > n) return .none;
        if (!f.ret_type.isInt() and f.ret_type != .ptr) return .none;
        return .{ .param = @intCast(end.lhs) };
    }
    if (stop != n + 2 or end.lhs != n + 1) return .none;
    const result = f.insts.get(n + 1);
    if (result.op == .call) return .forward;
    return if (substitutable(result.op)) .operation else .none;
}

/// Follow only a direct projection. A second forwarder (including a
/// recursive call) cannot qualify, independent of traversal order.
fn forwarded(f: *const ssa.Function, funcs: []const ssa.Function, eligible: []const Replacement) ?ValueId {
    const i = @as(usize, f.param_count) + 1;
    const target = f.insts.items(.aux)[i];
    if (target >= funcs.len or eligible[target] != .param) return null;
    const callee = &funcs[target];
    const args = f.callArgsOf(i);
    if (args.len != callee.param_count or f.ret_type != callee.ret_type) return null;
    for (args, callee.param_types[0..args.len]) |arg, ty| {
        if (arg == 0 or arg > f.param_count or f.insts.items(.ty)[arg] != ty) return null;
    }
    return args[callee.insts.items(.aux)[eligible[target].param]];
}

/// Arena-backed view borrowing unchanged columns from the input. Always
/// read a fixed set of callees per pass so traversal order cannot affect eligibility.
pub fn inlineSingle(a: Allocator, module: *const Module) !Module {
    var view = module.*;
    view.functions = try module.functions.clone(a);
    const funcs = module.functions.items;
    const eligible = try a.alloc(Replacement, funcs.len);
    defer a.free(eligible);
    for (funcs, eligible) |*f, *ok| ok.* = singleOperation(f);
    for (view.functions.items, 0..) |*caller, caller_id| {
        var shared = true;
        var edges = @import("remap.zig").Edges{ .ops = caller.insts.items(.op) };
        sites: while (edges.next(false)) |site| {
            const id = caller.insts.items(.aux)[site];
            if (id >= eligible.len or eligible[id] == .none or caller.unwinds(site)) continue;
            const f = &funcs[id];
            const args = caller.callArgsOf(site);
            if (args.len != f.param_count or caller.insts.items(.ty)[site] != f.ret_type) continue;
            var map: [ssa.MAX_PARAMS + 1]ValueId = undefined;
            for (1..args.len + 1) |i| {
                const arg = args[f.insts.items(.aux)[i]];
                if (caller.insts.items(.ty)[arg] != f.insts.items(.ty)[i]) continue :sites;
                map[i] = arg;
            }
            var result: Inst = switch (eligible[id]) {
                .none => unreachable,
                .operation => f.insts.get(args.len + 1),
                .param => |v| .{ .op = .copy, .ty = f.ret_type, .lhs = v },
                .forward => .{ .op = .copy, .ty = f.ret_type, .lhs = forwarded(f, funcs, eligible) orelse continue },
            };
            operands(&result, &map);
            if (shared) {
                caller.insts = try caller.insts.clone(a);
                shared = false;
            }
            if (Trace.get(&view, caller_id)) |t| try t.insert(&view, id, site, f, site, site + 1, @intCast(site), eligible[id] != .forward);
            caller.insts.set(site, result);
        }
    }
    try Trace.capture(&view, "inline");
    try nativeExpressions(a, &view);
    return view;
}

/// Tiny marked expressions can contain literals, reads and casts as
/// well as the operation itself. Reuse the SSA remapper only for callers
/// that need extra slots. The native view borrows all unchanged columns.
fn nativeExpressions(a: Allocator, view: *Module) !void {
    const funcs = view.functions.items;
    var leaves = try l1.DenseBitset.init(a, funcs.len);
    defer leaves.deinit(a);
    var any = false;
    candidates: for (funcs, 0..) |*f, id| {
        _ = nativeResult(f) orelse continue;
        if (f.insts.len < @as(usize, f.param_count) + 4) continue;
        for (f.blocks.items) |block| {
            for (f.insts.items(.op)[block.inst_start + 1 .. block.inst_end - 1]) |op| {
                if (op != .param and !substitutable(op)) continue :candidates;
            }
        }
        leaves.set(id);
        any = true;
    }
    if (!any) return;
    const graphs = try a.alloc(?Graph, funcs.len);
    defer a.free(graphs);
    @memset(graphs, null);
    var scratch = std.heap.ArenaAllocator.init(a);
    defer scratch.deinit();
    callers: for (funcs, 0..) |*caller, id| {
        if (caller.insts.len > 8192 or leaves.get(id)) continue;
        var added: usize = 0;
        var edges = @import("remap.zig").Edges{ .ops = caller.insts.items(.op) };
        while (edges.next(false)) |site| {
            if (!canInline(id, funcs, site, leaves, graphs)) continue;
            const f = &funcs[caller.insts.items(.aux)[site]];
            const args = caller.callArgsOf(site);
            if (args.len != f.param_count or caller.insts.items(.ty)[site] != f.ret_type) continue :callers;
            for (args, 0..) |arg, i| if (caller.insts.items(.ty)[arg] != f.param_types[i]) continue :callers;
            // Charge even elided parameters against the growth budget.
            added += f.insts.len - 3;
            if (added > 128) continue :callers;
        }
        if (added == 0) continue;
        _ = scratch.reset(.retain_capacity);
        try rewrite(a, scratch.allocator(), view, id, added, leaves, graphs, .borrowed);
    }
}

/// Inlines straight-line leaves and small control-flow graphs
/// directly at call sites across the module, returning the number of inlined call sites.
pub fn inlineSmallFunctions(allocator: Allocator, module: *Module, max_insts: usize) !u32 {
    return inlineSmallFunctionsTracked(allocator, module, max_insts, null, false, null);
}

// Last use is a traversal position, independent of the caller's ID.
const CallOrder = struct {
    ids: []const u32 = &.{},

    fn hotter(funcs: []const ssa.Function, lhs: u32, rhs: u32) bool {
        const l = funcs[lhs].profile_count;
        const r = funcs[rhs].profile_count;
        return if (l == r) lhs < rhs else l > r;
    }

    fn init(a: Allocator, funcs: []const ssa.Function, measured: usize) !CallOrder {
        if (measured == 0) return .{};
        const ids = try a.alloc(u32, funcs.len);
        var head: usize = 0;
        var tail = measured;
        for (funcs, 0..) |*f, id| {
            const next = if (f.profile_count > 0) &head else &tail;
            ids[next.*] = @intCast(id);
            next.* += 1;
        }
        std.mem.sortUnstable(u32, ids[0..measured], funcs, hotter);
        return .{ .ids = ids };
    }

    fn at(order: CallOrder, rank: usize) usize {
        return if (order.ids.len == 0) rank else order.ids[rank];
    }
};

pub fn inlineSmallFunctionsTracked(allocator: Allocator, module: *Module, max_insts: usize, modified: ?[]bool, specialize: bool, team: ?*pool.WorkPool) !u32 {
    return inlineActive(allocator, module, max_insts, modified, specialize, team, null);
}

pub fn inlineActive(allocator: Allocator, module: *Module, max_insts: usize, modified: ?[]bool, specialize: bool, team: ?*pool.WorkPool, work: ?*call_graph.Work) !u32 {
    if (modified) |mask| @memset(mask, false);
    const n_fns = module.functions.items.len;
    if (n_fns == 0) return 0;

    var scratch_arena = std.heap.ArenaAllocator.init(allocator);
    defer scratch_arena.deinit();
    const scratch = scratch_arena.allocator();

    var total: u32 = 0;

    // Classify eligible straight-line pure/leaf callees (`bb0 -> jump* -> ret`, no branches/loops/calls).
    var measured: usize = 0;
    const eligible = if (work) |w| w.leaves else try l1.DenseBitset.init(scratch, n_fns);
    for (module.functions.items, 0..) |*f, fi| {
        if (specialize) measured += @intFromBool(f.profile_count != 0);
        if (work) |w| if (!w.active[fi]) continue;
        eligible.clear(fi);
        if (f.attrs.inlining == .never) continue;
        const limit = switch (f.attrs.inlining) {
            .always => std.math.maxInt(usize),
            .hint => max_insts *| 2,
            .auto, .never => max_insts,
        };
        var ok = f.blocks.items.len >= 1 and f.blocks.items.len <= 64 and f.insts.len <= limit and f.insts.len >= 2;
        if (f.ret_type.isPair()) {
            if (ok and pairLeaf(f)) eligible.set(fi);
            continue;
        }
        if (ok) {
            const ops = f.insts.items(.op);
            const lhs = f.insts.items(.lhs);
            const aux = f.insts.items(.aux);
            var visited: u64 = 0;
            var cur: BlockId = 0;
            var steps: usize = 0;
            var reached_ret = false;
            var stack = false;
            while (steps < f.blocks.items.len) : (steps += 1) {
                const bit: u64 = @as(u64, 1) << @intCast(cur);
                if ((visited & bit) != 0) {
                    ok = false;
                    break;
                }
                visited |= bit;
                const binfo = f.blocks.items[cur];
                if (binfo.inst_end <= binfo.inst_start) {
                    ok = false;
                    break;
                }
                var ci = binfo.inst_start + 1;
                while (ci + 1 < binfo.inst_end) : (ci += 1) {
                    const op = ops[ci];
                    if (op == .stack_alloc) {
                        stack = true;
                        if (f.insts.items(.aux)[ci] != ssa.NONE) ok = false;
                    }
                    if (op == .argument_area or op == .call or op == .call_indirect or op == .syscall or op == .vector or op == .memchr or op == .phi or op == .jump or op == .branch or op == .ret) {
                        ok = false;
                        break;
                    }
                }
                if (!ok) break;
                const term_idx = binfo.inst_end - 1;
                switch (ops[term_idx].terminator() orelse {
                    ok = false;
                    break;
                }) {
                    .jump => {
                        const tgt = aux[term_idx];
                        if (tgt >= f.blocks.items.len) {
                            ok = false;
                            break;
                        }
                        cur = tgt;
                    },
                    .ret => {
                        var base = lhs[term_idx];
                        while (base != NONE and (ops[base] == .gep or ops[base] == .copy)) {
                            if (lhs[base] >= base) {
                                ok = false;
                                break;
                            }
                            base = lhs[base];
                        }
                        if (base != NONE and ops[base] == .stack_alloc) ok = false;
                        reached_ret = true;
                        break;
                    },
                    .branch, .unwind, .trap => {
                        ok = false;
                        break;
                    },
                }
            }
            if (!reached_ret or (stack and !localStack(f))) ok = false;
        }
        if (ok) eligible.set(fi);
    }

    const last_use = try scratch.alloc(usize, if (specialize and team != null) n_fns else 0);
    @memset(last_use, 0);
    const order = try CallOrder.init(scratch, module.functions.items, measured);
    const graphs = if (work) |w| w.graphs[0..n_fns] else try scratch.alloc(?Graph, n_fns);
    var silent: ?l1.DenseBitset = null;
    for (0..n_fns) |rank| {
        const i = order.at(rank);
        const f = &module.functions.items[i];
        if (work) |w| if (!w.active[i]) continue;
        graphs[i] = null;
        if (eligible.get(i)) continue;
        // Straight-line leaves have already proved they contain no calls.
        // Promote before classifying the remaining graphs, since a guard
        // changes both the block count and the caller instruction IDs.
        const promoted = try @import("devirt.zig").promote(allocator, module, i, specialize);
        if (Trace.get(module, i)) |t| try t.record(f, "devirt");
        if (modified) |mask| {
            mask[i] = promoted != 0;
            total += promoted;
        }
        if (try dropPads(allocator, scratch, module, i, &silent)) {
            if (modified) |mask| mask[i] = true;
            total += 1;
        }
        if (f.attrs.inlining != .never) graphs[i] = classify(f, i, module.functions.items);
        if (last_use.len != 0) {
            var edges = @import("remap.zig").Edges{ .ops = f.insts.items(.op) };
            while (edges.next(false)) |site| {
                const target = f.insts.items(.aux)[site];
                if (target < n_fns) last_use[target] = rank;
            }
        }
    }
    if (work != null) try call_graph.stopCycles(scratch, graphs);
    const jobs = try scratch.alloc(usize, if (team != null) n_fns else 0);
    const growth = try scratch.alloc(usize, jobs.len);
    var n: usize = 0;
    var variants: @import("specialize.zig").Variants = .{ .first = n_fns };
    for (0..n_fns) |rank| {
        const id = order.at(rank);
        if (work) |w| if (!w.active[id]) continue;
        if (eligible.get(id)) continue;
        const insts = module.functions.items[id].insts;
        if (insts.len > 8192) continue;
        var stable = true;
        var added: usize = 0;
        var count: u32 = 0;
        var edges = @import("remap.zig").Edges{ .ops = insts.items(.op) };
        while (edges.next(false)) |i| {
            const target = insts.items(.aux)[i];
            if (!canInline(id, module.functions.items, i, eligible, graphs)) {
                if (specialize and id != target and target < n_fns) {
                    try variants.redirect(allocator, module, id, i, target);
                    if (modified) |mask| {
                        if (insts.items(.aux)[i] != target) mask[id] = true;
                    }
                }
                continue;
            }
            if (graphs[target]) |g| {
                if (g.call_count != 0) stable = false;
                added += @as(usize, g.returns) * @as(usize, g.pair_words) * 2;
            }
            added += module.functions.items[target].insts.len - @as(usize, if (eligible.get(target)) 2 else 0);
            count += 1;
            if (added > call_graph.growth_limit) break;
        }
        // Appending variants may relocate Function records, but never their SSA columns.
        const caller = &module.functions.items[id];
        if (count == 0 or added > call_graph.growth_limit or caller.insts.len + added > 8192) continue;
        if (work) |w| {
            const charge: u16 = @intCast(@max(1, added));
            if (charge > w.remaining[id]) continue;
            w.remaining[id] -= charge;
        }
        // Only defer callers that cannot themselves be read by a later
        // inline or specialization. Graphs with calls may change before
        // dispatch, so consume those immediately in the same order.
        if (team != null and stable and graphs[id] == null and (!specialize or last_use[id] <= rank or caller.blocks.items.len > 16)) {
            jobs[n] = id;
            growth[id] = added;
            n += 1;
        } else {
            try rewrite(allocator, scratch, module, id, added, eligible, graphs, .owned);
            graphs[id] = null;
        }
        total += count;
        if (modified) |mask| mask[id] = true;
    }
    if (n != 0) {
        const errors = try scratch.alloc(?anyerror, team.?.threadCount());
        @memset(errors, null);
        var batch = Batch{ .output = .{ .child = allocator }, .module = module, .growth = growth, .eligible = eligible, .graphs = graphs, .errors = errors };
        try driver.dispatch(team.?, module, jobs[0..n], &batch, Batch.run);
        for (errors) |failure| if (failure) |err| return err;
    }
    return total;
}

const pool = @import("../../fast/work_pool.zig");
const driver = @import("driver.zig");
const Batch = struct {
    output: driver.OutputAllocator,
    module: *Module,
    growth: []const usize,
    eligible: l1.DenseBitset,
    graphs: []const ?Graph,
    errors: []?anyerror,

    fn run(self: *Batch, id: usize, lane: usize, core: *driver.chase.CoreScratch) void {
        rewrite(self.output.allocator(), core.allocator(), self.module, id, self.growth[id], self.eligible, self.graphs, .owned) catch |err| {
            self.errors[lane] = err;
        };
    }
};

const Plan = @import("rewrite.zig");

/// Caller operands keep their original IDs, even across forward references.
/// The plan resolves chains of replaced calls when publishing the new order.
fn stageLeaf(plan: *Plan, f: *const ssa.Function, args: []const ValueId, local: []ValueId) !ValueId {
    var b: BlockId = 0;
    while (true) {
        const cb = f.blocks.items[b];
        for (cb.inst_start + 1..cb.inst_end - 1) |ci| {
            var clone = f.insts.get(ci);
            if (clone.op == .param) {
                local[ci] = args[clone.aux + @intFromBool(f.ret_type.isPair())];
            } else if (f.ret_type.isPair() and clone.op == .stack_alloc) {
                local[ci] = args[0];
            } else {
                operands(&clone, local);
                local[ci] = try plan.emit(clone);
            }
        }
        const term = f.insts.get(cb.inst_end - 1);
        if (term.op == .ret) return if (term.lhs == NONE) NONE else local[term.lhs];
        b = term.aux;
    }
}

fn stageGraph(plan: *Plan, tables: *ssa.Function, f: *const ssa.Function, args: []const ValueId, local: []ValueId, base: BlockId, result_type: ssa.IrType, pair_words: u8) !ValueId {
    // Assign virtual IDs before cloning non-topological blocks and phis.
    const cont = base + @as(BlockId, @intCast(f.blocks.items.len));
    const param_off: usize = @intFromBool(pair_words != 0);
    var next: ValueId = @intCast(plan.base + plan.code.items.len);
    for (local[1..], 1..) |*v, k| {
        const op = f.insts.items(.op)[k];
        if (op == .param) {
            v.* = args[f.insts.items(.aux)[k] + param_off];
        } else {
            if (pair_words != 0 and op == .ret) next += @as(ValueId, pair_words) * 2;
            v.* = next;
            next += 1;
        }
    }
    var returns: [32]PhiIncoming = undefined;
    var n: u32 = 0;
    for (f.blocks.items, 0..) |cb, k| {
        for (cb.inst_start..cb.inst_end) |ci| {
            if (ci == 0) continue;
            var clone = f.insts.get(ci);
            switch (clone.op) {
                .param => continue,
                .ret => {
                    if (pair_words != 0) {
                        const src = local[clone.lhs];
                        for (0..pair_words) |w| {
                            const off: u32 = @intCast(w * 8);
                            const word = try plan.emit(.{ .op = .load64, .ty = .u64, .lhs = src, .rhs = off });
                            _ = try plan.emit(.{ .op = .store64, .ty = .void, .lhs = args[0], .rhs = word, .aux = off });
                        }
                    } else if (clone.lhs != NONE) {
                        returns[n] = .{ .block = base + @as(u32, @intCast(k)), .value = local[clone.lhs] };
                        n += 1;
                    }
                    clone = .{ .op = .jump, .ty = .void, .aux = cont };
                },
                else => try relocate(plan.a, tables, f, ci, &clone, local, .{ .base = base }),
            }
            const value = try plan.emit(clone);
            std.debug.assert(value == local[ci]);
        }
    }
    _ = try plan.emit(.{ .op = .block, .ty = .void, .aux = cont });
    if (pair_words != 0) return args[0];
    if (n == 0) return NONE;
    if (n == 1) return returns[0].value;
    const start: u32 = @intCast(tables.phi_incomings.items.len);
    try tables.phi_incomings.appendSlice(plan.a, returns[0..n]);
    return plan.emit(.{ .op = .phi, .ty = result_type, .lhs = start, .rhs = n, .aux = cont });
}

// The trace snapshot owns the old call sites. Read the same final IDs as
// other rewrite clients, including forwarded results and empty substitutions.
fn tracePlan(t: *Trace, module: *const Module, plan: *const Plan, eligible: l1.DenseBitset, map: []const ValueId) !void {
    const caller = t.states.getLast().f;
    std.debug.assert(caller.insts.len == plan.base);
    std.debug.assert(map.len == plan.base);
    for (plan.edits.items, 0..) |edit, removed| {
        const target = caller.insts.items(.aux)[edit.at];
        const f = &module.functions.items[target];
        // One slot removed per preceding site, including empty substitutions.
        const start = edit.at - removed + (edit.first - plan.base);
        const end = start + (edit.end - edit.first);
        try t.insert(module, target, edit.at, f, start, end, map[edit.at], eligible.get(target) and !f.ret_type.isPair());
    }
}

fn rewrite(allocator: Allocator, scratch: Allocator, module: *Module, id: usize, added: usize, eligible: l1.DenseBitset, graphs: []const ?Graph, ownership: enum { owned, borrowed }) !void {
    const caller = &module.functions.items[id];
    var plan = Plan{ .a = scratch, .base = caller.insts.len };
    try plan.code.ensureTotalCapacity(scratch, added);
    var tables = caller.emptyBody();
    var kept: std.ArrayList(struct { site: u32, start: u32 }) = .empty;
    var local: std.ArrayList(ValueId) = .empty;
    const starts = try scratch.alloc(BlockId, caller.blocks.items.len);
    const ends = try scratch.alloc(BlockId, starts.len);
    var splits: u32 = 0;
    for (caller.blocks.items, 0..) |blk, bi| {
        const block: BlockId = @intCast(bi);
        starts[bi] = block + splits;
        for (blk.inst_start + 1..blk.inst_end - 1) |i| {
            const op = caller.insts.items(.op)[i];
            switch (op.operands()) {
                .arguments, .indirect => {},
                .none, .lhs, .pair, .triple => continue,
            }
            const args = caller.callArgsOf(i);
            if (op != .call or !canInline(id, module.functions.items, i, eligible, graphs)) {
                try kept.append(scratch, .{ .site = @intCast(i), .start = @intCast(tables.call_args.items.len) });
                try tables.call_args.appendSlice(scratch, args);
                continue;
            }
            const target = caller.insts.items(.aux)[i];
            const f = &module.functions.items[target];
            try local.resize(scratch, f.insts.len);
            const value = if (eligible.get(target))
                try stageLeaf(&plan, f, args, local.items)
            else graph: {
                if (splits == 0) try tables.phi_incomings.appendSlice(scratch, caller.phi_incomings.items);
                const base = block + splits;
                splits += @intCast(f.blocks.items.len);
                break :graph try stageGraph(&plan, &tables, f, args, local.items, base, caller.insts.items(.ty)[i], graphs[target].?.pair_words);
            };
            try plan.replace(@intCast(i), value);
        }
        ends[bi] = block + splits;
    }

    // Finish all allocations before changing any owned column or side table.
    if (ownership == .borrowed) caller.* = try @import("../verify_packet.zig").cloneFunction(allocator, caller);
    const trace = Trace.get(module, id);
    if (trace) |t| {
        try t.record(caller, "specialize");
        // Only explanations need a destination for every original instruction.
        for (0..plan.base) |i| _ = try plan.retain(@intCast(i));
    }
    const prepared = try plan.prepare(allocator, caller);
    defer prepared.deinit();
    try caller.call_args.ensureTotalCapacity(allocator, tables.call_args.items.len);
    if (splits != 0) {
        const blocks = caller.blocks.items.len + splits;
        try caller.blocks.ensureTotalCapacity(allocator, blocks);
        try caller.block_preds.ensureTotalCapacity(allocator, 2 * blocks);
        try caller.phi_incomings.ensureTotalCapacity(allocator, tables.phi_incomings.items.len);
        const mapping = BlockMap{ .starts = starts, .ends = ends };
        for (tables.phi_incomings.items[0..caller.phi_incomings.items.len]) |*inc| inc.block = mapping.exit(inc.block);
        caller.phi_incomings.clearRetainingCapacity();
        caller.phi_incomings.appendSliceAssumeCapacity(tables.phi_incomings.items);
        for (caller.insts.items(.op), 0..) |op, i| switch (op) {
            .block, .phi, .branch, .jump, .unwind => {
                var inst = caller.insts.get(i);
                mapping.remap(&inst);
                caller.insts.set(i, inst);
            },
            else => {},
        };
    }
    for (kept.items) |row| caller.insts.items(.lhs)[row.site] = row.start;
    caller.call_args.clearRetainingCapacity();
    caller.call_args.appendSliceAssumeCapacity(tables.call_args.items);
    const results = prepared.apply();
    if (splits != 0) try rebuildBlocks(allocator, caller);
    if (trace) |t| {
        try tracePlan(t, module, &plan, eligible, results.values);
        try t.mapped(caller, results.values, starts, "inline");
    }
}

fn rebuildBlocks(allocator: Allocator, caller: *ssa.Function) !void {
    caller.blocks.clearRetainingCapacity();
    for (caller.insts.items(.op), 0..) |op, i| {
        if (op != .block) continue;
        const start: u32 = @intCast(i);
        if (i != 0) caller.blocks.items[caller.blocks.items.len - 1].inst_end = start;
        caller.blocks.appendAssumeCapacity(.{ .inst_start = start, .inst_end = @intCast(caller.insts.len) });
    }
    try @import("cfg.zig").rebuildPreds(allocator, caller);
}

const operands = @import("remap.zig").operands;
const Graph = call_graph.Graph;

const max_graph_insts = 420;

// Inclusive samples bound the share of sampled caller time spent in this
// callee. Scale growth only with evidence on both sides of a direct call.
fn fitsProfile(caller: *const ssa.Function, callee: *const ssa.Function) bool {
    if (callee.attrs.inlining == .always) return true;
    if (caller.attrs.cold or callee.attrs.cold) return false;
    if (callee.attrs.inlining == .hint or callee.profile_count == 0 or callee.profile_count >= caller.profile_count) return true;
    // Replacing a call by one operation costs no additional instruction.
    const growth = callee.insts.len -| (@as(usize, callee.param_count) + 3);
    return @as(u128, growth) * caller.profile_count <= @as(u128, max_graph_insts) * callee.profile_count;
}

fn canInline(id: usize, funcs: []const ssa.Function, site: usize, leaves: l1.DenseBitset, graphs: []const ?Graph) bool {
    const caller = &funcs[id];
    const target = caller.insts.items(.aux)[site];
    if (target == id or target >= graphs.len) return false;
    // `dropPads` took the pad from every callee that cannot unwind. The calls of any other body
    // would each need an edge to this pad, which has one predecessor.
    if (caller.unwinds(site)) return false;
    if (leaves.get(target)) {
        const f = &funcs[target];
        if (!fitsProfile(caller, f)) return false;
        const ty = caller.insts.items(.ty)[site];
        if (!f.ret_type.isPair()) return !ty.isPair();
        const args = caller.callArgsOf(site);
        if (ty != f.ret_type or args.len != @as(usize, f.param_count) + 1 or !caller.pairSlot(args[0], ty)) return false;
        for (args[1..], 0..) |arg, i| if (caller.insts.items(.ty)[arg] != f.param_types[i]) return false;
        return true;
    }
    const graph = graphs[target] orelse return false;
    if (graph.hasCall(@intCast(id)) or !fitsProfile(caller, &funcs[target])) return false;
    const f = &funcs[target];
    const ty = caller.insts.items(.ty)[site];
    const args = caller.callArgsOf(site);
    if (f.ret_type.isPair()) {
        if (graph.pair_words == 0 or ty != f.ret_type or args.len != @as(usize, f.param_count) + 1 or !caller.pairSlot(args[0], ty)) return false;
        for (args[1..], 0..) |arg, i| if (caller.insts.items(.ty)[arg] != f.param_types[i]) return false;
        return true;
    }
    return !ty.isPair();
}

/// Removes the landing pad of each direct call whose callee has a body without calls: only a call
/// can unwind. `silent`: those callees, found once for the module and only when a pad exists.
fn dropPads(a: Allocator, scratch: Allocator, module: *Module, id: usize, silent: *?l1.DenseBitset) !bool {
    const f = &module.functions.items[id];
    const ops = f.insts.items(.op);
    if (std.mem.findScalar(ssa.Op, ops, .unwind) == null) return false;
    if (silent.* == null) {
        const set = try l1.DenseBitset.init(scratch, module.functions.items.len);
        for (module.functions.items, 0..) |*g, k| {
            const body = g.insts.items(.op);
            if (body.len != 0 and std.mem.findScalar(ssa.Op, body, .call) == null and std.mem.findScalar(ssa.Op, body, .call_indirect) == null) set.set(k);
        }
        silent.* = set;
    }
    const cfg = @import("cfg.zig");
    var changed = false;
    for (f.blocks.items) |b| {
        if (ops[b.inst_end - 1] != .unwind or ops[b.inst_end - 2] != .call) continue;
        const target = f.insts.items(.aux)[b.inst_end - 2];
        if (target >= module.functions.items.len or !silent.*.?.get(target)) continue;
        cfg.dropPad(f, b.inst_end - 2);
        changed = true;
    }
    if (changed) {
        const trace = Trace.get(module, id);
        if (trace) |t| try t.record(f, "unwind");
        _ = try cfg.simplifyTracked(a, f, scratch, trace);
    }
    return changed;
}

fn localStack(f: *ssa.Function) bool {
    // Only direct memory uses are safe. Reject even indirect escapes via
    // phi/select, stores of the address or passing it to a nested call.
    var storage: [1024]u8 = undefined;
    var buffer = std.heap.FixedBufferAllocator.init(&storage);
    const a = buffer.allocator();
    const slots = l1.DenseBitset.init(a, f.insts.len) catch return false;
    if (f.ret_type.isPair()) {
        @import("store_forward.zig").EscapeScan.directExceptRet(f, slots);
    } else {
        @import("store_forward.zig").EscapeScan.direct(f, slots);
    }
    for (f.insts.items(.op), 0..) |op, i| if (op == .stack_alloc and !slots.get(i)) return false;
    return true;
}

fn returnsStackSlot(f: *const ssa.Function) bool {
    const ops = f.insts.items(.op);
    const lhss = f.insts.items(.lhs);
    for (f.blocks.items) |b| {
        const term = f.insts.get(b.inst_end - 1);
        if (term.op != .ret or term.lhs == NONE) continue;
        var base = term.lhs;
        var hops: u8 = 0;
        while (hops < 8 and base < ops.len and (ops[base] == .gep or ops[base] == .copy)) : (hops += 1) {
            base = lhss[base];
        }
        if (base < ops.len and ops[base] == .stack_alloc) return true;
    }
    return false;
}

fn classify(f: *ssa.Function, id: usize, funcs: []const ssa.Function) ?Graph {
    const blocks = f.blocks.items;
    const limit: usize = switch (f.attrs.inlining) {
        .always => 640,
        .hint => 480,
        .auto, .never => max_graph_insts,
    };
    if (blocks.len < 2 or blocks.len > 64 or f.insts.len > limit or blocks[0].inst_start != 0) return null;
    var graph = Graph{};
    if (f.ret_type.isPair()) {
        const bw = f.ret_type.byteWidth();
        if (bw < 16 or bw > 32 or (bw & 7) != 0) return null;
        graph.pair_words = bw / 8;
    }
    var stack = false;
    for (blocks) |blk| {
        const is_trap_blk = blk.inst_end > blk.inst_start and f.insts.items(.op)[blk.inst_end - 1] == .trap;
        for (blk.inst_start..blk.inst_end) |i| switch (f.insts.items(.op)[i]) {
            .argument_area, .syscall, .call_indirect => return null,
            .phi => if (i < blocks[0].inst_end) return null,
            .stack_alloc => {
                if (f.insts.items(.aux)[i] != ssa.NONE) return null;
                stack = true;
            },
            .call => {
                const target = f.insts.items(.aux)[i];
                if (target == NONE or target == id) return null;
                // Cold noreturn panic targets and calls in trap-terminated blocks never return normally.
                if (is_trap_blk or (target < funcs.len and funcs[target].attrs.noreturn_)) continue;
                if (!graph.addCall(target)) return null;
            },
            else => {},
        };
    }
    if (stack and graph.pair_words == 0 and returnsStackSlot(f)) return null;
    // The fused entry cannot be a backedge target. Other cycles are safe
    // because relocation preassigns every value and block ID.
    var seen: u64 = 1;
    var pending: u64 = 1;
    var returns: usize = 0;
    while (pending != 0) {
        const b = blocks[@ctz(pending)];
        pending &= pending - 1;
        if (b.inst_end <= b.inst_start + 1) return null;
        var term = f.insts.get(b.inst_end - 1);
        switch (term.op.terminator() orelse return null) {
            .ret => {
                if (graph.pair_words != 0) {
                    if (term.lhs == NONE or !f.pairSlot(term.lhs, f.ret_type)) return null;
                }
                returns += 1;
                if (returns > 32) return null;
                continue;
            },
            .jump, .branch => {},
            // A trap is copied in place and never reaches the continuation.
            .trap => continue,
            .unwind => return null,
        }
        var targets: u64 = 0;
        for (term.targets()) |target| if (target) |t| {
            if (t.* == 0 or t.* >= blocks.len) return null;
            targets |= @as(u64, 1) << @intCast(t.*);
        };
        pending |= targets & ~seen;
        seen |= targets;
    }
    // Without a return edge the caller's continuation has no replacement value.
    if (returns == 0 or @popCount(seen) != blocks.len) return null;
    graph.returns = @intCast(returns);
    return graph;
}

test "inliner leaves a divergent callee without a return edge out of the caller" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    var b = try ssa.SsaBuilder.init(arena.allocator(), "spin", &.{}, .u64);
    defer b.deinit();
    const entry = try b.createBlock();
    const repeat = try b.createBlock();
    b.switchToBlock(entry);
    try b.jump(repeat);
    b.switchToBlock(repeat);
    try b.jump(repeat);
    var spin = try b.finish();
    try std.testing.expect(classify(&spin, 0, &.{}) == null);
    spin.insts.set(spin.blocks.items[repeat].inst_end - 1, .{ .op = .trap, .ty = .void });
    try @import("cfg.zig").rebuildPreds(arena.allocator(), &spin);
    try std.testing.expect(classify(&spin, 0, &.{}) == null);
}

test "inliner keeps an unwinding call with a trapping cleanup out of the caller" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    var b = try ssa.SsaBuilder.init(arena.allocator(), "cleanup", &.{}, .u64);
    defer b.deinit();
    b.switchToBlock(try b.createBlock());
    const normal = try b.createBlock();
    const pad = try b.createBlock();
    const result = try b.call(1, .u64, &.{});
    try b.unwind(normal, pad);
    b.switchToBlock(normal);
    try b.ret(result);
    b.switchToBlock(pad);
    _ = try b.caught(.cleanup);
    try b.trap();
    var f = try b.finish();
    try std.testing.expect(classify(&f, 0, &.{}) == null);
}

test "inliner inlines branching pair64 callee preserving aliasing and dissolves cleanly" {
    const a = std.testing.allocator;
    var m: Module = .{};
    defer m.deinit(a);
    // Callee: if x == 0 { return (0, 0) } else { return (1, x + 1) } via pair64
    var callee_b = try ssa.SsaBuilder.init(a, "checked_next", &.{.u64}, .pair64);
    defer callee_b.deinit();
    const entry = try callee_b.createBlock();
    const none_blk = try callee_b.createBlock();
    const some_blk = try callee_b.createBlock();
    callee_b.switchToBlock(entry);
    const x = try callee_b.param(0);
    const out = try callee_b.stackAlloc(16, 16);
    const zero = try callee_b.constU64(0);
    try callee_b.branch(try callee_b.cmp(.cmp_eq, x, zero), none_blk, some_blk);
    callee_b.switchToBlock(none_blk);
    try callee_b.store64(out, zero, 0);
    try callee_b.store64(out, zero, 8);
    try callee_b.ret(out);
    callee_b.switchToBlock(some_blk);
    try callee_b.store64(out, try callee_b.constU64(1), 0);
    try callee_b.store64(out, try callee_b.add(x, try callee_b.constU64(1)), 8);
    try callee_b.ret(out);
    const callee_id = try m.addFunction(a, try callee_b.finish());

    var caller_b = try ssa.SsaBuilder.init(a, "driver", &.{.u64}, .u64);
    defer caller_b.deinit();
    caller_b.switchToBlock(try caller_b.createBlock());
    const arg = try caller_b.param(0);
    const slot = try caller_b.stackAlloc(16, 16);
    _ = try caller_b.call(callee_id, .pair64, &.{ slot, arg });
    const tag = try caller_b.load64(slot, 0);
    const val = try caller_b.load64(slot, 8);
    try caller_b.ret(try caller_b.add(tag, val));
    const caller_id = try m.addFunction(a, try caller_b.finish());

    try std.testing.expectEqual(@as(u32, 1), try inlineSmallFunctions(a, &m, 64));
    try @import("validate.zig").validateModule(a, &m);
    for (m.functions.items[caller_id].insts.items(.op)) |op| {
        try std.testing.expect(op != .call);
    }
}

pub const BlockMap = struct {
    base: BlockId = 0,
    starts: []const BlockId = &.{},
    ends: []const BlockId = &.{},
    fn entry(self: BlockMap, b: BlockId) BlockId {
        return if (self.starts.len == 0) self.base + b else self.starts[b];
    }
    fn exit(self: BlockMap, b: BlockId) BlockId {
        return if (self.ends.len == 0) self.base + b else self.ends[b];
    }
    fn remap(self: BlockMap, inst: *Inst) void {
        switch (inst.op) {
            .block, .phi => inst.aux = self.entry(inst.aux),
            .jump, .branch, .unwind => for (inst.targets()) |target| if (target) |t| {
                t.* = self.entry(t.*);
            },
            else => {},
        }
    }
};

pub fn relocate(a: Allocator, out: *ssa.Function, source: *const ssa.Function, i: usize, inst: *Inst, map: []const ValueId, blocks: BlockMap) !void {
    operands(inst, map);
    blocks.remap(inst);
    switch (inst.op) {
        .phi => {
            inst.lhs = @intCast(out.phi_incomings.items.len);
            for (source.phiArgsOf(i)) |inc| try out.phi_incomings.append(a, .{ .block = blocks.exit(inc.block), .value = map[inc.value] });
        },
        .call, .call_indirect, .syscall, .vector => {
            inst.lhs = @intCast(out.call_args.items.len);
            for (source.callArgsOf(i)) |arg| try out.call_args.append(a, map[arg]);
        },
        else => {},
    }
}

test "explain inliner keeps caller IDs through two graph splits without parameter copies" {
    const a = std.testing.allocator;
    var m: Module = .{};
    defer m.deinit(a);
    var choose = try ssa.SsaBuilder.init(a, "choose", &.{ .u64, .u64 }, .u64);
    defer choose.deinit();
    choose.switchToBlock(try choose.createBlock());
    const left = try choose.createBlock();
    const right = try choose.createBlock();
    const x = try choose.param(0);
    const y = try choose.param(1);
    try choose.branch(try choose.cmp(.cmp_ult, x, y), left, right);
    choose.switchToBlock(left);
    try choose.ret(x);
    choose.switchToBlock(right);
    try choose.ret(y);
    const callee = try m.addFunction(a, try choose.finish());

    var b = try ssa.SsaBuilder.init(a, "chain", &.{.u64}, .u64);
    defer b.deinit();
    b.switchToBlock(try b.createBlock());
    const input = try b.param(0);
    const cap = try b.constU64(42);
    const first = try b.call(callee, .u64, &.{ input, cap });
    const mid = try b.add(first, input);
    const last = try b.call(callee, .u64, &.{ cap, mid });
    const exit = try b.createBlock();
    try b.jump(exit);
    b.switchToBlock(exit);
    try b.ret(try b.add(last, first));
    const caller = try m.addFunction(a, try b.finish());
    var traces = [_]Trace{ .{ .enabled = false }, .{} };
    defer traces[caller].arena.deinit();
    m.traces = &traces;
    try Trace.capture(&m, "input");
    try std.testing.expectEqual(2, try inlineSmallFunctions(a, &m, 64));
    try @import("validate.zig").validateModule(a, &m);
    const f = &m.functions.items[caller];
    for (f.insts.items(.op)) |op| try std.testing.expect(op != .copy and op != .call);
    const result = f.insts.get(f.insts.items(.lhs)[f.insts.len - 1]);
    try std.testing.expectEqual(ssa.Op.add, result.op);
    try std.testing.expectEqual(ssa.Op.phi, f.insts.get(result.rhs).op);
    const incoming = f.phiArgsOf(result.lhs);
    try std.testing.expectEqual(42, f.constValueAt(incoming[0].value));
    try std.testing.expectEqual(result.rhs, f.insts.get(incoming[1].value).lhs);
    const sites = traces[caller].sites.items;
    try std.testing.expectEqual(2, sites.len);
    const stage = traces[caller].states.items[1];
    try std.testing.expectEqualSlices(u32, &.{ 0, 7 }, stage.blocks);
    for (sites, [_]u32{ 3, 5 }, [_]u32{ result.rhs, result.lhs }) |site, old, new| {
        try std.testing.expectEqual(callee, site.callee);
        try std.testing.expectEqual(old, site.site);
        try std.testing.expectEqual(new, site.result);
        try std.testing.expectEqual(new, stage.remap[old]);
        try std.testing.expectEqual(new + 1, site.end);
        try std.testing.expectEqual(ssa.Op.cmp_ult, f.insts.get(site.start).op);
    }
}

test "inliner maps two-word returns after argument side effects and keeps escaping slots local" {
    const a = std.testing.allocator;
    var m: Module = .{};
    defer m.deinit(a);
    var leaf = try ssa.SsaBuilder.init(a, "words", &.{.ptr}, .pair64);
    defer leaf.deinit();
    leaf.switchToBlock(try leaf.createBlock());
    const p = try leaf.param(0);
    const first = try leaf.load64(p, 0);
    const second = try leaf.load64(p, 8);
    try leaf.store64(p, second, 0);
    const pair = try leaf.stackAlloc(16, 16);
    try leaf.store64(pair, first, 0);
    try leaf.store64(pair, second, 8);
    try leaf.ret(pair);
    const target = try m.addFunction(a, try leaf.finish());
    var b = try ssa.SsaBuilder.init(a, "use", &.{.ptr}, .u64);
    defer b.deinit();
    b.switchToBlock(try b.createBlock());
    const input = try b.param(0);
    const output = try b.stackAlloc(16, 16);
    _ = try b.call(target, .pair64, &.{ output, input });
    try b.ret(try b.load64(output, 8));
    const caller = try m.addFunction(a, try b.finish());
    const insts = m.functions.items[caller].insts;
    const site = std.mem.findScalar(ssa.Op, insts.items(.op), .call).?;
    insts.items(.rhs)[site] = 1;
    try std.testing.expectEqual(0, try inlineSmallFunctions(a, &m, 64));
    insts.items(.rhs)[site] = 2;
    try std.testing.expectEqual(1, try inlineSmallFunctions(a, &m, 64));
    try @import("validate.zig").validateModule(a, &m);
    const f = &m.functions.items[caller];
    var stores: usize = 0;
    for (f.insts.items(.op), 0..) |op, i| {
        try std.testing.expect(op != .call);
        if (op != .store64) continue;
        const inst = f.insts.get(i);
        try std.testing.expectEqual(if (stores == 0) ssa.Op.param else ssa.Op.stack_alloc, f.insts.get(inst.lhs).op);
        const load = f.insts.get(inst.rhs);
        try std.testing.expectEqual(ssa.Op.param, f.insts.get(load.lhs).op);
        try std.testing.expectEqual(if (stores == 1) @as(u32, 0) else 8, load.rhs);
        stores += 1;
    }
    try std.testing.expectEqual(3, stores);
    const g = &m.functions.items[target];
    g.insts.items(.rhs)[g.insts.len - 2] = g.insts.get(g.insts.len - 1).lhs;
    try std.testing.expect(!pairLeaf(g));
}

test "inliner admits a two-word conditional update with a zero result" {
    const a = std.testing.allocator;
    var b = try ssa.SsaBuilder.init(a, "advance", &.{.ptr}, .pair64);
    defer b.deinit();
    b.switchToBlock(try b.createBlock());
    const p = try b.param(0);
    const x = try b.load64(p, 0);
    const limit = try b.load64(p, 8);
    const more = try b.cmp(.cmp_ult, x, limit);
    const zero = try b.constU64(0);
    const flag = try b.select(.u64, more, try b.constU64(1), zero);
    const payload = try b.select(.u64, more, x, zero);
    try b.store64(p, try b.add(x, flag), 0);
    const slot = try b.stackAlloc(16, 16);
    try b.store64(slot, flag, 0);
    try b.store64(slot, payload, 8);
    try b.ret(slot);
    var f = try b.finish();
    defer f.deinit(a);
    try std.testing.expect(pairLeaf(&f));
}

test "native samples limit automatic inline growth but preserve explicit and unmeasured calls" {
    const t = std.testing;
    for ([_]u64{ 0, 1, 800, std.math.maxInt(u64) }) |count| {
        const a = t.allocator;
        var m: Module = .{};
        defer m.deinit(a);
        var b = try ssa.SsaBuilder.init(a, "scale", &.{.u64}, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const x = try b.param(0);
        try b.ret(try b.mul(try b.add(x, x), x));
        const target = try m.addFunction(a, try b.finish());
        m.functions.items[target].profile_count = count;
        var c = try ssa.SsaBuilder.init(a, "caller", &.{.u64}, .u64);
        defer c.deinit();
        c.switchToBlock(try c.createBlock());
        try c.ret(try c.call(target, .u64, &.{try c.param(0)}));
        const caller = try m.addFunction(a, try c.finish());
        m.functions.items[caller].profile_count = 1000;
        try t.expectEqual(@as(u32, @intFromBool(count != 1)), try inlineSmallFunctions(a, &m, 155));
        if (count == 1) {
            m.functions.items[target].attrs.inlining = .always;
            try t.expectEqual(1, try inlineSmallFunctions(a, &m, 155));
        }
        try @import("validate.zig").validateModule(a, &m);
    }
}

test "inliner propagates cleaned results through a deep chain in either module order" {
    const a = std.testing.allocator;
    for ([_]bool{ true, false }) |reverse| {
        var m: Module = .{};
        defer m.deinit(a);
        const depth: usize = 18;
        for (0..depth) |id| {
            var b = try ssa.SsaBuilder.init(a, "step", &.{}, .u64);
            defer b.deinit();
            b.switchToBlock(try b.createBlock());
            if (id == (if (reverse) @as(usize, 0) else depth - 1)) {
                try b.ret(try b.constU64(1));
            } else {
                const next: u32 = @intCast(if (reverse) id - 1 else id + 1);
                const x = try b.call(next, .u64, &.{});
                try b.ret(try b.add(x, try b.constU64(1)));
            }
            _ = try m.addFunction(a, try b.finish());
        }
        _ = try driver.optimizeModuleWithOptions(a, &m, .{ .jobs = if (reverse) 2 else 1 });
        try @import("validate.zig").validateModule(a, &m);
        const root = &m.functions.items[if (reverse) depth - 1 else 0];
        const result = root.insts.get(root.insts.len - 1).lhs;
        try std.testing.expectEqual(ssa.Op.const_u64, root.insts.get(result).op);
        try std.testing.expectEqual(depth, root.constValueAt(result));
    }
}

test "inliner stops a recursive component without discarding its acyclic callers" {
    const single = struct {
        fn of(c: u32) Graph {
            var g = Graph{};
            _ = g.addCall(c);
            return g;
        }
    }.of;
    var graphs = [_]?Graph{ single(1), single(2), single(3), single(1), single(0), .{} };
    try call_graph.stopCycles(std.testing.allocator, &graphs);
    try std.testing.expect(graphs[0].?.hasCall(1));
    for (graphs[1..4]) |g| try std.testing.expect(g == null);
    try std.testing.expect(graphs[4].?.hasCall(0));
    try std.testing.expectEqual(@as(u8, 0), graphs[5].?.call_count);
}

test "inliner leaves an exhausted caller intact and still processes another caller" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var m: Module = .{};
    for (0..3) |id| {
        var b = try ssa.SsaBuilder.init(a, "limited", &.{}, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        try b.ret(if (id == 0) try b.constU64(21) else try b.call(0, .u64, &.{}));
        _ = try m.addFunction(a, try b.finish());
    }
    var work = try call_graph.Work.init(a, 3);
    work.remaining[1] = 0;
    var changed: [3]bool = undefined;
    try std.testing.expectEqual(1, try inlineActive(a, &m, 155, &changed, false, null, &work));
    try std.testing.expectEqualSlices(bool, &.{ false, false, true }, &changed);
    try std.testing.expect(std.mem.findScalar(ssa.Op, m.functions.items[1].insts.items(.op), .call) != null);
    try @import("validate.zig").validateModule(a, &m);
}

test "explain inliner splices forward identity chains in place and drops only removed argument rows" {
    const t = std.testing;
    const a = t.allocator;
    var m: Module = .{};
    defer m.deinit(a);
    for (0..2) |i| {
        var leaf = try ssa.SsaBuilder.init(a, "identity", &.{.u64}, .u64);
        defer leaf.deinit();
        leaf.switchToBlock(try leaf.createBlock());
        try leaf.ret(try leaf.param(0));
        var f = try leaf.finish();
        if (i == 1) f.attrs.inlining = .never;
        _ = try m.addFunction(a, f);
    }
    var b = try ssa.SsaBuilder.init(a, "caller", &.{.u64}, .u64);
    defer b.deinit();
    const entry = try b.createBlock();
    const user = try b.createBlock();
    const producer = try b.createBlock();
    b.switchToBlock(entry);
    const input = try b.param(0);
    const slot = try b.stackAlloc(16, 16);
    try b.jump(producer);
    b.switchToBlock(producer);
    const first = try b.call(0, .u64, &.{input});
    try b.jump(user);
    b.switchToBlock(user);
    const second = try b.call(0, .u64, &.{first});
    _ = try b.vector(.vsplat64, second, NONE, slot);
    try b.ret(try b.call(1, .u64, &.{second}));
    const id = try m.addFunction(a, try b.finish());
    const f = &m.functions.items[id];
    const storage = f.insts.items(.op).ptr;
    var traces = [_]Trace{ .{ .enabled = false }, .{ .enabled = false }, .{} };
    defer traces[id].arena.deinit();
    m.traces = &traces;
    try Trace.capture(&m, "input");
    try t.expectEqual(2, try inlineSmallFunctions(a, &m, 64));
    try @import("validate.zig").validateModule(a, &m);
    try t.expect(f.insts.items(.op).ptr == storage);
    try t.expectEqual(3, f.call_args.items.len);
    const vec = std.mem.findScalar(ssa.Op, f.insts.items(.op), .vector).?;
    const args = f.callArgsOf(vec);
    try t.expectEqual(2, args.len);
    try t.expectEqual(args[0], f.call_args.items[2]);
    try t.expectEqual(ssa.Op.stack_alloc, f.insts.get(args[1]).op);
    try t.expectEqual(ssa.Op.param, f.insts.get(f.call_args.items[0]).op);
    try t.expectEqual(2, traces[id].sites.items.len);
    for (traces[id].sites.items, 0..) |site, removed| {
        try t.expectEqual(site.site - removed, site.start);
        try t.expectEqual(site.start, site.end);
        try t.expectEqual(args[0], site.result);
    }
    try t.expectEqual(0, std.mem.countScalar(ssa.Op, f.insts.items(.op), .copy));
}

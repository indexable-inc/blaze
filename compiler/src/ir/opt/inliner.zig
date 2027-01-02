const Trace = @import("../explain.zig").Trace;
const ssa = @import("../ssa/mod.zig");
const std = @import("std");
const Allocator = std.mem.Allocator;
const Bitset = @import("../../fast/bitset.zig").Bitset;
const Inst = ssa.Inst;
const Module = ssa.Module;
const PhiIncoming = ssa.PhiIncoming;
const ValueId = ssa.ValueId;
const BlockId = ssa.BlockId;
const NONE = ssa.NONE;
const call_graph = @import("call_graph.zig");
const pipeline = @import("pipeline.zig");
const ArrayList = std.ArrayList;
const assert = std.debug.assert;
const enums = std.enums;
const heap = std.heap;
const math = std.math;
const mem = std.mem;
const testing = std.testing;
const devirt = @import("devirt.zig");
const passes = @import("../passes.zig");
const transfers = @import("transfers.zig");
const ArrayListUnmanaged = std.ArrayListUnmanaged;

/// `operation` and `forward` name the only instruction that does something. Copies may stand around it.
const Replacement = union(enum) { none, operation: u32, param: u8, forward: u32 };

/// The most instructions, besides its parameters, of a function that is always worth more than its call.
const native_size = 10;
/// Maximum shape of a marked helper compacted before native leaf/forwarder classification.
const tiny_compact_size = 32;
const tiny_compact_blocks = 8;
/// The most instructions, besides its parameters, of a straight-line vector leaf inlined before full optimization.
const vector_leaf_size = 64;
/// Bounded bottom-up passes for `nativeExpressions` (leaf -> intrinsic -> `#[inline(always)]` wrapper).
const native_passes = 6;
/// Per-caller cumulative instruction growth budgets for `nativeExpressions`.
const native_scalar_growth_limit = 128;
const native_growth_limit = 512;
const native_caller_limit = 8192;
const native_tiny_raw_limit = 4096;
/// Caller instruction ceiling for general inlining, and the bounded ceiling for tiny loop-free helpers.
const normal_caller_limit: usize = 8192;
const tiny_caller_limit: usize = 65536;
/// Shape and per-round fallback budget for tiny helpers exempt from normal caller size and growth caps.
const tiny_helper_insts: usize = 24;
const tiny_helper_blocks: usize = 4;
const tiny_caller_budget: usize = 4096;
/// Small `stack_alloc` slots up to this size (scalar, slice, and pair temporaries) collapse under
/// SROA/coloring and are excluded from recursive-frame stack accounting.
const recursive_stack_small_slot_bytes: u32 = 32;
/// Cumulative non-small `stack_alloc` threshold (bytes) refused in recursive callers unless `#[inline(always)]`.
const recursive_stack_limit_bytes: usize = 64;
/// Maximum body size (instructions) for hot profiled callees in `--opt speed` builds.
const pgo_hot_body_limit: usize = 1024;
/// Minimum call-site block frequency (`2 * ssa.frequency.once`) treated as a hot loop site.
const pgo_hot_site_freq: u32 = 2 * ssa.frequency.once;
/// Minimum call-site block frequency (`ssa.frequency.once / 2`) eligible for hot-callee threshold boosts.
const pgo_warm_site_freq: u32 = ssa.frequency.once / 2;
/// Call-site block frequency strictly below this (`ssa.frequency.once / 8`) is profile-skewed cool.
const pgo_cool_site_freq: u32 = ssa.frequency.once / 8;
/// Callee sample ratio denominator for hot-callee bonuses (`callee_samples * 4 >= caller_samples`).
const pgo_hot_callee_ratio_den: u64 = 4;

/// Functions per parallel chunk in `inlineSingle` / `nativeExpressions`.
/// Multiple of 64 (8 `u64` words = one 64-byte cache line) so per-chunk `Bitset` writes never share a word.
const native_chunk_fns: usize = 512;

comptime {
    assert(native_chunk_fns > 0);
    assert(native_chunk_fns % 64 == 0);
    assert(native_size <= tiny_helper_insts);
    assert(tiny_helper_blocks <= @bitSizeOf(u8));
    assert(normal_caller_limit == native_caller_limit);
    assert(normal_caller_limit < tiny_caller_limit);
    assert(tiny_caller_limit <= math.maxInt(u32));
    assert(recursive_stack_small_slot_bytes >= 32);
    assert(recursive_stack_limit_bytes > recursive_stack_small_slot_bytes);
    assert(pgo_hot_body_limit >= 896);
    assert(pgo_hot_body_limit <= choices.most);
    assert(pgo_cool_site_freq > ssa.frequency.cold_weight);
    assert(pgo_cool_site_freq < pgo_warm_site_freq);
    assert(pgo_warm_site_freq < ssa.frequency.once);
    assert(pgo_hot_site_freq > ssa.frequency.once);
    assert(pgo_hot_callee_ratio_den >= 2);
}

/// Whether `f` ends in a tail call somewhere. Inlined, its frame would become the caller's, and the jump would grow
/// that frame each time instead of reusing it, so such a body is never inlined, nor is a tail call inlined into one.
fn tails(f: *const ssa.Function) bool {
    for (f.insts.items(.op), f.insts.items(.rhs)) |op, rhs| if (op == .ret and rhs == ssa.TAIL) return true;
    return false;
}

/// A lowered call can leave a jump to its continuation. The linear
/// remapper can fuse these blocks only in execution order.
fn nativeResult(f: *const ssa.Function) ?Inst {
    if ((f.attrs.inlining != .hint and f.attrs.inlining != .always) or
        (f.attrs.cold and !f.profile_cold) or
        f.attrs.noreturn_ or
        f.ret_type.isPair())
    {
        return null;
    }
    const n: usize = f.param_count;
    if (f.insts.len < n + 2 or f.insts.len > n + native_size) return null;
    if (tails(f)) return null;
    return linearResult(f, f.ret_type);
}

fn linearResult(f: *const ssa.Function, result_type: ssa.IrType) ?Inst {
    const blocks = f.blocks.items;
    if (blocks.len == 0) return null;
    const end = f.insts.get(f.insts.len - 1);
    if (end.op != .ret) return null;
    if (result_type == .void) {
        if (end.lhs != NONE) return null;
    } else if (end.lhs == NONE or end.lhs == 0 or f.insts.items(.ty)[end.lhs] != result_type) {
        return null;
    }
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
    if (f.ret_type != .pair64 or
        (f.attrs.cold and !f.profile_cold) or
        f.attrs.noreturn_ or
        end < 5 or
        end > @as(usize, f.param_count) + 14)
    {
        return false;
    }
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
    return op == .copy or op.isPureValue() or (op.accessWidth() != 0 and !op.isStore());
}

fn singleOperation(f: *const ssa.Function) Replacement {
    if (f.ret_type == .void) return .none;
    const end = nativeResult(f) orelse return .none;
    const n: usize = f.param_count;
    const stop = f.blocks.items[0].inst_end - 1;
    // Every block after the first must be an empty continuation.
    if (stop < n + 1 or stop + 1 + 2 * (f.blocks.items.len - 1) != f.insts.len) return .none;
    for (f.insts.items(.op)[1..][0..n]) |op| if (op != .param) return .none;
    var only: ?u32 = null;
    for (f.insts.items(.op)[n + 1 .. stop], n + 1..) |op, i| {
        if (op == .copy) continue;
        if (only != null) return .none;
        only = @intCast(i);
    }
    const answer = f.original(end.lhs);
    const i = only orelse {
        if (answer > n or f.insts.items(.ty)[answer] != f.ret_type) return .none;
        if (!f.ret_type.isInt() and f.ret_type != .ptr) return .none;
        return .{ .param = @intCast(answer) };
    };
    if (answer != i) return .none;
    if (f.insts.items(.op)[i] == .call) return .{ .forward = i };
    return if (substitutable(f.insts.items(.op)[i])) .{ .operation = i } else .none;
}

/// Follow only a direct projection. A second forwarder (including a
/// recursive call) cannot qualify, independent of traversal order.
fn forwarded(
    f: *const ssa.Function,
    i: u32,
    funcs: []const ssa.Function,
    eligible: []const Replacement,
    caller_cold: bool,
) ?ValueId {
    const target = f.insts.items(.aux)[i];
    if (target >= funcs.len or eligible[target] != .param) return null;
    const callee = &funcs[target];
    if (callee.profile_cold and caller_cold and callee.attrs.inlining != .always) return null;
    const args = f.callArgsOf(i);
    if (args.len != callee.param_count or f.ret_type != callee.ret_type) return null;
    for (args, callee.param_types[0..args.len]) |arg, ty| {
        const value = f.original(arg);
        if (value == 0 or value > f.param_count or f.insts.items(.ty)[arg] != ty) return null;
    }
    return f.original(args[callee.insts.items(.aux)[eligible[target].param]]);
}

fn nativeChunkCount(len: usize) usize {
    return len / native_chunk_fns + @intFromBool(len % native_chunk_fns != 0);
}

fn inlineSingleCaller(
    a: Allocator,
    view: *Module,
    funcs: []const ssa.Function,
    eligible: []const Replacement,
    caller_id: usize,
) Allocator.Error!void {
    const caller = &view.functions.items[caller_id];
    var shared = true;
    var edges = ssa.remap.Edges{ .ops = caller.insts.items(.op) };
    sites: while (edges.next(false)) |site| {
        const id = caller.insts.items(.aux)[site];
        if (id >= eligible.len or eligible[id] == .none or caller.unwinds(site) or caller.tailCall(site)) continue;
        const f = &funcs[id];
        if (f.profile_cold and caller.attrs.cold and f.attrs.inlining != .always) continue;
        const args = caller.callArgsOf(site);
        if (args.len != f.param_count or caller.insts.items(.ty)[site] != f.ret_type) continue;
        var map: [ssa.MAX_PARAMS + native_size]ValueId = undefined;
        for (1..args.len + 1) |i| {
            const arg = args[f.insts.items(.aux)[i]];
            if (caller.insts.items(.ty)[arg] != f.insts.items(.ty)[i]) continue :sites;
            map[i] = arg;
        }
        for (args.len + 1..f.blocks.items[0].inst_end) |i| {
            const value = f.original(@intCast(i));
            if (value <= args.len) map[i] = map[value];
        }
        var result: Inst = switch (eligible[id]) {
            .none => unreachable,
            .operation => |i| f.insts.get(i),
            .param => |v| .{ .op = .copy, .ty = f.ret_type, .lhs = v },
            .forward => |i| .{
                .op = .copy,
                .ty = f.ret_type,
                .lhs = forwarded(f, i, funcs, eligible, caller.attrs.cold) orelse continue,
            },
        };
        operands(&result, &map);
        if (shared) {
            caller.insts = try caller.insts.clone(a);
            shared = false;
        }
        if (Trace.get(view, caller_id)) |t| {
            try t.insert(view, id, site, f, site, site + 1, @intCast(site), eligible[id] != .forward);
        }
        caller.insts.set(site, result);
    }
}

/// Arena-backed view borrowing unchanged columns from the input. Always
/// read a fixed set of callees per pass so traversal order cannot affect eligibility.
pub fn inlineSingle(a: Allocator, module: *const Module) !Module {
    const lease = if (module.traces == null) try ssa.jobs.lease(module.functions.items.len, 0) else null;
    defer if (lease) |owned| owned.release();
    return inlineSingleWithTeam(a, module, if (lease) |owned| owned.pool else null);
}

fn inlineSingleWithTeam(a: Allocator, module: *const Module, maybe_team: ?*ssa.jobs.Team) !Module {
    var view = module.*;
    view.functions = try module.functions.clone(a);
    const funcs = module.functions.items;
    if (funcs.len == 0) {
        try Trace.capture(&view, "inline");
        return view;
    }
    const team = if (view.traces == null and funcs.len >= ssa.jobs.team_min) maybe_team else null;
    const eligible = try a.alloc(Replacement, funcs.len);
    defer a.free(eligible);
    var any_eligible = false;
    if (team) |workers| {
        const n_chunks = nativeChunkCount(funcs.len);
        var lane_any: [64]bool = @splat(false);
        const Classify = struct {
            funcs: []const ssa.Function,
            eligible: []Replacement,
            lane_any: *[64]bool,

            fn run(ctx: *const @This(), chunk: usize, wc: *pool.WorkerCtx) void {
                const lo = chunk * native_chunk_fns;
                const hi = @min(lo + native_chunk_fns, ctx.funcs.len);
                var found = false;
                for (lo..hi) |id| {
                    const ok = singleOperation(&ctx.funcs[id]);
                    ctx.eligible[id] = ok;
                    if (ok != .none) found = true;
                }
                if (found) ctx.lane_any[wc.worker_id] = true;
            }
        };
        const cctx: Classify = .{ .funcs = funcs, .eligible = eligible, .lane_any = &lane_any };
        workers.parallelFor(n_chunks, &cctx, Classify.run);
        for (lane_any[0..workers.threadCount()]) |yes| {
            if (yes) {
                any_eligible = true;
                break;
            }
        }
        if (any_eligible) {
            var output: ssa.jobs.Output = .{ .child = a };
            var failures: [64]?Allocator.Error = @splat(null);
            const Rewrite = struct {
                view: *Module,
                funcs: []const ssa.Function,
                eligible: []const Replacement,
                output: *ssa.jobs.Output,
                failures: *[64]?Allocator.Error,

                fn run(ctx: *const @This(), chunk: usize, wc: *pool.WorkerCtx) void {
                    if (ctx.failures[wc.worker_id] != null) return;
                    const out_a = ctx.output.lane(wc.worker_id);
                    const lo = chunk * native_chunk_fns;
                    const hi = @min(lo + native_chunk_fns, ctx.funcs.len);
                    for (lo..hi) |caller_id| {
                        inlineSingleCaller(out_a, ctx.view, ctx.funcs, ctx.eligible, caller_id) catch |err| {
                            ctx.failures[wc.worker_id] = err;
                            return;
                        };
                    }
                }
            };
            const rctx: Rewrite = .{
                .view = &view,
                .funcs = funcs,
                .eligible = eligible,
                .output = &output,
                .failures = &failures,
            };
            workers.parallelForSteal(n_chunks, &rctx, Rewrite.run);
            for (failures[0..workers.threadCount()]) |maybe_err| if (maybe_err) |err| return err;
        }
    } else {
        for (funcs, eligible) |*f, *ok| {
            ok.* = singleOperation(f);
            if (ok.* != .none) any_eligible = true;
        }
        if (any_eligible) {
            for (0..funcs.len) |caller_id| {
                try inlineSingleCaller(a, &view, funcs, eligible, caller_id);
            }
        }
    }
    try Trace.capture(&view, "inline");
    try nativeExpressions(a, &view, team);
    return view;
}

const NativeKind = union(enum) {
    none,
    scalar_leaf,
    pair_leaf,
    vector: struct { has_stack: bool, has_encoded: bool },
    forwarder,
    compact_tiny,
};

fn isScalarLeaf(f: *const ssa.Function) bool {
    const n: usize = f.param_count;
    if (f.ret_type == .void or f.insts.len < n + 2 or f.insts.len > n + native_size) return false;
    for (f.blocks.items) |block| {
        for (f.insts.items(.op)[block.inst_start + 1 .. block.inst_end - 1]) |op| {
            if (op != .param and !substitutable(op)) return false;
        }
    }
    return true;
}

/// Small marked helper with local temporaries or trivial multi-block control flow that may collapse into a
/// scalar leaf, pair leaf, or `#[inline(always)]` forwarder after fast dev cleanup and pruned `mem2reg`.
fn isTinyCompactCandidate(f: *const ssa.Function) bool {
    const n: usize = f.param_count;
    if (f.blocks.items.len == 0 or f.blocks.items.len > tiny_compact_blocks) return false;
    if (f.insts.len < n + 2 or f.insts.len > n + tiny_compact_size) return false;
    var calls: usize = 0;
    var has_stack = false;
    const ops = f.insts.items(.op);
    const aux = f.insts.items(.aux);
    for (ops, 0..) |op, i| {
        switch (op) {
            .call_indirect, .syscall, .unwind, .argument_area => return false,
            .call => {
                calls += 1;
                if (calls > 1 or f.attrs.inlining != .always) return false;
            },
            .stack_alloc => {
                if (aux[i] != NONE) return false;
                has_stack = true;
            },
            else => {},
        }
    }
    return has_stack or f.blocks.items.len > 1;
}

/// Thin `#[inline(always)]` single-call wrapper forwarding its parameters (with optional pure/load argument
/// unpacking, as in closure call shims) directly to one callee.
fn isAlwaysForwarder(f: *const ssa.Function, end: Inst, id: usize, funcs: []const ssa.Function) bool {
    if (f.attrs.inlining != .always or f.blocks.items.len > 2 or f.insts.len > @as(usize, f.param_count) + 12) {
        return false;
    }
    var call_idx: ?u32 = null;
    for (f.blocks.items) |block| {
        for (f.insts.items(.op)[block.inst_start + 1 .. block.inst_end - 1], block.inst_start + 1..) |op, i| {
            if (call_idx == null) {
                if (op == .param or substitutable(op)) continue;
                if (op == .call) {
                    call_idx = @intCast(i);
                    continue;
                }
                return false;
            }
            if (op == .copy) continue;
            return false;
        }
    }
    const ci = call_idx orelse return false;
    const target = f.insts.items(.aux)[ci];
    const ret_ok = if (f.ret_type == .void)
        f.insts.items(.ty)[ci] == .void
    else
        f.original(end.lhs) == ci and f.insts.items(.ty)[ci] == f.ret_type;
    if (!ret_ok or target >= funcs.len or target == id or funcs[target].attrs.noreturn_) return false;
    return true;
}

/// Straight-line vector body (`load128`/`store128`/`v128`/vector `encoded`) with no global addresses or calls.
fn classifyVectorLeaf(f: *const ssa.Function) ?struct { has_stack: bool, has_encoded: bool } {
    if (f.insts.len > @as(usize, f.param_count) + vector_leaf_size) return null;
    var has_vector = false;
    var has_stack = false;
    var has_encoded = false;
    for (f.blocks.items) |block| {
        for (f.insts.items(.op)[block.inst_start + 1 .. block.inst_end - 1], block.inst_start + 1..) |op, i| {
            switch (op) {
                .param => {},
                .global_addr, .extern_addr, .thread_addr => return null,
                .load128, .store128, .v128, .vfma => has_vector = true,
                .encoded => {
                    if (!f.insts.items(.ty)[i].isVector()) return null;
                    has_vector = true;
                    has_encoded = true;
                },
                .stack_alloc => {
                    if (f.insts.items(.aux)[i] != NONE) return null;
                    has_stack = true;
                },
                else => if (!substitutable(op)) return null,
            }
        }
    }
    if (!has_vector) return null;
    return .{ .has_stack = has_stack, .has_encoded = has_encoded };
}

fn nativeCandidate(f: *const ssa.Function, id: usize, funcs: []const ssa.Function) NativeKind {
    if ((f.attrs.inlining != .hint and f.attrs.inlining != .always) or
        (f.attrs.cold and !f.profile_cold) or
        f.attrs.noreturn_)
    {
        return .none;
    }
    if (f.blocks.items.len == 0 or f.blocks.items.len > 16) return .none;
    const n: usize = f.param_count;
    if (f.insts.len < n + 2 or f.insts.len > n + vector_leaf_size) return .none;
    if (tails(f)) return .none;
    if (f.ret_type.isPair()) {
        if (f.ret_type != .pair64) return .none;
        if (pairLeaf(f)) return .pair_leaf;
        return if (isTinyCompactCandidate(f)) .compact_tiny else .none;
    }
    if (linearResult(f, f.ret_type)) |end| {
        if (isScalarLeaf(f)) return .scalar_leaf;
        if (isAlwaysForwarder(f, end, id, funcs)) return .forwarder;
        if (classifyVectorLeaf(f)) |v| {
            return .{ .vector = .{ .has_stack = v.has_stack, .has_encoded = v.has_encoded } };
        }
    }
    return if (isTinyCompactCandidate(f)) .compact_tiny else .none;
}

/// Whether `f` is safe to substitute a `.ptr` argument for a `.u64` parameter (or vice versa) without violating SSA
/// validation.
fn ptrIntSafe(f: *const ssa.Function) bool {
    const end = f.insts.get(f.insts.len - 1);
    if (f.ret_type != .void) {
        const ret_val = f.original(end.lhs);
        if (ret_val < f.insts.len and f.insts.items(.op)[ret_val] == .param) return false;
    }
    for (f.insts.items(.op), f.insts.items(.ty)) |op, ty| switch (op) {
        .u64_to_f64, .i64_to_f64, .select => return false,
        .encoded => if (!ty.isVector()) return false,
        else => {},
    };
    return true;
}

const CompactResult = struct {
    kind: NativeKind = .none,
    body: ?ssa.Function = null,
};

/// Compacts a small marked helper without dropping `Known`/`Borrow` annotations, returning its promoted native
/// classification and cloned body when it collapses into a scalar leaf, pair leaf, or `#[inline(always)]` forwarder.
fn compactTinyLeaf(out_a: Allocator, scratch: Allocator, funcs: []const ssa.Function, id: usize) !CompactResult {
    var copy = try funcs[id].clone(scratch);
    _ = try @import("pass.zig").optimizePass(.release, scratch, &copy, scratch, &.{}, false, null);
    if (passes.runs(.slots) and try @import("sroa.zig").runMem2Reg(scratch, &copy, scratch, null)) {
        _ = try @import("pass.zig").optimizePass(.release, scratch, &copy, scratch, &.{}, false, null);
    }
    if (try @import("cfg.zig").simplify(scratch, &copy, scratch, null)) {
        _ = try @import("pass.zig").optimizePass(.release, scratch, &copy, scratch, &.{}, false, null);
    }
    const kind: NativeKind = blk: {
        if (copy.ret_type == .pair64) {
            break :blk if (pairLeaf(&copy)) .pair_leaf else .none;
        }
        const end = linearResult(&copy, copy.ret_type) orelse break :blk .none;
        if (isScalarLeaf(&copy)) break :blk .scalar_leaf;
        if (isAlwaysForwarder(&copy, end, id, funcs)) break :blk .forwarder;
        break :blk .none;
    };
    if (kind == .none) return .{};
    return .{ .kind = kind, .body = try copy.clone(out_a) };
}

/// Folds local temporary stack copies out of a straight-line vector candidate.
/// Returns whether all `stack_alloc`s were eliminated and whether the compacted body still contains `.encoded`.
fn compactVectorLeaf(a: Allocator, scratch: Allocator, view: *Module, id: usize) !?bool {
    const f = &view.functions.items[id];
    var copy = try f.clone(scratch);
    if (pipeline.forget(&copy, .everything)) {
        _ = try @import("pass.zig").optimizePass(.dev, scratch, &copy, scratch, &.{}, false, null);
    }
    _ = try @import("sroa.zig").runTracked(scratch, &copy, scratch, null);
    _ = try @import("pass.zig").optimizePass(.release, scratch, &copy, scratch, &.{}, false, null);
    _ = try @import("cfg.zig").simplify(scratch, &copy, scratch, null);
    const kind = nativeCandidate(&copy, id, view.functions.items);
    if (kind != .vector or kind.vector.has_stack) return null;
    const compacted = try copy.clone(a);
    if (Trace.get(view, id)) |t| try t.record(&compacted, "sroa");
    view.functions.items[id] = compacted;
    return kind.vector.has_encoded;
}

const NativeGrowth = struct {
    vector: usize = 0,
    scalar_net: usize = 0,
    scalar_raw: usize = 0,
};

fn selectNativeSites(
    tmp: Allocator,
    caller: *const ssa.Function,
    id: usize,
    funcs: []const ssa.Function,
    leaves: Bitset,
    scalar_leaves: Bitset,
    forwarders: Bitset,
    graphs: []const Graph,
    growth: *NativeGrowth,
) !struct { sites: []const u32, added: usize } {
    var selected: ArrayList(u32) = .empty;
    var added: usize = 0;
    var edges = ssa.remap.Edges{ .ops = caller.insts.items(.op) };
    sites: while (edges.next(false)) |site| {
        const target = caller.insts.items(.aux)[site];
        // Skip non-eligible targets before reading `funcs[target]` so concurrent caller rewrites remain disjoint.
        if (target >= funcs.len or (!leaves.get(target) and graphs[target].refused != null)) continue;
        if (caller.unwinds(site)) continue;
        if (refusal(id, funcs, site, leaves, graphs) != null) continue;
        const f = &funcs[target];
        const args = caller.callArgsOf(site);
        if (f.ret_type.isPair()) {
            if (args.len != @as(usize, f.param_count) + 1 or caller.insts.items(.ty)[site] != f.ret_type) continue;
            for (args[1..], 0..) |arg, i| {
                if (caller.insts.items(.ty)[arg] != f.param_types[i]) continue :sites;
            }
        } else {
            if (args.len != f.param_count or caller.insts.items(.ty)[site] != f.ret_type) continue;
            var coerced = false;
            for (args, 0..) |arg, i| {
                const aty = caller.insts.items(.ty)[arg];
                const pty = f.param_types[i];
                if (aty == pty) continue;
                if ((aty == .ptr and pty == .u64) or (aty == .u64 and pty == .ptr)) {
                    coerced = true;
                    continue;
                }
                continue :sites;
            }
            if (coerced and !ptrIntSafe(f)) continue;
        }
        const is_scalar = scalar_leaves.get(target);
        const is_forwarder = forwarders.get(target);
        const raw_cost = if (leaves.get(target)) f.insts.len -| 3 else f.insts.len;
        if (is_scalar or is_forwarder) {
            const body_ops = f.insts.len -| (@as(usize, f.param_count) + 2 * f.blocks.items.len);
            const net_growth = if (is_forwarder) body_ops -| 1 else body_ops -| (args.len + 2);
            if (growth.scalar_net + net_growth > native_scalar_growth_limit or
                growth.scalar_raw + raw_cost > native_tiny_raw_limit or
                caller.insts.len + added + raw_cost > tiny_caller_limit)
            {
                continue;
            }
            growth.scalar_net += net_growth;
            growth.scalar_raw += raw_cost;
        } else {
            if (growth.vector + raw_cost > native_growth_limit or
                caller.insts.len + added + raw_cost > native_caller_limit)
            {
                continue;
            }
            growth.vector += raw_cost;
        }
        added += raw_cost;
        assert(caller.insts.len + added <= tiny_caller_limit);
        try selected.append(tmp, @intCast(site));
    }
    return .{ .sites = selected.items, .added = added };
}

const NativeFound = struct { any: bool, any_tiny: bool, any_graph: bool };

fn collectNativeCandidates(
    a: Allocator,
    scratch: *heap.ArenaAllocator,
    worker_scratches: []heap.ArenaAllocator,
    view: *Module,
    leaves: Bitset,
    scalar_leaves: Bitset,
    forwarders: Bitset,
    failed_compact: Bitset,
    graphs: []Graph,
    team: ?*ssa.jobs.Team,
) !NativeFound {
    const funcs = view.functions.items;
    var any = false;
    var any_tiny = false;
    var any_graph = false;
    if (team) |workers| {
        const n_chunks = nativeChunkCount(funcs.len);
        const lanes = workers.threadCount();
        var lane_found: [64]NativeFound = @splat(.{ .any = false, .any_tiny = false, .any_graph = false });
        var lane_compact: [64]ArrayListUnmanaged(usize) = @splat(.empty);
        var lane_tiny: [64]ArrayListUnmanaged(usize) = @splat(.empty);
        var lane_err: [64]?Allocator.Error = @splat(null);
        defer for (lane_compact[0..lanes]) |*list| list.deinit(heap.smp_allocator);
        defer for (lane_tiny[0..lanes]) |*list| list.deinit(heap.smp_allocator);
        const Scan = struct {
            funcs: []const ssa.Function,
            leaves: Bitset,
            scalar_leaves: Bitset,
            forwarders: Bitset,
            failed_compact: Bitset,
            graphs: []Graph,
            lane_found: *[64]NativeFound,
            lane_compact: *[64]ArrayListUnmanaged(usize),
            lane_tiny: *[64]ArrayListUnmanaged(usize),
            lane_err: *[64]?Allocator.Error,

            fn run(ctx: *const @This(), chunk: usize, wc: *pool.WorkerCtx) void {
                const lane = wc.worker_id;
                if (ctx.lane_err[lane] != null) return;
                const lo = chunk * native_chunk_fns;
                const hi = @min(lo + native_chunk_fns, ctx.funcs.len);
                const w_lo = lo / 64;
                const w_hi = @min(w_lo + native_chunk_fns / 64, ctx.leaves.words.len);
                @memset(ctx.leaves.words[w_lo..w_hi], 0);
                @memset(ctx.scalar_leaves.words[w_lo..w_hi], 0);
                @memset(ctx.forwarders.words[w_lo..w_hi], 0);
                @memset(ctx.graphs[lo..hi], .{ .refused = .size });
                var found = ctx.lane_found[lane];
                for (lo..hi) |id| {
                    const f = &ctx.funcs[id];
                    switch (nativeCandidate(f, id, ctx.funcs)) {
                        .none => {},
                        .scalar_leaf, .pair_leaf => {
                            ctx.leaves.set(id);
                            ctx.scalar_leaves.set(id);
                            found.any = true;
                            found.any_tiny = true;
                        },
                        .compact_tiny => {
                            if (!ctx.failed_compact.get(id)) {
                                ctx.lane_tiny[lane].append(heap.smp_allocator, id) catch |err| {
                                    ctx.lane_err[lane] = err;
                                    return;
                                };
                            }
                        },
                        .vector => |v| {
                            if (v.has_stack) {
                                if (!ctx.failed_compact.get(id)) {
                                    ctx.lane_compact[lane].append(heap.smp_allocator, id) catch |err| {
                                        ctx.lane_err[lane] = err;
                                        return;
                                    };
                                }
                                continue;
                            }
                            assert(mem.findScalar(ssa.Op, f.insts.items(.op), .stack_alloc) == null);
                            if (v.has_encoded) {
                                const g = classify(f, id, ctx.funcs);
                                if (g.refused == null) {
                                    ctx.graphs[id] = g;
                                    found.any = true;
                                    found.any_graph = true;
                                }
                            } else {
                                ctx.leaves.set(id);
                                found.any = true;
                            }
                        },
                        .forwarder => {
                            const g = classify(f, id, ctx.funcs);
                            if (g.refused == null) {
                                ctx.graphs[id] = g;
                                ctx.forwarders.set(id);
                                found.any = true;
                                found.any_tiny = true;
                                found.any_graph = true;
                            }
                        },
                    }
                }
                ctx.lane_found[lane] = found;
            }
        };
        const sctx: Scan = .{
            .funcs = funcs,
            .leaves = leaves,
            .scalar_leaves = scalar_leaves,
            .forwarders = forwarders,
            .failed_compact = failed_compact,
            .graphs = graphs,
            .lane_found = &lane_found,
            .lane_compact = &lane_compact,
            .lane_tiny = &lane_tiny,
            .lane_err = &lane_err,
        };
        workers.parallelFor(n_chunks, &sctx, Scan.run);
        for (lane_err[0..lanes]) |maybe_err| if (maybe_err) |err| return err;
        var compact_total: usize = 0;
        var tiny_total: usize = 0;
        for (lane_found[0..lanes], lane_compact[0..lanes], lane_tiny[0..lanes]) |fnd, list, tlist| {
            any = any or fnd.any;
            any_tiny = any_tiny or fnd.any_tiny;
            any_graph = any_graph or fnd.any_graph;
            compact_total += list.items.len;
            tiny_total += tlist.items.len;
        }
        if (tiny_total != 0) {
            const tids = try heap.smp_allocator.alloc(usize, tiny_total);
            defer heap.smp_allocator.free(tids);
            const results = try heap.smp_allocator.alloc(CompactResult, tiny_total);
            defer heap.smp_allocator.free(results);
            @memset(results, .{});
            var pos: usize = 0;
            for (lane_tiny[0..lanes]) |list| {
                @memcpy(tids[pos..][0..list.items.len], list.items);
                pos += list.items.len;
            }
            if (tids.len > 1) mem.sortUnstable(usize, tids, {}, std.sort.asc(usize));
            var output: ssa.jobs.Output = .{ .child = a };
            var compact_err: [64]?anyerror = @splat(null);
            const CompactTiny = struct {
                funcs: []const ssa.Function,
                ids: []const usize,
                results: []CompactResult,
                output: *ssa.jobs.Output,
                scratches: []heap.ArenaAllocator,
                errors: *[64]?anyerror,

                fn run(ctx: *const @This(), idx: usize, wc: *pool.WorkerCtx) void {
                    const lane = wc.worker_id;
                    if (ctx.errors[lane] != null) return;
                    const local = &ctx.scratches[lane];
                    _ = local.reset(.{ .retain_with_limit = @import("../../fast/arena.zig").scratch_kept });
                    ctx.results[idx] = compactTinyLeaf(
                        ctx.output.lane(lane),
                        local.allocator(),
                        ctx.funcs,
                        ctx.ids[idx],
                    ) catch |err| {
                        ctx.errors[lane] = err;
                        return;
                    };
                }
            };
            const cctx: CompactTiny = .{
                .funcs = funcs,
                .ids = tids,
                .results = results,
                .output = &output,
                .scratches = worker_scratches,
                .errors = &compact_err,
            };
            workers.parallelForSteal(tids.len, &cctx, CompactTiny.run);
            for (compact_err[0..lanes]) |maybe_err| if (maybe_err) |err| return err;
            for (tids, results) |id, res| {
                const body = res.body orelse {
                    failed_compact.set(id);
                    continue;
                };
                view.functions.items[id] = body;
                switch (res.kind) {
                    .scalar_leaf, .pair_leaf => {
                        leaves.set(id);
                        scalar_leaves.set(id);
                        any = true;
                        any_tiny = true;
                    },
                    .forwarder => {
                        const g = classify(&funcs[id], id, funcs);
                        if (g.refused == null) {
                            graphs[id] = g;
                            forwarders.set(id);
                            any = true;
                            any_tiny = true;
                            any_graph = true;
                        }
                    },
                    else => unreachable,
                }
            }
        }
        if (compact_total != 0) {
            const ids = try heap.smp_allocator.alloc(usize, compact_total);
            defer heap.smp_allocator.free(ids);
            var pos: usize = 0;
            for (lane_compact[0..lanes]) |list| {
                @memcpy(ids[pos..][0..list.items.len], list.items);
                pos += list.items.len;
            }
            if (ids.len > 1) mem.sortUnstable(usize, ids, {}, std.sort.asc(usize));
            for (ids) |id| {
                _ = scratch.reset(.{ .retain_with_limit = @import("../../fast/arena.zig").scratch_kept });
                const has_encoded = try compactVectorLeaf(a, scratch.allocator(), view, id) orelse {
                    failed_compact.set(id);
                    continue;
                };
                const now = &funcs[id];
                assert(mem.findScalar(ssa.Op, now.insts.items(.op), .stack_alloc) == null);
                if (has_encoded) {
                    const g = classify(now, id, funcs);
                    if (g.refused == null) {
                        graphs[id] = g;
                        any = true;
                        any_graph = true;
                    }
                } else {
                    leaves.set(id);
                    any = true;
                }
            }
        }
        return .{ .any = any, .any_tiny = any_tiny, .any_graph = any_graph };
    }
    leaves.clearAll();
    scalar_leaves.clearAll();
    forwarders.clearAll();
    @memset(graphs, .{ .refused = .size });
    for (funcs, 0..) |*f, id| switch (nativeCandidate(f, id, funcs)) {
        .none => {},
        .scalar_leaf, .pair_leaf => {
            leaves.set(id);
            scalar_leaves.set(id);
            any = true;
            any_tiny = true;
        },
        .compact_tiny => {
            if (failed_compact.get(id)) continue;
            _ = scratch.reset(.{ .retain_with_limit = @import("../../fast/arena.zig").scratch_kept });
            const res = try compactTinyLeaf(a, scratch.allocator(), funcs, id);
            const body = res.body orelse {
                failed_compact.set(id);
                continue;
            };
            if (Trace.get(view, id)) |t| try t.record(&body, "sroa");
            view.functions.items[id] = body;
            switch (res.kind) {
                .scalar_leaf, .pair_leaf => {
                    leaves.set(id);
                    scalar_leaves.set(id);
                    any = true;
                    any_tiny = true;
                },
                .forwarder => {
                    const g = classify(&funcs[id], id, funcs);
                    if (g.refused == null) {
                        graphs[id] = g;
                        forwarders.set(id);
                        any = true;
                        any_tiny = true;
                        any_graph = true;
                    }
                },
                else => unreachable,
            }
        },
        .vector => |v| {
            var has_encoded = v.has_encoded;
            if (v.has_stack) {
                if (failed_compact.get(id)) continue;
                _ = scratch.reset(.{ .retain_with_limit = @import("../../fast/arena.zig").scratch_kept });
                has_encoded = try compactVectorLeaf(a, scratch.allocator(), view, id) orelse {
                    failed_compact.set(id);
                    continue;
                };
            }
            const now = &funcs[id];
            assert(mem.findScalar(ssa.Op, now.insts.items(.op), .stack_alloc) == null);
            if (has_encoded) {
                const g = classify(now, id, funcs);
                if (g.refused == null) {
                    graphs[id] = g;
                    any = true;
                    any_graph = true;
                }
            } else {
                leaves.set(id);
                any = true;
            }
        },
        .forwarder => {
            const g = classify(f, id, funcs);
            if (g.refused == null) {
                graphs[id] = g;
                forwarders.set(id);
                any = true;
                any_tiny = true;
                any_graph = true;
            }
        },
    };
    return .{ .any = any, .any_tiny = any_tiny, .any_graph = any_graph };
}

/// Tiny marked expressions and straight-line vector leaves can contain literals,
/// reads, casts, vector ops and local temporaries. Reuse the SSA remapper only
/// for callers that need extra slots. The native view borrows all unchanged columns.
fn nativeExpressions(a: Allocator, view: *Module, team: ?*ssa.jobs.Team) !void {
    const funcs = view.functions.items;
    var leaves = try Bitset.init(a, funcs.len);
    defer leaves.deinit(a);
    var scalar_leaves = try Bitset.init(a, funcs.len);
    defer scalar_leaves.deinit(a);
    var forwarders = try Bitset.init(a, funcs.len);
    defer forwarders.deinit(a);
    var failed_compact = try Bitset.init(a, funcs.len);
    defer failed_compact.deinit(a);
    const graphs = try a.alloc(Graph, funcs.len);
    defer a.free(graphs);
    const caller_growth = try a.alloc(NativeGrowth, funcs.len);
    defer a.free(caller_growth);
    @memset(caller_growth, .{});
    var scratch = heap.ArenaAllocator.init(a);
    defer scratch.deinit();

    const lanes = if (team) |workers| workers.threadCount() else 1;
    var worker_scratches: [64]heap.ArenaAllocator = undefined;
    if (team != null) {
        for (worker_scratches[0..lanes]) |*arena| arena.* = .init(heap.smp_allocator);
    }
    defer if (team != null) for (worker_scratches[0..lanes]) |*arena| arena.deinit();

    var pass: usize = 0;
    while (pass < native_passes) : (pass += 1) {
        const found = try collectNativeCandidates(
            a,
            &scratch,
            worker_scratches[0..lanes],
            view,
            leaves,
            scalar_leaves,
            forwarders,
            failed_compact,
            graphs,
            team,
        );
        if (!found.any) return;
        if (found.any_graph) {
            _ = scratch.reset(.{ .retain_with_limit = @import("../../fast/arena.zig").scratch_kept });
            try call_graph.stopCycles(scratch.allocator(), graphs);
        }
        const caller_cap = if (found.any_tiny) tiny_caller_limit else native_caller_limit;

        var changed = false;
        if (team) |workers| {
            const n_chunks = nativeChunkCount(funcs.len);
            var output: ssa.jobs.Output = .{ .child = a };
            var lane_changed: [64]bool = @splat(false);
            var lane_err: [64]?anyerror = @splat(null);
            const Rewrite = struct {
                view: *Module,
                leaves: Bitset,
                scalar_leaves: Bitset,
                forwarders: Bitset,
                failed_compact: Bitset,
                graphs: []const Graph,
                caller_growth: []NativeGrowth,
                caller_cap: usize,
                output: *ssa.jobs.Output,
                scratches: *[64]heap.ArenaAllocator,
                lane_changed: *[64]bool,
                lane_err: *[64]?anyerror,

                fn run(ctx: *const @This(), chunk: usize, wc: *pool.WorkerCtx) void {
                    const lane = wc.worker_id;
                    if (ctx.lane_err[lane] != null) return;
                    const out_a = ctx.output.lane(lane);
                    const local_scratch = &ctx.scratches[lane];
                    const all = ctx.view.functions.items;
                    const lo = chunk * native_chunk_fns;
                    const hi = @min(lo + native_chunk_fns, all.len);
                    var any_changed = false;
                    for (lo..hi) |id| {
                        const caller = &all[id];
                        // Never rewrite an eligible callee in the same pass that reads it, keeping output
                        // order-independent.
                        if (caller.absent() or
                            caller.insts.len > ctx.caller_cap or
                            caller.attrs.cold or
                            ctx.leaves.get(id) or
                            ctx.graphs[id].refused == null)
                        {
                            continue;
                        }
                        _ = local_scratch.reset(.{ .retain_with_limit = @import("../../fast/arena.zig").scratch_kept });
                        const tmp = local_scratch.allocator();
                        const pick = selectNativeSites(
                            tmp,
                            caller,
                            id,
                            all,
                            ctx.leaves,
                            ctx.scalar_leaves,
                            ctx.forwarders,
                            ctx.graphs,
                            &ctx.caller_growth[id],
                        ) catch |err| {
                            ctx.lane_err[lane] = err;
                            return;
                        };
                        if (pick.sites.len == 0) continue;
                        rewrite(
                            out_a,
                            tmp,
                            ctx.view,
                            id,
                            pick.added,
                            ctx.leaves,
                            ctx.graphs,
                            pick.sites,
                            null,
                            .borrowed,
                        ) catch |err| {
                            ctx.lane_err[lane] = err;
                            return;
                        };
                        ctx.failed_compact.clear(id);
                        any_changed = true;
                    }
                    if (any_changed) ctx.lane_changed[lane] = true;
                }
            };
            const rctx: Rewrite = .{
                .view = view,
                .leaves = leaves,
                .scalar_leaves = scalar_leaves,
                .forwarders = forwarders,
                .failed_compact = failed_compact,
                .graphs = graphs,
                .caller_growth = caller_growth,
                .caller_cap = caller_cap,
                .output = &output,
                .scratches = &worker_scratches,
                .lane_changed = &lane_changed,
                .lane_err = &lane_err,
            };
            workers.parallelForSteal(n_chunks, &rctx, Rewrite.run);
            for (lane_err[0..lanes]) |maybe_err| if (maybe_err) |err| return err;
            for (lane_changed[0..lanes]) |yes| {
                if (yes) {
                    changed = true;
                    break;
                }
            }
        } else {
            for (funcs, 0..) |*caller, id| {
                // Never rewrite an eligible callee in the same pass that reads it, keeping output order-independent.
                if (caller.absent() or
                    caller.insts.len > caller_cap or
                    caller.attrs.cold or
                    leaves.get(id) or
                    graphs[id].refused == null)
                {
                    continue;
                }
                _ = scratch.reset(.{ .retain_with_limit = @import("../../fast/arena.zig").scratch_kept });
                const tmp = scratch.allocator();
                const pick = try selectNativeSites(
                    tmp,
                    caller,
                    id,
                    funcs,
                    leaves,
                    scalar_leaves,
                    forwarders,
                    graphs,
                    &caller_growth[id],
                );
                if (pick.sites.len == 0) continue;
                try rewrite(a, tmp, view, id, pick.added, leaves, graphs, pick.sites, null, .borrowed);
                failed_compact.clear(id);
                changed = true;
            }
        }
        if (!changed) return;
    }
}

/// Inlines straight-line leaves and small control-flow graphs
/// directly at call sites across the module, returning the number of inlined call sites.
pub fn inlineSmallFunctions(allocator: Allocator, module: *Module, max_insts: usize) !u32 {
    return inlineActive(allocator, module, max_insts, null, false, null, null);
}

// Last use is a traversal position, independent of the caller's ID.
const CallOrder = struct {
    ids: []const u32,
    uses: []const u32,
    root_of: []const u32,
    size: usize,

    fn hotter(funcs: []const ssa.Function, lhs: u32, rhs: u32) bool {
        const l = funcs[lhs].profile_count;
        const r = funcs[rhs].profile_count;
        return if (l == r) lhs < rhs else l > r;
    }

    fn init(
        a: Allocator,
        funcs: []const ssa.Function,
        any_profile: bool,
        work: ?*const call_graph.Work,
        restrict: ?[]const bool,
        replay_scc_seeds: []const u32,
    ) !CallOrder {
        const roots_buf = try a.alloc(u32, funcs.len);
        const ids_buf = try a.alloc(u32, funcs.len);
        const uses = try a.alloc(u32, funcs.len);
        const root_of = try a.alloc(u32, funcs.len);
        @memset(uses, 0);
        @memset(root_of, ssa.NONE);
        var size: usize = 0;
        var root_n: usize = 0;
        for (funcs, 0..) |*f, i| {
            size += f.insts.len;
            if (restrict) |r| if (i >= r.len or !r[i]) continue;
            roots_buf[root_n] = @intCast(i);
            root_n += 1;
        }
        const roots = roots_buf[0..root_n];
        if (any_profile) mem.sortUnstable(u32, roots, funcs, hotter);

        // Postorder without recursion. An address use also rules out sole use.
        // In replay mode, `replay_scc_seeds` lists Build 1's per-round cyclic SCC DFS entry nodes
        // in ascending Build-1 postorder rank so cyclic `Clean_inside` SCCs preserve Build 1's exact
        // intra-SCC postorder even when `Clean_outside` ancestors are absent from `restrict`.
        const seen = try Bitset.init(a, funcs.len);
        var n: usize = 0;
        if (work) |w| {
            const Frame = struct { id: u32, pos: usize = 0 };
            const stack = try a.alloc(Frame, root_n);
            for ([_][]const u32{ replay_scc_seeds, roots }) |pass_roots| {
                for (pass_roots) |root| {
                    if (root >= funcs.len) continue;
                    if (restrict) |r| if (root >= r.len or !r[root]) continue;
                    if (seen.get(root)) continue;
                    seen.set(root);
                    root_of[root] = root;
                    stack[0] = .{ .id = root };
                    var depth: usize = 1;
                    while (depth != 0) {
                        const top = &stack[depth - 1];
                        const list = w.edges[top.id].items;
                        if (top.pos < list.len) {
                            const edge = list[top.pos];
                            top.pos += 1;
                            const id: u32 = edge.target;
                            if (id >= funcs.len) continue;
                            uses[id] +|= 1;
                            if (restrict) |r| if (id >= r.len or !r[id]) continue;
                            if (seen.get(id) or edge.kind == .fn_ptr) continue;
                            seen.set(id);
                            root_of[id] = root;
                            stack[depth] = .{ .id = id };
                            depth += 1;
                        } else {
                            ids_buf[n] = top.id;
                            n += 1;
                            depth -= 1;
                        }
                    }
                }
            }
        } else {
            const Edges = ssa.remap.Edges;
            const Frame = struct { id: u32, edges: Edges };
            const stack = try a.alloc(Frame, root_n);
            for (roots) |root| {
                if (seen.get(root)) continue;
                seen.set(root);
                stack[0] = .{ .id = root, .edges = .{ .ops = funcs[root].insts.items(.op) } };
                var depth: usize = 1;
                while (depth != 0) {
                    const top = &stack[depth - 1];
                    if (top.edges.next(true)) |site| {
                        const f = &funcs[top.id];
                        const id = f.insts.items(.aux)[site];
                        if (id >= funcs.len) continue;
                        uses[id] +|= 1;
                        if (restrict) |r| if (id >= r.len or !r[id]) continue;
                        if (seen.get(id) or f.insts.items(.op)[site] != .call) continue;
                        seen.set(id);
                        stack[depth] = .{ .id = id, .edges = .{ .ops = funcs[id].insts.items(.op) } };
                        depth += 1;
                    } else {
                        ids_buf[n] = top.id;
                        n += 1;
                        depth -= 1;
                    }
                }
            }
        }
        assert(n == root_n);
        return .{ .ids = ids_buf[0..n], .uses = uses, .root_of = root_of, .size = size };
    }

    fn at(order: CallOrder, rank: usize) usize {
        return order.ids[rank];
    }
};

pub const InlineHook = struct {
    const specialize_mod = @import("specialize.zig");

    pub const CloneRecord = struct {
        creator: u32,
        key: specialize_mod.Key,
        target_before_creator: bool = false,
    };

    pub const RedirectRecord = struct {
        caller: u32,
        clone_idx: u8,
        target_before_caller: bool = false,
    };

    pub const BlockedSpec = struct {
        caller: u32,
        target: u32,
        blocker_clone_idx: u8,
        target_before_caller: bool = false,
    };

    pub const CallOverride = struct {
        fn_id: u32,
        start: u32,
        len: u32,
    };

    pub const max_blocked_specs: usize = 512;

    pub const EdgeDelta = struct {
        round: u16,
        caller: u32,
        callee: u32,
        old_cnt: u8,
        new_cnt: u8,
        old_direct: bool = false,
        new_direct: bool = false,
    };

    const PrevEdge = struct {
        callee: u32,
        cnt: u8,
        direct: bool = false,
    };

    pub const SccEntry = struct {
        round: u16,
        entry: u32,
        root: u32,
    };

    pub const RoundGrowth = struct {
        round: u16,
        fn_id: u32,
        growth: u32,
        tight: bool = false,
    };

    pub const InlinedEdge = struct {
        caller: u32,
        callee: u32,
    };

    pub const budget_margin: u64 = 1024;
    pub const max_sensitive_fns: usize = 1024;

    mode: enum { record, replay },
    round: u16 = 0,
    a: Allocator,

    // Shared budget telemetry (recorded on cold, checked on replay).
    budget_refused: bool = false,
    budget_tight: bool = false,
    round0_budget: u64 = 0,
    total_growth_spent: u64 = 0,
    max_site_growth: u64 = 0,
    first_sensitive_round: u16 = math.maxInt(u16),
    tight_start_fn: u32 = ssa.NONE,
    min_safe_headroom: u64 = math.maxInt(u64),
    round_min_headroom: [16]u64 = @splat(math.maxInt(u64)),
    min_safe_shortfall: u64 = math.maxInt(u64),
    sensitive_overflow: bool = false,
    round0_insts: []u32 = &.{},
    round0_meta_insts: []u32 = &.{},
    scc_entries: ArrayListUnmanaged(SccEntry) = .empty,
    active_rounds: []u32 = &.{},
    clean_outside_r0_insts: u64 = 0,
    replay_budget_m2: u64 = 0,
    replay_sensitive_round: u16 = math.maxInt(u16),
    replay_tight_start_fn: u32 = ssa.NONE,
    replay_fsr_clean_growth: u64 = 0,
    replay_fsr_applied: bool = false,
    replay_fsr_underflow: bool = false,
    replay_min_headroom_pre: u64 = math.maxInt(u64),
    replay_round_min_headroom: [16]u64 = @splat(math.maxInt(u64)),
    replay_refused_pre: bool = false,
    replay_dirty_refused_tail: bool = false,
    replay_dirty_spent_unsafe_tail: bool = false,
    replay_dirty_spent_round: u16 = 0,
    replay_dirty_spent_id: u32 = ssa.NONE,
    replay_dirty_spent_growth: u32 = 0,
    replay_dirty_refused_round: u16 = 0,
    replay_dirty_refused_id: u32 = ssa.NONE,
    replay_round_start_budget: u64 = 0,
    replay_dirty_after_clean_spenders: []const bool = &.{},
    replay_b1_dirty_tail_growth: []const u32 = &.{},
    replay_dirty_before_tight: []const bool = &.{},
    replay_dirty_before_tight_growth: u64 = 0,
    replay_sensitive_mask: []const bool = &.{},
    replay_nonsens_in_tail: bool = false,

    // Record-mode inputs & outputs.
    pre_call_off: []const u32 = &.{},
    pre_call_data: []const u32 = &.{},
    prev_edges: [][]const PrevEdge = &.{},
    edge_deltas: ArrayListUnmanaged(EdgeDelta) = .empty,
    inlined_edges: ArrayListUnmanaged(InlinedEdge) = .empty,
    inlined_edge_seen: std.AutoHashMapUnmanaged(u64, void) = .empty,
    round_growth: ArrayListUnmanaged(RoundGrowth) = .empty,
    sensitive_fns: ArrayListUnmanaged(u32) = .empty,
    ever_inlinable: []bool = &.{},
    ever_recursive: []bool = &.{},
    spec_candidate: []bool = &.{},
    silent_changed: []bool = &.{},
    profile_mask_changed: []bool = &.{},
    init_silent: []bool = &.{},
    clones: [specialize_mod.max_clones]CloneRecord = undefined,
    clone_count: u8 = 0,
    redirects: ArrayListUnmanaged(RedirectRecord) = .empty,
    blocked_specs: ArrayListUnmanaged(BlockedSpec) = .empty,
    blocked_specs_overflow: bool = false,
    r0_call_overrides: ArrayListUnmanaged(CallOverride) = .empty,
    r0_call_pool: ArrayListUnmanaged(u32) = .empty,

    // Replay-mode inputs & outputs.
    in_cone: ?[]const bool = null,
    is_dirty: []const bool = &.{},
    ext_uses: []const u8 = &.{},
    b1_was_sole: []const bool = &.{},
    outside_needs_cone: []const bool = &.{},
    outside_must_follow: []const bool = &.{},
    outside_r0_meta_insts: []const u32 = &.{},
    replay_scc_candidates: []const SccEntry = &.{},
    replay_scc_monotone: bool = false,
    replay_scc_allow_seed: bool = false,
    replay_min_barrier_anc: u32 = ssa.NONE,
    /// Active barrier classification for `M2` functions (`0` = none, `1` = `fn_ptr`-only, `2` = full opaque callee).
    barrier_kind: []const u8 = &.{},
    barrier_r0_meta_insts: []const u32 = &.{},
    barrier_init_silent: []const bool = &.{},
    barrier_r0_noreturn: []const bool = &.{},
    seeded_clones: []const specialize_mod.Key = &.{},
    replay_clones: []const CloneRecord = &.{},
    replay_redirects: []const RedirectRecord = &.{},
    replay_blocked_specs: []const BlockedSpec = &.{},
    replay_r0_override_idx: []const u32 = &.{},
    replay_r0_overrides: []const CallOverride = &.{},
    replay_r0_call_pool: []const u32 = &.{},
    materialized_clones: [specialize_mod.max_clones]?ssa.Function = @splat(null),
    replay_round_growth: ArrayListUnmanaged(u64) = .empty,
    replay_dirty_round_growth: ArrayListUnmanaged(u64) = .empty,
    replay_dirty_tail_spends: ArrayListUnmanaged(RoundGrowth) = .empty,
    dirty_can_skip_spec: []bool = &.{},
    missing_cone_targets: ArrayListUnmanaged(u32) = .empty,
    aborted: bool = false,
    abort_reason: u8 = 0,
    abort_id: u32 = ssa.NONE,
    abort_target: u32 = ssa.NONE,

    pub fn noteBlockedSpec(
        self: *InlineHook,
        caller: u32,
        target: u32,
        blocker_clone_idx: u8,
        target_before_caller: bool,
    ) !void {
        for (self.blocked_specs.items) |*prev| {
            if (prev.caller == caller and prev.target == target) {
                if (blocker_clone_idx > prev.blocker_clone_idx) prev.blocker_clone_idx = blocker_clone_idx;
                return;
            }
        }
        if (self.blocked_specs.items.len >= max_blocked_specs) {
            self.blocked_specs_overflow = true;
            return;
        }
        try self.blocked_specs.append(self.a, .{
            .caller = caller,
            .target = target,
            .blocker_clone_idx = blocker_clone_idx,
            .target_before_caller = target_before_caller,
        });
    }

    pub fn recordRound0Calls(
        self: *InlineHook,
        scratch: Allocator,
        n_fns: usize,
        work: *const call_graph.Work,
    ) !void {
        if (self.pre_call_off.len <= n_fns) return;
        const seen_mark = try scratch.alloc(u32, n_fns);
        @memset(seen_mark, 0);
        var epoch: u32 = 0;
        var cur: ArrayListUnmanaged(u32) = .empty;
        for (0..n_fns) |fi| {
            cur.clearRetainingCapacity();
            epoch +%= 1;
            if (epoch == 0) {
                @memset(seen_mark, 0);
                epoch = 1;
            }
            for (work.edges[fi].items) |edge| {
                if (edge.kind == .fn_ptr or edge.target >= n_fns) continue;
                if (seen_mark[edge.target] == epoch) continue;
                seen_mark[edge.target] = epoch;
                try cur.append(scratch, edge.target);
            }
            const pre_slice = self.pre_call_data[self.pre_call_off[fi]..self.pre_call_off[fi + 1]];
            if (!mem.eql(u32, cur.items, pre_slice)) {
                const start: u32 = @intCast(self.r0_call_pool.items.len);
                try self.r0_call_pool.appendSlice(self.a, cur.items);
                try self.r0_call_overrides.append(self.a, .{
                    .fn_id = @intCast(fi),
                    .start = start,
                    .len = @intCast(cur.items.len),
                });
            }
        }
    }

    pub fn noteInlinedEdge(self: *InlineHook, caller: u32, callee: u32) !void {
        const key: u64 = (@as(u64, caller) << 32) | callee;
        const gop = try self.inlined_edge_seen.getOrPut(self.a, key);
        if (!gop.found_existing) try self.inlined_edges.append(self.a, .{ .caller = caller, .callee = callee });
    }

    pub fn noteSensitive(self: *InlineHook, fn_id: u32) !void {
        if (self.round < self.first_sensitive_round) {
            self.first_sensitive_round = self.round;
            self.tight_start_fn = fn_id;
        }
        for (self.sensitive_fns.items) |prev| if (prev == fn_id) return;
        if (self.sensitive_fns.items.len >= max_sensitive_fns) {
            self.sensitive_overflow = true;
            return;
        }
        try self.sensitive_fns.append(self.a, fn_id);
    }

    pub fn recordRoundSccEntries(
        self: *InlineHook,
        scratch: Allocator,
        n_fns: usize,
        work: *const call_graph.Work,
        order_ids: []const u32,
        root_of: []const u32,
    ) !void {
        if (n_fns < 2) return;
        const post_rank = try scratch.alloc(u32, n_fns);
        @memset(post_rank, ssa.NONE);
        for (order_ids, 0..) |oid, r| post_rank[oid] = @intCast(r);

        const unvisited = ssa.NONE;
        const idx_arr = try scratch.alloc(u32, n_fns);
        @memset(idx_arr, unvisited);
        const low_arr = try scratch.alloc(u32, n_fns);
        var on_stk = try Bitset.init(scratch, n_fns);
        const tarjan = try scratch.alloc(u32, n_fns);
        var tarjan_len: usize = 0;
        const TFrame = struct { id: u32, pos: usize = 0 };
        const tstk = try scratch.alloc(TFrame, n_fns);
        var next_idx: u32 = 0;
        var entries: ArrayListUnmanaged(u32) = .empty;
        for (0..n_fns) |start_usize| {
            const start: u32 = @intCast(start_usize);
            if (idx_arr[start] != unvisited) continue;
            idx_arr[start] = next_idx;
            low_arr[start] = next_idx;
            next_idx += 1;
            tarjan[tarjan_len] = start;
            tarjan_len += 1;
            on_stk.set(start);
            tstk[0] = .{ .id = start };
            var depth: usize = 1;
            while (depth != 0) {
                const top = &tstk[depth - 1];
                const list = work.edges[top.id].items;
                if (top.pos < list.len) {
                    const edge = list[top.pos];
                    top.pos += 1;
                    if (edge.kind == .fn_ptr) continue;
                    const to = edge.target;
                    if (to >= n_fns) continue;
                    if (idx_arr[to] == unvisited) {
                        idx_arr[to] = next_idx;
                        low_arr[to] = next_idx;
                        next_idx += 1;
                        tarjan[tarjan_len] = to;
                        tarjan_len += 1;
                        on_stk.set(to);
                        tstk[depth] = .{ .id = to };
                        depth += 1;
                    } else if (on_stk.get(to)) {
                        low_arr[top.id] = @min(low_arr[top.id], idx_arr[to]);
                    }
                } else {
                    const cur = top.id;
                    if (low_arr[cur] == idx_arr[cur]) {
                        const scc_end = tarjan_len;
                        while (true) {
                            tarjan_len -= 1;
                            const m = tarjan[tarjan_len];
                            on_stk.clear(m);
                            if (m == cur) break;
                        }
                        const members = tarjan[tarjan_len..scc_end];
                        if (members.len >= 2) {
                            var best_id: u32 = ssa.NONE;
                            var best_rank: u32 = 0;
                            for (members) |m| {
                                const rk = post_rank[m];
                                if (rk != ssa.NONE and (best_id == ssa.NONE or rk > best_rank)) {
                                    best_id = m;
                                    best_rank = rk;
                                }
                            }
                            if (best_id != ssa.NONE) try entries.append(scratch, best_id);
                        }
                    }
                    depth -= 1;
                    if (depth != 0) {
                        const parent = tstk[depth - 1].id;
                        low_arr[parent] = @min(low_arr[parent], low_arr[cur]);
                    }
                }
            }
        }
        if (entries.items.len > 1) {
            mem.sortUnstable(u32, entries.items, post_rank, struct {
                fn less(ranks: []const u32, lhs: u32, rhs: u32) bool {
                    return ranks[lhs] < ranks[rhs];
                }
            }.less);
        }
        for (entries.items) |e| {
            try self.scc_entries.append(self.a, .{
                .round = self.round,
                .entry = e,
                .root = if (e < root_of.len) root_of[e] else e,
            });
        }
    }

    pub fn recordRoundUses(
        self: *InlineHook,
        scratch: Allocator,
        n_fns: usize,
        work: *const call_graph.Work,
    ) !void {
        if (self.prev_edges.len < n_fns) {
            const grown = try self.a.alloc([]const PrevEdge, n_fns);
            @memcpy(grown[0..self.prev_edges.len], self.prev_edges);
            @memset(grown[self.prev_edges.len..n_fns], &.{});
            self.prev_edges = grown;
        }
        var cur: ArrayListUnmanaged(PrevEdge) = .empty;
        for (0..n_fns) |caller| {
            const raw = work.edges[caller].items;
            const prev = self.prev_edges[caller];
            if (raw.len == 0 and prev.len == 0) continue;
            cur.clearRetainingCapacity();
            if (raw.len != 0) {
                try cur.ensureTotalCapacity(scratch, raw.len);
                for (raw) |edge| {
                    if (edge.target < n_fns) {
                        cur.appendAssumeCapacity(.{
                            .callee = edge.target,
                            .cnt = 1,
                            .direct = edge.kind != .fn_ptr,
                        });
                    }
                }
                if (cur.items.len > 1) {
                    mem.sortUnstable(PrevEdge, cur.items, {}, struct {
                        fn less(_: void, x: PrevEdge, y: PrevEdge) bool {
                            return x.callee < y.callee;
                        }
                    }.less);
                    var w: usize = 1;
                    for (cur.items[1..]) |item| {
                        if (item.callee == cur.items[w - 1].callee) {
                            if (cur.items[w - 1].cnt < 2) cur.items[w - 1].cnt = 2;
                            if (item.direct) cur.items[w - 1].direct = true;
                        } else {
                            cur.items[w] = item;
                            w += 1;
                        }
                    }
                    cur.items.len = w;
                }
            }
            var pi: usize = 0;
            var ci: usize = 0;
            var changed = false;
            const c_id: u32 = @intCast(caller);
            while (pi < prev.len or ci < cur.items.len) {
                if (pi < prev.len and (ci == cur.items.len or prev[pi].callee < cur.items[ci].callee)) {
                    try self.edge_deltas.append(self.a, .{
                        .round = self.round,
                        .caller = c_id,
                        .callee = prev[pi].callee,
                        .old_cnt = prev[pi].cnt,
                        .new_cnt = 0,
                        .old_direct = prev[pi].direct,
                        .new_direct = false,
                    });
                    changed = true;
                    pi += 1;
                } else if (ci < cur.items.len and (pi == prev.len or cur.items[ci].callee < prev[pi].callee)) {
                    try self.edge_deltas.append(self.a, .{
                        .round = self.round,
                        .caller = c_id,
                        .callee = cur.items[ci].callee,
                        .old_cnt = 0,
                        .new_cnt = cur.items[ci].cnt,
                        .old_direct = false,
                        .new_direct = cur.items[ci].direct,
                    });
                    changed = true;
                    ci += 1;
                } else {
                    if (prev[pi].cnt != cur.items[ci].cnt or prev[pi].direct != cur.items[ci].direct) {
                        try self.edge_deltas.append(self.a, .{
                            .round = self.round,
                            .caller = c_id,
                            .callee = prev[pi].callee,
                            .old_cnt = prev[pi].cnt,
                            .new_cnt = cur.items[ci].cnt,
                            .old_direct = prev[pi].direct,
                            .new_direct = cur.items[ci].direct,
                        });
                        changed = true;
                    }
                    pi += 1;
                    ci += 1;
                }
            }
            if (changed) {
                self.prev_edges[caller] = if (cur.items.len == 0) &.{} else try self.a.dupe(PrevEdge, cur.items);
            }
        }
    }
};

/// Verifies exact round-0 specialization ordering across all Build-1 clone creators,
/// redirected callers, and blocked specialization sites using exact post-`each_fn`/post-`devirt`
/// direct call edges (`work.edges` for `Cone(Dirty)`, `replay_r0_overrides` + pre-`rounds` calls
/// for `Clean_outside`), and populates `h.dirty_can_skip_spec` when global clone slots are full.
pub fn verifyReplaySpecOrder(
    scratch: Allocator,
    funcs: []const ssa.Function,
    any_profile: bool,
    work: ?*const call_graph.Work,
    h: *InlineHook,
) !bool {
    const n_fns = funcs.len;
    const clones = h.replay_clones;
    if (clones.len == 0) return true;

    const roots = try scratch.alloc(u32, n_fns);
    for (roots, 0..) |*r, i| r.* = @intCast(i);
    if (any_profile) mem.sortUnstable(u32, roots, funcs, CallOrder.hotter);

    const post_rank = try scratch.alloc(u32, n_fns);
    @memset(post_rank, ssa.NONE);
    const seen_dfs = try Bitset.init(scratch, n_fns);
    const Frame = struct { id: u32, pos: usize = 0 };
    const stk = try scratch.alloc(Frame, n_fns);
    var cur_rank: u32 = 0;

    for (roots) |root| {
        if (seen_dfs.get(root)) continue;
        seen_dfs.set(root);
        stk[0] = .{ .id = root };
        var depth: usize = 1;
        while (depth != 0) {
            const top = &stk[depth - 1];
            const u = top.id;
            const in_c = if (h.in_cone) |cone| (u < cone.len and cone[u]) else false;
            var pushed = false;
            if (in_c and work != null) {
                const list = work.?.edges[u].items;
                while (top.pos < list.len) {
                    const edge = list[top.pos];
                    top.pos += 1;
                    if (edge.kind == .fn_ptr or edge.target >= n_fns or seen_dfs.get(edge.target)) continue;
                    seen_dfs.set(edge.target);
                    stk[depth] = .{ .id = edge.target };
                    depth += 1;
                    pushed = true;
                    break;
                }
            } else if (!in_c and u < h.replay_r0_override_idx.len and h.replay_r0_override_idx[u] != ssa.NONE) {
                const ov = h.replay_r0_overrides[h.replay_r0_override_idx[u]];
                const list = h.replay_r0_call_pool[ov.start..][0..ov.len];
                while (top.pos < list.len) {
                    const callee = list[top.pos];
                    top.pos += 1;
                    if (callee >= n_fns or seen_dfs.get(callee)) continue;
                    seen_dfs.set(callee);
                    stk[depth] = .{ .id = callee };
                    depth += 1;
                    pushed = true;
                    break;
                }
            } else {
                const f = &funcs[u];
                const ops = f.insts.items(.op);
                const auxs = f.insts.items(.aux);
                while (top.pos < ops.len) {
                    const i = top.pos;
                    top.pos += 1;
                    if (ops[i] == .call) {
                        const callee = auxs[i];
                        if (callee < n_fns and !seen_dfs.get(callee)) {
                            seen_dfs.set(callee);
                            stk[depth] = .{ .id = callee };
                            depth += 1;
                            pushed = true;
                            break;
                        }
                    }
                }
            }
            if (!pushed) {
                post_rank[u] = cur_rank;
                cur_rank += 1;
                depth -= 1;
            }
        }
    }

    for (clones, 0..) |cl, j| {
        if (cl.creator >= n_fns or cl.key.target >= n_fns) return false;
        if (post_rank[cl.creator] == ssa.NONE or post_rank[cl.key.target] == ssa.NONE) return false;
        if (j != 0 and post_rank[cl.creator] < post_rank[clones[j - 1].creator]) return false;
        if ((post_rank[cl.key.target] < post_rank[cl.creator]) != cl.target_before_creator) return false;
    }
    for (h.replay_redirects) |redir| {
        if (redir.caller >= n_fns or redir.clone_idx >= clones.len) return false;
        const cl = clones[redir.clone_idx];
        if (post_rank[redir.caller] < post_rank[cl.creator]) return false;
        if ((post_rank[cl.key.target] < post_rank[redir.caller]) != redir.target_before_caller) return false;
    }
    for (h.replay_blocked_specs) |bs| {
        if (bs.caller >= n_fns or bs.target >= n_fns or bs.blocker_clone_idx >= clones.len) return false;
        if (post_rank[bs.caller] < post_rank[clones[bs.blocker_clone_idx].creator]) return false;
        if ((post_rank[bs.target] < post_rank[bs.caller]) != bs.target_before_caller) return false;
    }
    if (clones.len == @import("specialize.zig").max_clones and h.dirty_can_skip_spec.len != 0) {
        const cutoff = post_rank[clones[clones.len - 1].creator];
        const lim = @min(n_fns, @min(h.is_dirty.len, h.dirty_can_skip_spec.len));
        for (0..lim) |id2| {
            if (h.is_dirty[id2] and post_rank[id2] > cutoff) h.dirty_can_skip_spec[id2] = true;
        }
    }
    return true;
}

pub fn inlineActive(
    allocator: Allocator,
    module: *Module,
    max_insts: usize,
    modified: ?[]bool,
    specialize: bool,
    team: ?*pool.WorkPool,
    work: ?*call_graph.Work,
) !u32 {
    return inlineActiveTracked(allocator, module, max_insts, modified, specialize, team, work, null);
}

pub fn inlineActiveTracked(
    allocator: Allocator,
    module: *Module,
    max_insts: usize,
    modified: ?[]bool,
    specialize: bool,
    team: ?*pool.WorkPool,
    work: ?*call_graph.Work,
    hook: ?*InlineHook,
) !u32 {
    if (modified) |mask| @memset(mask, false);
    const n_fns = module.functions.items.len;
    if (n_fns == 0) return 0;
    const restrict = if (hook) |h| h.in_cone else null;

    var scratch_arena = heap.ArenaAllocator.init(heap.smp_allocator);
    defer scratch_arena.deinit();
    const scratch = scratch_arena.allocator();

    var total: u32 = 0;

    var any_profile = false;
    for (module.functions.items) |*f| {
        if (f.profile_count != 0) {
            any_profile = true;
            break;
        }
    }
    const eligible = if (work) |w| w.leaves else try Bitset.init(scratch, n_fns);
    for (module.functions.items, 0..) |*f, fi| {
        if (restrict) |r| if (fi >= r.len or !r[fi]) continue;
        if (work) |w| if (!w.active[fi]) continue;
        eligible.clear(fi);
        const hot_profiled = any_profile and f.profile_count > 0;
        const limit = switch (f.attrs.inlining) {
            .always => math.maxInt(usize),
            .hint => @max(if (hot_profiled) pgo_hot_body_limit else choices.limits.graph, max_insts *| 2),
            .auto => @max(max_insts, bodyLimit(.auto, hot_profiled)),
            .never => continue,
        };
        if (straight(f, limit)) eligible.set(fi);
    }

    const last_use = try scratch.alloc(usize, if (specialize and team != null) n_fns else 0);
    @memset(last_use, 0);
    const graphs = if (work) |w| w.graphs[0..n_fns] else try scratch.alloc(Graph, n_fns);
    // Value-only metadata snapshot (zero slice pointers) shared by both parallel and serial pre-passes
    // so worker count never changes devirtualization, speculation, or classification decisions.
    const metas = try scratch.alloc(devirt.FnMeta, n_fns);
    for (module.functions.items, metas) |*f, *dst| dst.* = .of(f);
    if (hook) |h| {
        if (h.mode == .record and specialize and work != null) {
            h.round0_meta_insts = try h.a.alloc(u32, n_fns);
            for (metas, 0..) |meta, fi| h.round0_meta_insts[fi] = @intCast(meta.inst_len);
        } else if (h.mode == .replay and h.outside_r0_meta_insts.len != 0) {
            for (0..n_fns) |fi| {
                if (restrict) |r| if (fi < r.len and r[fi]) continue;
                if (fi < h.outside_r0_meta_insts.len) metas[fi].inst_len = h.outside_r0_meta_insts[fi];
            }
        }
    }
    const pre_changed = try scratch.alloc(bool, n_fns);
    @memset(pre_changed, false);
    var silent: ?Bitset = null;
    if (team != null and module.traces == null) {
        const pre_jobs = try scratch.alloc(usize, n_fns);
        var pre_n: usize = 0;
        var any_unwind = false;
        for (0..n_fns) |i| {
            if (restrict) |r| if (i >= r.len or !r[i]) continue;
            if (work) |w| if (!w.active[i]) continue;
            graphs[i] = .{ .refused = .never };
            if (eligible.get(i)) continue;
            pre_jobs[pre_n] = i;
            pre_n += 1;
            if (!any_unwind and mem.findScalar(ssa.Op, module.functions.items[i].insts.items(.op), .unwind) != null) {
                any_unwind = true;
            }
        }
        if (any_unwind) {
            const set = try Bitset.init(scratch, n_fns);
            for (module.functions.items, 0..) |*g, k| {
                if (silentBody(module, g)) set.set(k);
            }
            silent = set;
        }
        if (pre_n >= ssa.jobs.team_min) {
            const PreBatch = struct {
                output: ssa.jobs.Output,
                module: *Module,
                metas: []const devirt.FnMeta,
                silent: ?Bitset,
                speculate: bool,
                any_profile: bool,
                modified: ?[]bool,
                pre_changed: []bool,
                graphs: []Graph,
                totals: []u32,
                errors: []?anyerror,

                fn run(self: *@This(), id: usize, lane: usize, core: *ssa.jobs.Scratch) void {
                    self.one(id, lane, core.allocator()) catch |err| {
                        self.errors[lane] = err;
                    };
                }

                fn one(self: *@This(), id: usize, lane: usize, tmp: Allocator) !void {
                    const out_a = self.output.lane(lane);
                    const f = &self.module.functions.items[id];
                    var s_copy = self.silent;
                    const quieter = try dropPads(out_a, tmp, self.module, id, &s_copy);
                    const promoted = try devirt.promoteWithMeta(out_a, self.module, id, self.metas, self.speculate) +
                        if (passes.runs(.transfers))
                            try transfers.run(out_a, self.module, id)
                        else
                            0;
                    const changed = promoted != 0 or quieter;
                    self.pre_changed[id] = changed;
                    if (self.modified) |mask| {
                        mask[id] = changed;
                        self.totals[lane] += promoted;
                    }
                    self.totals[lane] += @intFromBool(quieter);
                    if (f.attrs.inlining != .never) {
                        self.graphs[id] = classifyMeta(f, id, self.metas, self.any_profile);
                    }
                }
            };
            const lanes = team.?.threadCount();
            const totals = try scratch.alloc(u32, lanes);
            @memset(totals, 0);
            const pre_errors = try scratch.alloc(?anyerror, lanes);
            @memset(pre_errors, null);
            var pre_batch: PreBatch = .{
                .output = .{ .child = allocator },
                .module = module,
                .metas = metas,
                .silent = silent,
                .speculate = specialize,
                .any_profile = any_profile,
                .modified = modified,
                .pre_changed = pre_changed,
                .graphs = graphs,
                .totals = totals,
                .errors = pre_errors,
            };
            try ssa.jobs.each(team, module, pre_jobs[0..pre_n], &pre_batch, PreBatch.run);
            for (pre_errors) |failure| if (failure) |err| return err;
            for (totals) |cnt| total += cnt;
        } else {
            for (pre_jobs[0..pre_n]) |i| {
                const f = &module.functions.items[i];
                const quieter = try dropPads(allocator, scratch, module, i, &silent);
                const promoted = try devirt.promoteWithMeta(allocator, module, i, metas, specialize) +
                    if (passes.runs(.transfers))
                        try transfers.run(allocator, module, i)
                    else
                        0;
                const changed = promoted != 0 or quieter;
                pre_changed[i] = changed;
                if (modified) |mask| {
                    mask[i] = changed;
                    total += promoted;
                }
                total += @intFromBool(quieter);
                if (f.attrs.inlining != .never) graphs[i] = classifyMeta(f, i, metas, any_profile);
            }
        }
    } else {
        for (0..n_fns) |i| {
            const f = &module.functions.items[i];
            if (restrict) |r| if (i >= r.len or !r[i]) continue;
            if (work) |w| if (!w.active[i]) continue;
            graphs[i] = .{ .refused = .never };
            if (eligible.get(i)) continue;
            // Straight-line leaves have already proved they contain no calls.
            // Promote before classifying the remaining graphs, since a guard
            // changes both the block count and the caller instruction IDs.
            // What it takes away, `transfers` reads: a call with a pad is none of a known length.
            const quieter = try dropPads(allocator, scratch, module, i, &silent);
            const promoted = try devirt.promoteWithMeta(allocator, module, i, metas, specialize) +
                if (passes.runs(.transfers))
                    try transfers.run(allocator, module, i)
                else
                    0;
            if (Trace.get(module, i)) |t| try t.record(f, "devirt");
            const changed = promoted != 0 or quieter;
            pre_changed[i] = changed;
            if (modified) |mask| {
                mask[i] = changed;
                total += promoted;
            }
            total += @intFromBool(quieter);
            if (f.attrs.inlining != .never) graphs[i] = classifyMeta(f, i, metas, any_profile);
        }
    }
    if (work) |w| {
        try w.syncEdgesRestricted(module.functions.items, pre_changed, restrict);
    }
    var replay_scc_seeds: []const u32 = &.{};
    if (hook) |h| {
        if (h.mode == .replay and h.replay_scc_candidates.len != 0) {
            if (restrict) |r| {
                const w = work orelse return 0;
                const min_dirty = try scratch.alloc(u32, n_fns);
                @memset(min_dirty, ssa.NONE);
                const wl = try scratch.alloc(u32, n_fns + 1);
                const in_wl = try scratch.alloc(bool, n_fns);
                @memset(in_wl, false);
                var head: usize = 0;
                var tail: usize = 0;
                for (0..n_fns) |i| {
                    if (i >= r.len or !r[i] or i >= h.is_dirty.len or !h.is_dirty[i]) continue;
                    var eff_id: u32 = @intCast(i);
                    if (i < h.barrier_kind.len and h.barrier_kind[i] == 2 and h.replay_min_barrier_anc < eff_id) {
                        eff_id = h.replay_min_barrier_anc;
                    }
                    min_dirty[i] = eff_id;
                    wl[tail] = @intCast(i);
                    tail += 1;
                    in_wl[i] = true;
                }
                const cap = wl.len;
                while (head != tail) {
                    const u = wl[head];
                    head = (head + 1) % cap;
                    in_wl[u] = false;
                    const val = min_dirty[u];
                    for (w.edges[u].items) |edge| {
                        if (edge.kind == .fn_ptr) continue;
                        const v = edge.target;
                        if (v >= n_fns or v >= r.len or !r[v] or val >= min_dirty[v]) continue;
                        min_dirty[v] = val;
                        if (!in_wl[v]) {
                            wl[tail] = v;
                            tail = (tail + 1) % cap;
                            in_wl[v] = true;
                        }
                    }
                }
                var seeds: ArrayListUnmanaged(u32) = .empty;
                for (h.replay_scc_candidates) |se| {
                    const e2 = se.entry;
                    if (e2 == ssa.NONE or e2 >= n_fns or e2 >= r.len or !r[e2]) continue;
                    if (e2 < h.is_dirty.len and h.is_dirty[e2]) continue;
                    const r2 = se.root;
                    const root_outside = r2 != ssa.NONE and r2 < n_fns and (r2 >= r.len or !r[r2]);
                    if (root_outside) {
                        if (h.replay_scc_allow_seed and min_dirty[e2] > r2) {
                            try seeds.append(scratch, e2);
                        } else {
                            h.aborted = true;
                            h.abort_reason = 11;
                            h.abort_id = e2;
                            h.abort_target = r2;
                            return 0;
                        }
                    } else if (!h.replay_scc_monotone) {
                        h.aborted = true;
                        h.abort_reason = 11;
                        h.abort_id = e2;
                        h.abort_target = r2;
                        return 0;
                    }
                }
                replay_scc_seeds = seeds.items;
            }
        }
    }
    const order = try CallOrder.init(
        scratch,
        module.functions.items,
        specialize and any_profile,
        work,
        restrict,
        replay_scc_seeds,
    );
    if (hook) |h| {
        if (h.mode == .record and work != null) {
            if (specialize) {
                h.round0_insts = try h.a.alloc(u32, n_fns);
                h.active_rounds = try h.a.alloc(u32, n_fns);
                h.ever_inlinable = try h.a.alloc(bool, n_fns);
                h.ever_recursive = try h.a.alloc(bool, n_fns);
                h.spec_candidate = try h.a.alloc(bool, n_fns);
                h.silent_changed = try h.a.alloc(bool, n_fns);
                h.profile_mask_changed = try h.a.alloc(bool, n_fns);
                h.init_silent = try h.a.alloc(bool, n_fns);
                @memset(h.active_rounds, 0);
                @memset(h.ever_inlinable, false);
                @memset(h.ever_recursive, false);
                @memset(h.silent_changed, false);
                @memset(h.profile_mask_changed, false);
                for (module.functions.items, 0..) |*f, fi| {
                    h.round0_insts[fi] = @intCast(f.insts.len);
                    h.spec_candidate[fi] = f.param_count != 0 and
                        f.insts.len <= 128 and
                        f.blocks.items.len >= 2 and
                        f.blocks.items.len <= 16 and
                        !f.attrs.cold;
                    h.init_silent[fi] = silentBody(module, f);
                }
                try h.recordRound0Calls(scratch, n_fns, work.?);
            }
            const round_bit: u32 = if (h.round < 32) @as(u32, 1) << @intCast(h.round) else 0;
            const lim = @min(n_fns, h.ever_inlinable.len);
            for (0..lim) |fi| {
                if (round_bit != 0 and work.?.active[fi]) h.active_rounds[fi] |= round_bit;
                if (eligible.get(fi) or graphs[fi].refused == null) h.ever_inlinable[fi] = true;
                const f_cur = &module.functions.items[fi];
                if (!h.silent_changed[fi] and silentBody(module, f_cur) != h.init_silent[fi]) {
                    h.silent_changed[fi] = true;
                }
                const r0_meta = h.round0_meta_insts[fi];
                const cur_meta = metas[fi].inst_len;
                if (!h.profile_mask_changed[fi] and
                    ((cur_meta <= tiny_helper_insts) != (r0_meta <= tiny_helper_insts) or
                        (cur_meta <= 155) != (r0_meta <= 155)))
                {
                    h.profile_mask_changed[fi] = true;
                }
            }
            try h.recordRoundUses(scratch, n_fns, work.?);
            try h.recordRoundSccEntries(scratch, n_fns, work.?, order.ids, order.root_of);
        } else if (h.mode == .replay and h.ext_uses.len != 0) {
            // Before mutating any function, check if any post-`each`/post-`devirt` direct `.call` in `Cone(Dirty)`
            // targets a `Clean_outside` function with `outside_needs_cone`. Collect ALL such targets at once
            // so `tryReplay` can widen `Cone(Dirty)` cleanly in a single retry.
            if (restrict) |r| {
                if (h.outside_needs_cone.len != 0) {
                    var found_missing = false;
                    for (order.ids) |cid| {
                        const f = &module.functions.items[cid];
                        const caller_is_clean = cid < h.is_dirty.len and !h.is_dirty[cid];
                        var e_iter = ssa.remap.Edges{ .ops = f.insts.items(.op) };
                        while (e_iter.next(false)) |site| {
                            const tgt = f.insts.items(.aux)[site];
                            const need = if (caller_is_clean)
                                (tgt < h.outside_must_follow.len and h.outside_must_follow[tgt])
                            else
                                (tgt < h.outside_needs_cone.len and h.outside_needs_cone[tgt]);
                            if (tgt < n_fns and (tgt >= r.len or !r[tgt]) and need) {
                                var dup = false;
                                for (h.missing_cone_targets.items) |prev| {
                                    if (prev == tgt) {
                                        dup = true;
                                        break;
                                    }
                                }
                                if (!dup) try h.missing_cone_targets.append(h.a, tgt);
                                if (!found_missing) {
                                    found_missing = true;
                                    h.abort_id = cid;
                                    h.abort_target = tgt;
                                }
                            }
                        }
                    }
                    if (found_missing) {
                        h.aborted = true;
                        h.abort_reason = 2;
                        return 0;
                    }
                }
            }
            // Verify exact round-0 specialization ordering across all Build-1 clone creators,
            // redirected callers, and blocked specialization sites before mutating any function.
            if (specialize and h.replay_clones.len != 0) {
                if (!try verifyReplaySpecOrder(scratch, module.functions.items, any_profile, work, h)) {
                    h.aborted = true;
                    h.abort_reason = 6;
                    return 0;
                }
            }
            for (0..@min(n_fns, h.ext_uses.len)) |id| {
                @constCast(order.uses)[id] +|= h.ext_uses[id];
            }
            // Verify no `Clean_outside` sole caller's `uses == 1` status flipped because of `Cone(Dirty)` in this
            // round.
            for (0..@min(n_fns, @min(h.ext_uses.len, h.b1_was_sole.len))) |id| {
                if (h.ext_uses[id] == 1 and (order.uses[id] == 1) != h.b1_was_sole[id]) {
                    h.aborted = true;
                    h.abort_reason = 1;
                    h.abort_id = @intCast(id);
                    h.abort_target = order.uses[id];
                    return 0;
                }
            }
        }
    }
    var budget = @max(4 * 4096, order.size * choices.limits.program / 100);
    if (hook) |h| {
        if (h.mode == .record and specialize) {
            h.round0_budget = budget;
        } else if (h.mode == .replay and specialize) {
            var exact_size: u64 = h.clean_outside_r0_insts;
            for (module.functions.items, 0..) |*f, fi| {
                if (h.in_cone) |cone| {
                    if (fi < cone.len and cone[fi]) exact_size += f.insts.len;
                }
            }
            budget = @max(4 * 4096, @as(usize, @intCast(exact_size)) * choices.limits.program / 100);
            h.replay_budget_m2 = budget;
        }
    }
    if (work) |w| budget = w.program_remaining orelse budget;
    if (last_use.len != 0) {
        if (work) |w| {
            for (order.ids, 0..) |i, rank| {
                for (w.edges[i].items) |edge| {
                    if (edge.kind != .fn_ptr and edge.target < n_fns) last_use[edge.target] = rank;
                }
            }
        } else {
            for (order.ids, 0..) |i, rank| {
                const f = &module.functions.items[i];
                var edges = ssa.remap.Edges{ .ops = f.insts.items(.op) };
                while (edges.next(false)) |site| {
                    const target = f.insts.items(.aux)[site];
                    if (target < n_fns) last_use[target] = rank;
                }
            }
        }
    }
    if (work != null) try call_graph.stopCycles(scratch, graphs);
    const recursive = if (work) |w|
        try call_graph.findRecursiveEdgesRestricted(scratch, w.edges, n_fns, restrict)
    else
        try call_graph.findRecursive(scratch, module.functions.items);
    if (hook) |h| {
        if (h.mode == .record and h.ever_recursive.len != 0) {
            for (0..@min(n_fns, h.ever_recursive.len)) |fi| {
                if (recursive.get(fi)) h.ever_recursive[fi] = true;
            }
        } else if (h.mode == .replay and h.barrier_kind.len != 0) {
            const blim = @min(n_fns, h.barrier_kind.len);
            for (0..blim) |fi| {
                const bkind = h.barrier_kind[fi];
                if (bkind == 0) continue;
                const f_cur = &module.functions.items[fi];
                var ok = !f_cur.absent() and
                    f_cur.blocks.items.len != 0 and
                    !recursive.get(fi);
                if (ok and bkind == 1) {
                    const r0_meta = h.barrier_r0_meta_insts[fi];
                    const cur_meta = metas[fi].inst_len;
                    // Growing past 155 cannot enable new speculative devirtualization, but shrinking
                    // from >155 to <=155 could newly enable `devirt` speculation in a `Clean_outside` caller.
                    ok = r0_meta <= 155 or cur_meta > 155;
                } else if (ok and bkind == 2) {
                    const r0_meta = h.barrier_r0_meta_insts[fi];
                    const cur_meta = metas[fi].inst_len;
                    const is_spec_cand = specialize and
                        f_cur.param_count != 0 and
                        f_cur.insts.len <= 128 and
                        f_cur.blocks.items.len >= 2 and
                        f_cur.blocks.items.len <= 16 and
                        !f_cur.attrs.cold;
                    ok = f_cur.attrs.noreturn_ == h.barrier_r0_noreturn[fi] and
                        !eligible.get(fi) and
                        graphs[fi].refused != null and
                        !is_spec_cand and
                        (cur_meta <= 155) == (r0_meta <= 155) and
                        (cur_meta <= tiny_helper_insts) == (r0_meta <= tiny_helper_insts) and
                        silentBody(module, f_cur) == h.barrier_init_silent[fi];
                }
                if (!ok) {
                    h.aborted = true;
                    h.abort_reason = 9;
                    h.abort_id = @intCast(fi);
                    return 0;
                }
            }
        }
    }
    const jobs = try scratch.alloc(usize, if (team != null) n_fns else 0);
    const growth = try scratch.alloc(usize, jobs.len);
    const selections = try scratch.alloc([]const u32, jobs.len);
    const callee_snaps = try scratch.alloc([]const ssa.Function, jobs.len);
    const referenced = try Bitset.init(scratch, if (team != null) n_fns else 0);
    const Sites = struct { caller: u32 = ssa.NONE, count: u16 = 0 };
    const sites = try scratch.alloc(Sites, n_fns);
    @memset(sites, .{});
    var n: usize = 0;
    const b1_rank: []u32 = if (specialize and hook != null and hook.?.mode == .record) blk: {
        const ranks = try scratch.alloc(u32, n_fns);
        @memset(ranks, ssa.NONE);
        for (order.ids, 0..) |oid, r| ranks[oid] = @intCast(r);
        break :blk ranks;
    } else &.{};
    var variants: @import("specialize.zig").Variants = .{ .first = n_fns };
    if (specialize) {
        if (hook) |h| {
            if (h.mode == .replay) {
                for (h.seeded_clones, 0..) |k, j| variants.keys[j] = k;
                variants.count = h.seeded_clones.len;
            }
        }
    }
    // Frozen per-round profile metadata snapshot (matching `metas`) so serial and deferred
    // parallel rewrites always observe identical callee masks.
    const callee_masks: []const u32 = if (any_profile) blk: {
        const masks = try scratch.alloc(u32, n_fns);
        for (module.functions.items, metas, masks) |*f, meta, *dst| {
            dst.* = calleeProfileMask(f, meta.inst_len);
        }
        break :blk masks;
    } else &.{};
    var caller_arena = heap.ArenaAllocator.init(heap.smp_allocator);
    defer caller_arena.deinit();
    for (0..order.ids.len) |rank| {
        const id = order.at(rank);
        if (work) |w| if (!w.active[id]) continue;
        if (eligible.get(id)) continue;
        if (module.functions.items[id].insts.len > tiny_caller_limit) continue;
        // Clone before in-place specialization (`variants.redirect`) or rewriting if an earlier
        // deferred job snapshotted this function's columns as a callee.
        if (specialize and team != null and referenced.get(id)) {
            const cloned = try module.functions.items[id].clone(allocator);
            module.functions.items[id] = cloned;
            referenced.clear(id);
        }
        const insts = module.functions.items[id].insts;
        var stable = true;
        var added: usize = 0;
        var caller_growth: u32 = 0;
        var caller_was_tight = false;
        if (hook) |h| {
            if (h.mode == .record) {
                caller_was_tight = h.budget_tight;
            } else if (h.mode == .replay and
                !h.replay_fsr_applied and
                h.round == h.replay_sensitive_round and
                id == h.replay_tight_start_fn)
            {
                h.replay_fsr_applied = true;
                if (h.replay_fsr_clean_growth > budget) {
                    h.replay_fsr_underflow = true;
                    budget = 0;
                } else {
                    budget -= @intCast(h.replay_fsr_clean_growth);
                }
                if (work) |w| w.program_remaining = budget;
            }
        }
        var available: usize = choices.limits.caller;
        var tiny_available: usize = @min(tiny_caller_budget, choices.limits.caller);
        const total_remaining: usize = if (work) |w| w.remaining[id] else available + tiny_available;
        if (work) |w| {
            available = @min(available, w.remaining[id]);
            tiny_available = @min(tiny_available, w.remaining[id]);
        }
        const initial = available;
        const initial_tiny = tiny_available;
        var selected: ArrayList(u32) = .empty;
        const caller_recursive = recursive.get(id);
        const edges = ssa.remap.Edges{ .ops = insts.items(.op) };
        var count = edges;
        var total_sites: usize = 0;
        while (count.next(false)) |i| {
            total_sites += 1;
            const target = insts.items(.aux)[i];
            if (target >= n_fns) continue;
            const entry = &sites[target];
            if (entry.caller != id) entry.* = .{ .caller = @intCast(id) };
            entry.count +|= 1;
        }
        if (total_sites == 0) continue;
        // Cold callers never receive hot bonuses and already enforce cold-site limits;
        // skip per-block frequency analysis and sorting for them to keep compile work lean.
        const prioritize_sites = any_profile and !module.functions.items[id].attrs.cold;
        var site_cursor: SiteCursor = if (prioritize_sites) blk: {
            _ = caller_arena.reset(.{ .retain_with_limit = @import("../../fast/arena.zig").scratch_kept });
            const prioritized = try collectCallSites(
                caller_arena.allocator(),
                &module.functions.items[id],
                module.functions.items,
                callee_masks,
                total_sites,
            );
            break :blk .{ .prioritized = .{ .items = prioritized } };
        } else .{ .linear = edges };
        while (site_cursor.next()) |site_info| {
            const i: usize = site_info.site;
            const target = insts.items(.aux)[i];
            if (hook) |h| {
                if (h.mode == .replay and restrict != null and target < n_fns) {
                    const target_in_cone = target < restrict.?.len and restrict.?[target];
                    if (!target_in_cone) {
                        const caller_is_clean = id < h.is_dirty.len and !h.is_dirty[id];
                        if (caller_is_clean) {
                            if (target < h.outside_must_follow.len and h.outside_must_follow[target]) {
                                h.aborted = true;
                                h.abort_reason = 2;
                                h.abort_id = @intCast(id);
                                h.abort_target = target;
                                return 0;
                            }
                            continue;
                        }
                        if (target < h.outside_needs_cone.len and h.outside_needs_cone[target]) {
                            h.aborted = true;
                            h.abort_reason = 2;
                            h.abort_id = @intCast(id);
                            h.abort_target = target;
                            return 0;
                        }
                    }
                }
            }
            if (refusal(id, module.functions.items, i, eligible, graphs)) |why| {
                if (hook) |h| {
                    if (h.mode == .record and why == .budget and target < n_fns) {
                        try h.noteInlinedEdge(@intCast(id), @intCast(target));
                    }
                }
                if (choices.left) |left| {
                    if (target < n_fns) {
                        try left.append(heap.smp_allocator, .{
                            .caller = @intCast(id),
                            .callee = target,
                            .why = why,
                            .cost = @intCast(module.functions.items[target].insts.len),
                            .limit = 0,
                        });
                    }
                }
                if (Trace.get(module, id)) |t| {
                    if (target < n_fns) {
                        const f = &module.functions.items[target];
                        try t.refuse(
                            target,
                            @tagName(why),
                            f.insts.len,
                            bodyLimit(f.attrs.inlining, any_profile and f.profile_count > 0),
                        );
                    }
                }
                if (why == .never) {
                    if (Trace.get(module, target)) |t| {
                        const f = &module.functions.items[target];
                        var plain: Graph = .{};
                        const other = scan(f, target, module.functions.items, &plain, .auto, any_profile);
                        const normal_room = normal_caller_limit -| (insts.len + added);
                        const tiny_room = tiny_caller_limit -| (insts.len + added);
                        const spent = (initial - available) + (initial_tiny - tiny_available);
                        assert(spent <= total_remaining);
                        const cap = total_remaining - spent;
                        const would_be_tiny = other == null and isTinyBody(
                            f,
                            f.insts.len <= tiny_helper_insts and straight(f, tiny_helper_insts),
                            plain,
                            module.functions.items,
                        );
                        const c: Call = .{
                            .caller = &module.functions.items[id],
                            .callee = f,
                            .site = i,
                            .uses = order.uses[target],
                            .limit = choices.limits.graph,
                            .available = effectiveAvailable(
                                would_be_tiny,
                                f.insts.len <= normal_room,
                                @min(available, cap),
                                @min(tiny_available, cap),
                            ),
                            .program = budget,
                            .raw = f.insts.len,
                            .room = if (would_be_tiny) tiny_room else normal_room,
                            .tiny = would_be_tiny,
                            .caller_recursive = caller_recursive,
                            .return_exit = caller_recursive and isReturnExit(&module.functions.items[id], i),
                            .any_profile = any_profile,
                            .site_freq = site_info.freq,
                            .site_cold = site_info.cold,
                        };
                        countOrder(t, c, other, false);
                    }
                }
                if (specialize and id != target and target < n_fns) {
                    if (hook) |h| {
                        if (h.mode == .replay) {
                            const is_dirty_caller = id < h.is_dirty.len and h.is_dirty[id];
                            const slots_already_full = id < h.dirty_can_skip_spec.len and h.dirty_can_skip_spec[id];
                            if (is_dirty_caller and !slots_already_full) {
                                if (@import("specialize.zig").Variants.qualifies(module, id, i, target)) {
                                    h.aborted = true;
                                    h.abort_reason = 3;
                                    h.abort_id = @intCast(id);
                                    h.abort_target = target;
                                    return 0;
                                }
                            } else {
                                switch (variants.redirectSeeded(module, id, i, target)) {
                                    .none => {},
                                    .would_create => {
                                        h.aborted = true;
                                        h.abort_reason = 4;
                                        h.abort_id = @intCast(id);
                                        h.abort_target = target;
                                        return 0;
                                    },
                                    .matched => {
                                        const clone_slot = insts.items(.aux)[i] - @as(u32, @intCast(variants.first));
                                        if (h.materialized_clones[clone_slot] == null) {
                                            h.materialized_clones[clone_slot] =
                                                try @import("specialize.zig").Variants.instantiate(
                                                    allocator,
                                                    &module.functions.items[target],
                                                    &variants.keys[clone_slot],
                                                );
                                        }
                                        if (modified) |mask| mask[id] = true;
                                        if (work) |w| w.edges_ready[id] = false;
                                    },
                                }
                            }
                            continue;
                        }
                    }
                    switch (try variants.redirect(allocator, module, id, i, target)) {
                        .none => {},
                        .blocked => |blocker| {
                            if (hook) |h| {
                                if (h.mode == .record) {
                                    const tbc = target < b1_rank.len and id < b1_rank.len and
                                        b1_rank[target] < b1_rank[id];
                                    try h.noteBlockedSpec(@intCast(id), target, blocker, tbc);
                                }
                            }
                        },
                        .redirected => |res| {
                            if (hook) |h| {
                                if (h.mode == .record) {
                                    const tbc = target < b1_rank.len and id < b1_rank.len and
                                        b1_rank[target] < b1_rank[id];
                                    if (res.created) {
                                        h.clones[res.clone_idx] = .{
                                            .creator = @intCast(id),
                                            .key = variants.keys[res.clone_idx],
                                            .target_before_creator = tbc,
                                        };
                                        h.clone_count = @intCast(variants.count);
                                    }
                                    try h.redirects.append(h.a, .{
                                        .caller = @intCast(id),
                                        .clone_idx = res.clone_idx,
                                        .target_before_caller = tbc,
                                    });
                                }
                            }
                            if (modified) |mask| mask[id] = true;
                            if (work) |w| w.edges_ready[id] = false;
                        },
                    }
                }
                continue;
            }
            // A returned pair is copied by words at each return.
            const callee = &module.functions.items[target];
            var copies: usize = 0;
            if (!eligible.get(target)) {
                const g = graphs[target];
                copies = @as(usize, g.returns) * @as(usize, g.pair_words) * 2;
            }
            if (module.functions.items[id].unwinds(i)) copies += landing.growth(callee);
            const raw = copies + callee.insts.len - @as(
                usize,
                if (eligible.get(target)) 2 else 0,
            );
            const normal_room = normal_caller_limit -| (insts.len + added);
            const tiny_room = tiny_caller_limit -| (insts.len + added);
            const spent = (initial - available) + (initial_tiny - tiny_available);
            assert(spent <= total_remaining);
            const cap = total_remaining - spent;
            const normal_cap = @min(available, cap);
            const tiny_cap = @min(tiny_available, cap);
            const tiny = isTinyHelper(callee, eligible.get(target), graphs[target], module.functions.items);
            const call: Call = .{
                .caller = &module.functions.items[id],
                .callee = callee,
                .site = i,
                .uses = order.uses[target],
                .sites = sites[target].count,
                .limit = if (eligible.get(target)) max_insts else choices.limits.graph,
                .available = effectiveAvailable(tiny, raw <= normal_room, normal_cap, tiny_cap),
                .program = budget,
                .raw = raw,
                .room = if (tiny) tiny_room else normal_room,
                .tiny = tiny,
                .caller_recursive = caller_recursive,
                .return_exit = caller_recursive and isReturnExit(&module.functions.items[id], i),
                .any_profile = any_profile,
                .site_freq = site_info.freq,
                .site_cold = site_info.cold,
            };
            if (hook) |h| {
                if (h.mode == .replay and
                    id < h.is_dirty.len and !h.is_dirty[id] and
                    target < h.b1_was_sole.len and
                    (call.uses == 1) != h.b1_was_sole[target])
                {
                    h.aborted = true;
                    h.abort_reason = 5;
                    h.abort_id = @intCast(id);
                    h.abort_target = target;
                    return 0;
                }
            }
            var decision = why_inlined(call);
            if (choices.call(id, target)) |yes| {
                decision.refused = if (!yes) .never else if (decision.refused == .budget) .budget else null;
            }
            if (hook) |h| {
                h.max_site_growth = @max(h.max_site_growth, decision.growth);
                if (h.mode == .record) {
                    if (decision.refused == null or decision.refused == .budget) {
                        try h.noteInlinedEdge(@intCast(id), @intCast(target));
                    }
                    if (decision.refused == null and decision.growth != 0) {
                        const headroom: u64 = call.program - decision.growth;
                        if (h.budget_tight or headroom < InlineHook.budget_margin) {
                            h.budget_tight = true;
                            caller_was_tight = true;
                            try h.noteSensitive(@intCast(id));
                        } else {
                            if (headroom < h.min_safe_headroom) h.min_safe_headroom = headroom;
                            const r_slot: usize = @min(h.round, h.round_min_headroom.len - 1);
                            if (headroom < h.round_min_headroom[r_slot]) h.round_min_headroom[r_slot] = headroom;
                        }
                    } else if (decision.refused == .budget and decision.growth > call.program) {
                        h.budget_refused = true;
                        const shortfall: u64 = decision.growth - call.program;
                        if (h.budget_tight or shortfall < InlineHook.budget_margin) {
                            h.budget_tight = true;
                            caller_was_tight = true;
                            try h.noteSensitive(@intCast(id));
                        } else if (shortfall < h.min_safe_shortfall) {
                            h.min_safe_shortfall = shortfall;
                        }
                    }
                } else {
                    const is_sens_caller = id < h.replay_sensitive_mask.len and h.replay_sensitive_mask[id];
                    const budget_touching = decision.growth != 0 and
                        (decision.refused == null or (decision.refused == .budget and decision.growth > call.program));
                    if (budget_touching and h.round >= h.replay_sensitive_round and !is_sens_caller) {
                        h.replay_nonsens_in_tail = true;
                    }
                    if (decision.refused == .budget and decision.growth > call.program) {
                        h.budget_refused = true;
                        if (h.round < h.replay_sensitive_round) {
                            h.replay_refused_pre = true;
                        } else if (id < h.is_dirty.len and h.is_dirty[id] and h.replay_round_start_budget != 0) {
                            const safe_after = id < h.replay_dirty_after_clean_spenders.len and
                                h.replay_dirty_after_clean_spenders[id];
                            if (!safe_after) {
                                h.replay_dirty_refused_tail = true;
                                h.replay_dirty_refused_round = h.round;
                                h.replay_dirty_refused_id = @intCast(id);
                            }
                        }
                    } else if (decision.refused == null and
                        decision.growth != 0 and
                        h.round < h.replay_sensitive_round)
                    {
                        const headroom: u64 = call.program - decision.growth;
                        if (headroom < h.replay_min_headroom_pre) h.replay_min_headroom_pre = headroom;
                        const r_slot: usize = @min(h.round, h.replay_round_min_headroom.len - 1);
                        if (headroom < h.replay_round_min_headroom[r_slot]) {
                            h.replay_round_min_headroom[r_slot] = headroom;
                        }
                    }
                }
            }
            if (call.callee.attrs.inlining == .always) {
                if (Trace.get(module, target)) |t| countOrder(t, call, null, decision.refused == null);
            }
            if (decision.refused) |why| {
                if (choices.left) |left| {
                    try left.append(heap.smp_allocator, .{
                        .caller = @intCast(id),
                        .callee = target,
                        .why = why,
                        .cost = @intCast(decision.cost),
                        .limit = @intCast(@min(decision.limit, math.maxInt(u32))),
                    });
                }
                if (Trace.get(module, id)) |t| try t.refuse(target, @tagName(why), decision.cost, decision.limit);
                continue;
            }
            // Trap-block and noreturn calls are omitted from `call_count`, so scan selected graphs for any direct call.
            if (!eligible.get(target) and
                (graphs[target].call_count != 0 or mem.findScalar(ssa.Op, callee.insts.items(.op), .call) != null))
            {
                stable = false;
            }
            const charge = @max(1, decision.cost + decision.trap_cost);
            assert(charge <= cap);
            if (raw <= normal_room and charge <= normal_cap) {
                available -= charge;
            } else {
                assert(tiny);
                assert(charge <= tiny_cap);
                tiny_available -= charge;
            }
            budget -= decision.growth;
            caller_growth +|= @intCast(@min(decision.growth, math.maxInt(u32)));
            if (hook) |h| h.total_growth_spent += decision.growth;
            added += raw;
            assert(insts.len + added <= tiny_caller_limit);
            try selected.append(scratch, @intCast(i));
        }
        if (caller_growth != 0) {
            if (hook) |h| {
                if (h.mode == .record) {
                    try h.round_growth.append(h.a, .{
                        .round = h.round,
                        .fn_id = @intCast(id),
                        .growth = caller_growth,
                        .tight = caller_was_tight,
                    });
                } else {
                    const r_idx: usize = h.round;
                    if (h.replay_round_growth.items.len <= r_idx) {
                        const old_len = h.replay_round_growth.items.len;
                        try h.replay_round_growth.resize(h.a, r_idx + 1);
                        @memset(h.replay_round_growth.items[old_len..], 0);
                        try h.replay_dirty_round_growth.resize(h.a, r_idx + 1);
                        @memset(h.replay_dirty_round_growth.items[old_len..], 0);
                    }
                    h.replay_round_growth.items[r_idx] += caller_growth;
                    if (id < h.is_dirty.len and h.is_dirty[id]) {
                        h.replay_dirty_round_growth.items[r_idx] += caller_growth;
                        if (h.round >= h.replay_sensitive_round) {
                            try h.replay_dirty_tail_spends.append(h.a, .{
                                .round = h.round,
                                .fn_id = @intCast(id),
                                .growth = caller_growth,
                            });
                        }
                        if (h.round >= h.replay_sensitive_round and h.replay_round_start_budget != 0) {
                            const safe_after = id < h.replay_dirty_after_clean_spenders.len and
                                h.replay_dirty_after_clean_spenders[id];
                            const safe_before_tight = h.round == h.replay_sensitive_round and
                                id < h.replay_dirty_before_tight.len and
                                h.replay_dirty_before_tight[id];
                            const exact_same_root = id < h.replay_b1_dirty_tail_growth.len and
                                h.replay_b1_dirty_tail_growth[id] == caller_growth;
                            if (safe_before_tight) {
                                h.replay_dirty_before_tight_growth += caller_growth;
                            } else if (!safe_after and !exact_same_root) {
                                h.replay_dirty_spent_unsafe_tail = true;
                                h.replay_dirty_spent_round = h.round;
                                h.replay_dirty_spent_id = @intCast(id);
                                h.replay_dirty_spent_growth = caller_growth;
                            }
                        }
                    }
                }
            }
        }
        // Appending variants may relocate Function records, but never their SSA columns.
        const caller = &module.functions.items[id];
        if (selected.items.len == 0) continue;
        if (prioritize_sites and selected.items.len > 1) {
            mem.sortUnstable(u32, selected.items, {}, std.sort.asc(u32));
        }
        if (selected.items.len > 1) {
            for (selected.items[1..], selected.items[0 .. selected.items.len - 1]) |cur, prev| {
                assert(cur > prev);
            }
        }
        if (work) |w| {
            const spent = (initial - available) + (initial_tiny - tiny_available);
            assert(spent <= w.remaining[id]);
            w.remaining[id] -= @intCast(spent);
            w.program_remaining = budget;
        }
        // Only defer callers that cannot themselves be read by a later
        // inline or specialization. Snapshot selected callees' headers so a later
        // serial rewrite of a referenced callee clones (.borrowed) instead of mutating
        // columns read by parallel workers.
        if (team != null and
            (stable or module.traces == null) and
            graphs[id].refused != null and
            (!specialize or last_use[id] <= rank or caller.blocks.items.len > 16))
        {
            const snaps = try scratch.alloc(ssa.Function, selected.items.len);
            for (selected.items, snaps) |site, *dst| {
                const target = insts.items(.aux)[site];
                dst.* = module.functions.items[target];
                referenced.set(target);
            }
            jobs[n] = id;
            growth[id] = added;
            selections[id] = selected.items;
            callee_snaps[id] = snaps;
            n += 1;
        } else {
            const own: Ownership = if (team != null and referenced.get(id)) .borrowed else .owned;
            try rewrite(allocator, scratch, module, id, added, eligible, graphs, selected.items, null, own);
            // Another caller must not read what is known of the body before.
            graphs[id].refused = .budget;
        }
        total += @intCast(selected.items.len);
        if (modified) |mask| mask[id] = true;
        if (work) |w| w.edges_ready[id] = false;
    }
    if (n != 0) {
        const errors = try scratch.alloc(?anyerror, team.?.threadCount());
        @memset(errors, null);
        var batch = Batch{
            .output = .{ .child = allocator },
            .module = module,
            .growth = growth,
            .selections = selections,
            .callee_snaps = callee_snaps,
            .eligible = eligible,
            .graphs = graphs,
            .errors = errors,
        };
        try ssa.jobs.each(team, module, jobs[0..n], &batch, Batch.run);
        for (errors) |failure| if (failure) |err| return err;
    }
    if (hook) |h| {
        if (h.mode == .record and specialize and h.spec_candidate.len != 0) {
            for (module.functions.items[0..@min(n_fns, h.spec_candidate.len)], 0..) |*f, fi| {
                if (f.param_count != 0 and
                    f.insts.len <= 128 and
                    f.blocks.items.len >= 2 and
                    f.blocks.items.len <= 16 and
                    !f.attrs.cold)
                {
                    h.spec_candidate[fi] = true;
                }
            }
            for (h.clones[0..h.clone_count]) |cl| {
                if (cl.key.target < h.spec_candidate.len) h.spec_candidate[cl.key.target] = true;
            }
        } else if (h.mode == .replay and h.barrier_kind.len != 0) {
            const blim = @min(n_fns, h.barrier_kind.len);
            for (0..blim) |fi| {
                const bkind = h.barrier_kind[fi];
                if (bkind == 0) continue;
                const f_cur = &module.functions.items[fi];
                var ok = !f_cur.absent() and f_cur.blocks.items.len != 0;
                if (ok and bkind == 1) {
                    const r0_meta = h.barrier_r0_meta_insts[fi];
                    ok = r0_meta <= 155 or f_cur.insts.len > 155;
                } else if (ok and bkind == 2) {
                    const r0_meta = h.barrier_r0_meta_insts[fi];
                    const is_spec_cand = specialize and
                        f_cur.param_count != 0 and
                        f_cur.insts.len <= 128 and
                        f_cur.blocks.items.len >= 2 and
                        f_cur.blocks.items.len <= 16 and
                        !f_cur.attrs.cold;
                    ok = f_cur.attrs.noreturn_ == h.barrier_r0_noreturn[fi] and
                        !is_spec_cand and
                        (f_cur.insts.len <= 155) == (r0_meta <= 155) and
                        (f_cur.insts.len <= tiny_helper_insts) == (r0_meta <= tiny_helper_insts) and
                        silentBody(module, f_cur) == h.barrier_init_silent[fi];
                }
                if (!ok) {
                    h.aborted = true;
                    h.abort_reason = 10;
                    h.abort_id = @intCast(fi);
                    return 0;
                }
            }
        }
    }
    return total;
}

const Ownership = enum { owned, borrowed };
const pool = @import("../../fast/work_pool.zig");
const driver = @import("driver.zig");
const Batch = struct {
    output: ssa.jobs.Output,
    module: *Module,
    growth: []const usize,
    selections: []const []const u32,
    callee_snaps: []const []const ssa.Function,
    eligible: Bitset,
    graphs: []const Graph,
    errors: []?anyerror,

    fn run(self: *Batch, id: usize, lane: usize, core: *ssa.jobs.Scratch) void {
        rewrite(
            self.output.lane(lane),
            core.allocator(),
            self.module,
            id,
            self.growth[id],
            self.eligible,
            self.graphs,
            self.selections[id],
            self.callee_snaps[id],
            .owned,
        ) catch |err| {
            self.errors[lane] = err;
        };
    }
};

const Plan = @import("rewrite.zig");
const landing = @import("landing.zig");

// A call borrows its arguments only until it returns. Give its copies
// a fresh scope and translate nested scopes into a disjoint range.
const Scope = struct {
    id: u32,
    last: *u32,

    fn argument(s: Scope, plan: *Plan, f: *const ssa.Function, ci: usize, arg: ValueId) !ValueId {
        var proof = f.borrow(@intCast(ci)) orelse return arg;
        if (s.id == NONE) return arg;
        // The place may hold a value of the caller's by now.
        proof.made = false;
        // The next input of the caller is not the length.
        if (proof.counted) {
            proof.counted = false;
            proof.bytes = 0;
        }
        return plan.emit(.{
            .op = .copy,
            .ty = f.insts.items(.ty)[ci],
            .lhs = arg,
            .rhs = @bitCast(proof),
            .aux = s.id,
        });
    }

    fn nested(s: Scope, clone: *Inst) void {
        if (clone.op != .copy or ssa.Borrow.decode(clone.*) == null) return;
        clone.aux +|= s.id;
        s.last.* = @max(s.last.*, clone.aux);
        if (clone.aux == NONE) clone.rhs = NONE;
    }
};

/// Caller operands keep their original IDs, even across forward references.
/// The plan resolves chains of replaced calls when publishing the new order.
fn stageLeaf(plan: *Plan, f: *const ssa.Function, args: []const ValueId, local: []ValueId, scope: Scope) !ValueId {
    var b: BlockId = 0;
    while (true) {
        const cb = f.blocks.items[b];
        for (cb.inst_start + 1..cb.inst_end - 1) |ci| {
            var clone = f.insts.get(ci);
            if (clone.op == .param) {
                local[ci] = try scope.argument(plan, f, ci, args[clone.aux + @intFromBool(f.ret_type.isPair())]);
            } else if (f.ret_type.isPair() and clone.op == .stack_alloc) {
                local[ci] = args[0];
            } else {
                operands(&clone, local);
                scope.nested(&clone);
                local[ci] = try plan.emit(clone);
            }
        }
        const term = f.insts.get(cb.inst_end - 1);
        if (term.op == .ret) return if (term.lhs == NONE) NONE else local[term.lhs];
        b = term.aux;
    }
}

/// `within`: `f` is a body from `landing.within`, and its last block goes on in this block of the caller.
fn stageGraph(
    plan: *Plan,
    tables: *ssa.Function,
    f: *const ssa.Function,
    args: []const ValueId,
    local: []ValueId,
    base: BlockId,
    result_type: ssa.IrType,
    pair_words: u8,
    scope: Scope,
    within: ?BlockId,
) !ValueId {
    // Assign virtual IDs before cloning non-topological blocks and phis.
    const cont = base + @as(BlockId, @intCast(f.blocks.items.len));
    const param_off: usize = @intFromBool(pair_words != 0);
    for (local[1..], 1..) |*v, k| {
        if (f.insts.items(.op)[k] == .param) {
            v.* = try scope.argument(plan, f, k, args[f.insts.items(.aux)[k] + param_off]);
        }
    }
    var next: ValueId = @intCast(plan.base + plan.code.items.len);
    for (local[1..], 1..) |*v, k| {
        const op = f.insts.items(.op)[k];
        if (op == .param) continue;
        if (pair_words != 0 and op == .ret) next += @as(ValueId, pair_words) * 2;
        v.* = next;
        next += 1;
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
                            _ = try plan.emit(.{
                                .op = .store64,
                                .ty = .void,
                                .lhs = args[0],
                                .rhs = word,
                                .aux = off,
                            });
                        }
                    } else if (clone.lhs != NONE) {
                        returns[n] = .{ .block = base + @as(u32, @intCast(k)), .value = local[clone.lhs] };
                        n += 1;
                    }
                    clone = .{ .op = .jump, .ty = .void, .aux = cont };
                },
                .trap => if (within) |pad| if (ci + 1 == f.insts.len) {
                    clone = .{ .op = .jump, .ty = .void, .aux = pad };
                },
                else => try relocate(plan.a, tables, f, ci, &clone, local, .{ .base = base }),
            }
            scope.nested(&clone);
            const value = try plan.emit(clone);
            assert(value == local[ci]);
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

fn exactArgs(caller: *const ssa.Function, site: usize, f: *const ssa.Function) bool {
    const args = caller.callArgsOf(site);
    if (args.len != f.param_count or caller.insts.items(.ty)[site] != f.ret_type) return false;
    for (args, 0..) |arg, i| if (caller.insts.items(.ty)[arg] != f.param_types[i]) return false;
    return true;
}

// The trace snapshot owns the old call sites. Read the same final IDs as
// other rewrite clients, including forwarded results and empty substitutions.
fn tracePlan(t: *Trace, module: *const Module, plan: *const Plan, eligible: Bitset, map: []const ValueId) !void {
    const caller = t.states.getLast().f;
    assert(caller.insts.len == plan.base);
    assert(map.len == plan.base);
    for (plan.edits.items, 0..) |edit, removed| {
        // The exception of a pad.
        if (caller.insts.items(.op)[edit.at] != .call) continue;
        const target = caller.insts.items(.aux)[edit.at];
        const f = &module.functions.items[target];
        // One slot removed per preceding site, including empty substitutions.
        const start = edit.at - removed + (edit.first - plan.base);
        const end = start + (edit.end - edit.first);
        try t.insert(
            module,
            target,
            edit.at,
            f,
            start,
            end,
            map[edit.at],
            eligible.get(target) and !f.ret_type.isPair() and !borrows(f) and exactArgs(&caller, edit.at, f),
        );
    }
}

// A borrowed input becomes a copy with a scope of its own, so the inserted
// code is no longer the callee's body line by line.
fn borrows(f: *const ssa.Function) bool {
    for (f.insts.items(.op), 0..) |op, i| if (op == .param and f.borrow(@intCast(i)) != null) return true;
    return false;
}

/// Puts `body` in the place of the calls at `sites`, which go up, and whose arguments are those of `body`. None has a
/// pad.
pub fn splice(
    allocator: Allocator,
    scratch: Allocator,
    f: *ssa.Function,
    body: ssa.Function,
    sites: []const u16,
) !void {
    var both = [_]ssa.Function{ f.*, body };
    var pair: Module = .{};
    pair.functions.items = &both;
    const wide = try scratch.alloc(u32, sites.len);
    for (sites, wide) |i, *dst| {
        assert(!f.unwinds(i));
        f.insts.items(.op)[i] = .call;
        f.insts.items(.aux)[i] = 1;
        dst.* = i;
    }
    const none = try Bitset.init(scratch, both.len);
    const graphs = try scratch.alloc(Graph, both.len);
    @memset(graphs, .{});
    try rewrite(allocator, scratch, &pair, 0, body.insts.len * sites.len, none, graphs, wide, null, .owned);
    f.* = both[0];
}

fn rewrite(
    allocator: Allocator,
    scratch: Allocator,
    module: *Module,
    id: usize,
    added: usize,
    eligible: Bitset,
    graphs: []const Graph,
    selected: ?[]const u32,
    callee_snaps: ?[]const ssa.Function,
    ownership: Ownership,
) !void {
    const caller = &module.functions.items[id];
    var plan = Plan{ .a = scratch, .base = caller.insts.len };
    try plan.code.ensureTotalCapacity(scratch, added);
    var tables = caller.emptyBody();
    var kept: ArrayList(struct { site: u32, start: u32 }) = .empty;
    var local: ArrayList(ValueId) = .empty;
    // The calls with a landing pad, which only a jump from the new body reaches now.
    var joined: ArrayList(struct { site: u32, pad: BlockId, jump: u32 }) = .empty;
    const starts = try scratch.alloc(BlockId, caller.blocks.items.len);
    const ends = try scratch.alloc(BlockId, starts.len);
    var splits: u32 = 0;
    var cursor: usize = 0;
    var last_scope: u32 = 0;
    for (caller.insts.items(.op), 0..) |op, i| {
        if (op == .copy and ssa.Borrow.decode(caller.insts.get(i)) != null)
            last_scope = @max(last_scope, caller.insts.items(.aux)[i]);
    }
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
            const take = if (selected) |sites|
                cursor < sites.len and sites[cursor] == i
            else
                op == .call and refusal(id, module.functions.items, i, eligible, graphs) == null;
            if (!take) {
                try kept.append(scratch, .{ .site = @intCast(i), .start = @intCast(tables.call_args.items.len) });
                try tables.call_args.appendSlice(scratch, args);
                continue;
            }
            cursor += 1;
            const target = caller.insts.items(.aux)[i];
            const f = if (callee_snaps) |snaps| &snaps[cursor - 1] else &module.functions.items[target];
            const pad: ?BlockId = if (caller.unwinds(i)) caller.insts.items(.rhs)[i + 1] else null;
            const body: ssa.Function = if (pad) |p|
                try landing.within(
                    scratch,
                    f,
                    @fromBackingInt(caller.insts.items(.aux)[caller.blocks.items[p].inst_start + 1]),
                )
            else
                f.*;
            try local.resize(scratch, body.insts.len);
            last_scope +|= 1;
            const scope = Scope{ .id = last_scope, .last = &last_scope };
            const first = plan.code.items.len;
            const value = if (eligible.get(target))
                try stageLeaf(&plan, f, args, local.items, scope)
            else graph: {
                if (splits == 0) try tables.phi_incomings.appendSlice(scratch, caller.phi_incomings.items);
                const base = block + splits;
                splits += @intCast(body.blocks.items.len);
                break :graph try stageGraph(
                    &plan,
                    &tables,
                    &body,
                    args,
                    local.items,
                    base,
                    caller.insts.items(.ty)[i],
                    graphs[target].pair_words,
                    scope,
                    pad,
                );
            };
            @import("cfg.zig").heapOrigin(module, f.system_heap, plan.code.items[first..]);
            try plan.replace(@intCast(i), value);
            if (pad) |p| {
                const exception = local.items[body.blocks.items[body.blocks.items.len - 1].inst_start + 1];
                try plan.replace(caller.blocks.items[p].inst_start + 1, exception);
                try joined.append(scratch, .{
                    .site = @intCast(i),
                    .pad = p,
                    .jump = local.items[body.insts.len - 1] - @as(ValueId, @intCast(plan.base)),
                });
            }
        }
        ends[bi] = block + splits;
    }

    // A pad may stand after calls whose blocks were not counted then.
    for (joined.items) |j| plan.code.items[j.jump].aux = starts[j.pad];

    // Finish all allocations before changing any owned column or side table.
    if (ownership == .borrowed) caller.* = try caller.clone(allocator);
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
        for (joined.items) |j| {
            caller.insts.set(j.site + 1, .{ .op = .jump, .ty = .void, .aux = caller.insts.items(.aux)[j.site + 1] });
        }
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

pub fn rebuildBlocks(allocator: Allocator, caller: *ssa.Function) !void {
    caller.blocks.clearRetainingCapacity();
    for (caller.insts.items(.op), 0..) |op, i| {
        if (op != .block) continue;
        const start: u32 = @intCast(i);
        if (i != 0) caller.blocks.items[caller.blocks.items.len - 1].inst_end = start;
        caller.blocks.appendAssumeCapacity(.{ .inst_start = start, .inst_end = @intCast(caller.insts.len) });
    }
    try @import("cfg.zig").rebuildPreds(allocator, caller);
}

const operands = ssa.remap.operands;
const choices = @import("choices.zig");
const Graph = call_graph.Graph;

const Inlining = @FieldType(ssa.Attributes, "inlining");

pub const Call = struct {
    caller: *const ssa.Function,
    site: usize,
    callee: *const ssa.Function,
    uses: u32,
    /// Direct calls to this body in this caller in the current round.
    sites: u16 = 1,
    limit: usize,
    /// What this caller may still take in.
    available: usize,
    /// What the whole program may still grow by.
    program: usize,
    room: usize,
    raw: usize,
    /// Whether the callee qualifies as a tiny loop-free helper.
    tiny: bool = false,
    /// Whether the caller can recurse into itself (directly or via a call-graph cycle).
    caller_recursive: bool = false,
    /// Whether this call immediately exits the caller by returning.
    return_exit: bool = false,
    /// Whether the module carries PGO profile samples (`any_profile`).
    any_profile: bool = false,
    /// Estimated call-site block execution weight (`ssa.frequency.once` = entry; `0` = uncomputed).
    site_freq: u32 = 0,
    /// Whether the call-site block is classified cold by `ssa.frequency`.
    site_cold: bool = false,

    /// What the program grows by when `cost` instructions take the place of this call. The arguments, the branch and
    /// the return go away, and the only call to a body takes the body with it.
    fn growth(c: Call, cost: usize) usize {
        if (c.uses == 1) return 0;
        return cost -| (c.caller.callArgsOf(c.site).len + 2);
    }
};

pub const Decision = struct {
    refused: ?call_graph.Refusal = null,
    cost: usize,
    trap_cost: usize = 0,
    stack_bytes: usize = 0,
    growth: usize = 0,
    raw: usize,
    room: usize,
    limit: usize,
    folded: usize = 0,
    checks: usize = 0,
    direct: usize = 0,
    uses: u32,
    available: usize,
    caller_samples: u64,
    callee_samples: u64,
};

/// Total non-small, non-pair-result `stack_alloc` bytes in `f` (fallback when `estimate` skips oversized bodies).
fn stackBytes(f: *const ssa.Function) usize {
    const result = if (f.ret_type.isPair()) resultSlot(f) else NONE;
    var total: usize = 0;
    for (f.insts.items(.op), f.insts.items(.lhs), 0..) |op, lhs, i| {
        if (op == .stack_alloc and i != result and lhs > recursive_stack_small_slot_bytes) total +|= lhs;
    }
    return total;
}

/// Whether `site` immediately exits `caller` via a return (directly, or through at most two
/// trivial return or join blocks on the normal edge).
fn isReturnExit(caller: *const ssa.Function, site: usize) bool {
    const ops = caller.insts.items(.op);
    assert(site < ops.len);
    assert(ops[site] == .call);
    var at = site + 1;
    var skipped: u8 = 0;
    while (skipped < 4 and at < ops.len and (ops[at] == .copy or ops[at] == .const_u64)) : (skipped += 1) at += 1;
    if (at >= ops.len) return false;
    switch (ops[at]) {
        .ret => return true,
        .jump, .unwind => {},
        else => return false,
    }
    var target: BlockId = caller.insts.items(.aux)[at];
    const blocks = caller.blocks.items;
    for (0..2) |_| {
        if (target >= blocks.len) return false;
        const b = blocks[target];
        if (b.inst_end < b.inst_start + 2) return false;
        for (ops[b.inst_start + 1 .. b.inst_end - 1]) |op| {
            if (op != .phi and op != .copy and op != .const_u64) return false;
        }
        const term = caller.insts.get(b.inst_end - 1);
        if (term.op == .ret) return true;
        if (term.op == .jump) {
            target = term.aux;
            continue;
        }
        return false;
    }
    return false;
}

/// Price reachable operations after substitution. A lowered slice length is
/// just another scalar argument. Only count a check when its outcome is known.
fn estimate(c: Call, d: *Decision) void {
    const f = c.callee;
    const est_limit = if (c.any_profile and f.profile_count > 0)
        @min(choices.most, @max(choices.limits.graph, pgo_hot_body_limit))
    else
        choices.limits.graph;
    if (f.insts.len > est_limit or f.blocks.items.len == 0 or f.blocks.items.len > 64) {
        d.stack_bytes = stackBytes(f);
        return;
    }
    const args = c.caller.physicalArgs(c.site);
    // Two words come back in registers. The slot that says so is not there after the call is gone.
    const result = if (f.ret_type.isPair()) resultSlot(f) else NONE;
    var known: [choices.most]?u64 = undefined;
    @memset(known[0..f.insts.len], null);
    var pending: u64 = 1;
    var seen: u64 = 0;
    d.cost = 0;
    d.trap_cost = 0;
    d.stack_bytes = 0;
    while (pending != 0) {
        const index = @ctz(pending);
        seen |= @as(u64, 1) << @intCast(index);
        pending &= pending - 1;
        const block = f.blocks.items[index];
        // A non-entry block ending in `trap` never returns normally: exclude it from hot-path
        // execution cost, but still count its instructions in `trap_cost` for code-growth budgets.
        const is_trap_blk = index != 0 and
            block.inst_end > block.inst_start and
            f.insts.items(.op)[block.inst_end - 1] == .trap;
        for (block.inst_start + 1..block.inst_end) |i| {
            var v = f.insts.get(i);
            if (v.op == .param) {
                if (v.aux < args.len) {
                    const actual = c.caller.insts.get(args[v.aux]);
                    if (actual.op == .const_u64) known[i] = actual.constVal();
                }
                continue;
            }
            if (v.op == .call_indirect) {
                const ptr = f.insts.get(v.aux);
                if (ptr.op == .param and ptr.aux < args.len and c.caller.insts.items(.op)[args[ptr.aux]] == .fn_ptr) {
                    d.direct += 1;
                }
            }
            if (v.op == .const_u64) known[i] = v.constVal();
            if (v.op == .copy) known[i] = known[v.lhs];
            if (v.op.operands() == .pair and
                v.lhs < i and
                v.rhs < i and
                known[v.lhs] != null and
                known[v.rhs] != null and
                f.insts.items(.ty)[v.lhs] == .u64)
            {
                known[i] = ssa.meaning.binary(v.op, known[v.lhs].?, known[v.rhs].?);
                if (known[i] != null) {
                    d.folded += 1;
                    continue;
                }
            }
            if (v.op == .branch and known[v.lhs] != null) {
                d.checks += 1;
                const dest = if (known[v.lhs].? != 0) v.rhs else v.aux;
                pending |= (@as(u64, 1) << @intCast(dest)) & ~seen;
                continue;
            }
            if (v.op == .unwind) {
                // What only a panic runs costs no time.
                pending |= (@as(u64, 1) << @intCast(v.aux)) & ~seen;
                continue;
            }
            for (v.targets()) |target| {
                if (target) |t| {
                    pending |= (@as(u64, 1) << @intCast(t.*)) & ~seen;
                }
            }
            if (i == result or v.op.isStore() and v.lhs == result) continue;
            if (v.op == .stack_alloc and v.lhs > recursive_stack_small_slot_bytes) d.stack_bytes +|= v.lhs;
            if (v.op != .ret and v.op != .jump and v.op != .copy) {
                if (is_trap_blk) d.trap_cost += 1 else d.cost += 1;
            }
        }
    }
}

/// The slot that every return names, if there is one.
fn resultSlot(f: *const ssa.Function) ValueId {
    var slot: ValueId = NONE;
    for (f.blocks.items) |b| {
        const end = f.insts.get(b.inst_end - 1);
        if (end.op != .ret) continue;
        if (slot != NONE and slot != end.lhs) return NONE;
        slot = end.lhs;
    }
    return slot;
}

/// The speed pass calls this after proving the body can be relocated.
pub fn why_inlined(c: Call) Decision {
    return decide(c, c.callee.attrs.inlining);
}

/// Code that seldom runs is there to be small. A helper that is hardly longer than a call of it is smaller in place, as
/// most of it goes away with the slots around the call.
const cold_growth = 4;

const CallSite = struct {
    site: u32,
    freq: u32,
    cold: bool,
    callee_samples: u64,

    fn hotter(_: void, lhs: CallSite, rhs: CallSite) bool {
        if (lhs.cold != rhs.cold) return !lhs.cold;
        const ls = @as(u128, lhs.freq) * @as(u128, @max(@as(u64, 1), lhs.callee_samples));
        const rs = @as(u128, rhs.freq) * @as(u128, @max(@as(u64, 1), rhs.callee_samples));
        return if (ls != rs) ls > rs else lhs.site < rhs.site;
    }
};

const SiteCursor = union(enum) {
    linear: ssa.remap.Edges,
    prioritized: struct { items: []const CallSite, pos: usize = 0 },

    fn next(self: *SiteCursor) ?CallSite {
        switch (self.*) {
            .linear => |*edges| {
                const i = edges.next(false) orelse return null;
                return .{ .site = @intCast(i), .freq = 0, .cold = false, .callee_samples = 0 };
            },
            .prioritized => |*p| {
                if (p.pos >= p.items.len) return null;
                const item = p.items[p.pos];
                p.pos += 1;
                return item;
            },
        }
    }
};

/// Encodes callee rarity and profile heat for `ssa.frequency.profileWithHeat`.
/// Unmeasured or zero-length-span inlinable callees (`profile_count == 0`, `!attrs.cold`,
/// `inlining != .never`) and `profile_cold` tiny/`#[inline]` helpers keep unknown heat so
/// previously inlined helpers do not falsely mark their caller arms cold.
fn calleeProfileMask(f: *const ssa.Function, inst_len: usize) u32 {
    const source_cold = f.attrs.cold and !f.profile_cold;
    const is_tiny_or_hint = f.attrs.inlining != .never and
        (f.attrs.inlining == .hint or inst_len <= tiny_helper_insts);
    const is_rare = f.attrs.noreturn_ or source_cold or (f.attrs.cold and !is_tiny_or_hint);
    if (f.profile_count == 0 and !is_rare and f.attrs.inlining != .never) return 0;
    return ssa.frequency.encodeMaskMeta(true, f.profile_count, is_rare);
}

fn collectCallSites(
    tmp: Allocator,
    caller: *const ssa.Function,
    funcs: []const ssa.Function,
    callee_masks: []const u32,
    site_count: usize,
) ![]CallSite {
    assert(site_count != 0);
    const blocks = caller.blocks.items;
    assert(blocks.len != 0);
    const prof: ?ssa.frequency.Profile = if (blocks.len > 1)
        try ssa.frequency.profileWithHeat(
            tmp,
            caller,
            u32,
            callee_masks,
            ssa.frequency.marked,
            ssa.frequency.maskHeat,
        )
    else
        null;
    const out = try tmp.alloc(CallSite, site_count);
    const ops = caller.insts.items(.op);
    const auxs = caller.insts.items(.aux);
    var edges = ssa.remap.Edges{ .ops = ops };
    var blk_idx: usize = 0;
    var n: usize = 0;
    while (edges.next(false)) |i| {
        while (blk_idx + 1 < blocks.len and i >= blocks[blk_idx].inst_end) blk_idx += 1;
        assert(i >= blocks[blk_idx].inst_start);
        assert(i < blocks[blk_idx].inst_end);
        const target = auxs[i];
        out[n] = .{
            .site = @intCast(i),
            .freq = if (prof) |p| p.often[blk_idx] else ssa.frequency.once,
            .cold = if (prof) |p| p.cold[blk_idx] else false,
            .callee_samples = if (target < funcs.len) funcs[target].profile_count else 0,
        };
        n += 1;
    }
    assert(n == site_count);
    if (out.len > 1) mem.sortUnstable(CallSite, out, {}, CallSite.hotter);
    return out;
}

fn pgoHotLimitBonus(c: Call, callee_hot: bool, site_hot_loop: bool, site_not_cool: bool) usize {
    if (c.caller.attrs.cold) return 0;
    if (callee_hot and site_hot_loop and c.caller.profile_count > 0) return c.limit;
    if (callee_hot and site_not_cool) return c.limit / 2;
    if (site_hot_loop and c.caller.profile_count > 0 and c.callee.profile_count == 0 and !c.callee.attrs.cold) {
        return c.limit / 2;
    }
    return 0;
}

/// The decision if the source asked for `asked`.
fn decide(c: Call, asked: Inlining) Decision {
    const f = c.callee;
    var d = Decision{
        .cost = c.raw,
        .raw = c.raw,
        .room = c.room,
        .limit = c.limit,
        .uses = c.uses,
        .available = c.available,
        .caller_samples = c.caller.profile_count,
        .callee_samples = f.profile_count,
    };
    if (asked == .never) {
        d.refused = .never;
        return d;
    }
    if (c.raw > c.room or c.available == 0) {
        d.refused = .budget;
        return d;
    }
    estimate(c, &d);
    const total_cost = d.cost + d.trap_cost;
    d.growth = c.growth(total_cost);
    const profiled = c.any_profile or d.caller_samples != 0 or d.callee_samples != 0;
    const site_hot_loop = profiled and !c.site_cold and c.site_freq >= pgo_hot_site_freq;
    const site_not_cool = !c.site_cold and (c.site_freq == 0 or c.site_freq >= pgo_warm_site_freq);
    const site_cool = profiled and !c.site_cold and c.site_freq != 0 and c.site_freq < pgo_cool_site_freq;
    const callee_hot = d.callee_samples > 0 and
        (d.callee_samples >= d.caller_samples or
            (profiled and @as(u128, d.callee_samples) * pgo_hot_callee_ratio_den >= d.caller_samples));
    d.limit +|= pgoHotLimitBonus(c, callee_hot, site_hot_loop, site_not_cool);
    if (c.uses == 1) d.limit +|= c.limit / 2;
    const specializes = d.direct != 0 or d.checks != 0 or d.folded != 0;
    if (specializes) d.limit +|= c.limit / 2;
    // Keep room for one small body. Its only call takes the body with it,
    // so even without specialization the program can shrink.
    const small_once = c.uses == 1 and c.raw <= choices.limits.leaf;
    if (c.room -| c.raw < choices.limits.leaf and
        !small_once and
        asked == .auto and
        d.callee_samples == 0 and
        !specializes)
        d.limit = @min(d.limit, native_size);
    // Large multi-block exit helpers in recursive callers inflate frame register pressure
    // and code footprint across every recursive activation.
    if (c.caller_recursive and c.return_exit and f.blocks.items.len > 1)
        d.limit = @min(d.limit, tiny_helper_insts);
    if (asked == .hint) d.limit *|= 2;
    // Throttle `.auto` inlining at profile-skewed cool sites that run far less often than caller entry.
    if (asked == .auto and site_cool and !specializes) {
        const scaled: usize = @intCast((@as(u128, d.limit) * c.site_freq) / ssa.frequency.once);
        d.limit = @min(d.limit, @max(native_size, scaled));
    }
    // Expanding the same graph at every site multiplies its branches and loops. Share the
    // allowance unless this site simplifies the graph or samples say the callee is hot.
    const repeated_floor = @min(d.limit, if (c.tiny) tiny_helper_insts else native_size);
    if (c.sites > 1 and f.blocks.items.len > 1 and !specializes and d.callee_samples == 0)
        d.limit = @max(repeated_floor, d.limit / c.sites);
    if (asked == .always) d.limit = math.maxInt(usize);
    const source_cold = f.attrs.cold and !f.profile_cold;
    // Zero out-of-line samples on a small or #[inline] helper do not prove its
    // call sites in non-cold callers are cold; hot sites were often already inlined.
    const caller_or_site_cold = c.caller.attrs.cold or c.site_cold;
    const callee_cold = source_cold or
        (f.attrs.cold and (caller_or_site_cold or (asked != .hint and !c.tiny)));
    if (@max(1, total_cost) > c.available or d.growth > c.program) {
        d.refused = .budget;
    } else if (asked != .always and c.caller_recursive and d.stack_bytes >= recursive_stack_limit_bytes) {
        d.refused = .stack;
    } else if (d.cost > d.limit) {
        d.refused = .cost;
    } else if (asked != .always and (callee_cold or (caller_or_site_cold and d.growth > cold_growth))) {
        d.refused = .cold;
    } else if (asked == .auto and
        !(callee_hot and site_hot_loop) and
        d.callee_samples != 0 and
        d.callee_samples < d.caller_samples and
        @as(u128, d.cost -| 1) * d.caller_samples > @as(u128, choices.limits.graph) * d.callee_samples)
    {
        d.refused = .rare;
    }
    return d;
}

/// Counts a decision about a body that says `always` or `never`, and whether it would be another one without that.
/// `plain` is what a scan without the attribute says of the body.
fn countOrder(trace: *Trace, c: Call, plain: ?call_graph.Refusal, copied: bool) void {
    const hot_profiled = c.any_profile and c.callee.profile_count > 0;
    const without = plain == null and
        c.callee.insts.len <= bodyLimit(.auto, hot_profiled) and
        decide(c, .auto).refused == null;
    trace.asked.decisions += 1;
    if (without != copied) trace.asked.changed += 1;
}

/// Why this call cannot be replaced by the body, whatever it would cost.
fn refusal(
    id: usize,
    funcs: []const ssa.Function,
    site: usize,
    leaves: Bitset,
    graphs: []const Graph,
) ?call_graph.Refusal {
    const caller = &funcs[id];
    const target = caller.insts.items(.aux)[site];
    if (caller.tailCall(site)) return .tail;
    if (target == id) return .recursion;
    if (target >= graphs.len or funcs[target].blocks.items.len == 0) return .external;
    // `dropPads` takes the pad from a callee that cannot unwind before this looks again.
    if (caller.unwinds(site) and leaves.get(target)) return .unwinds;
    const f = &funcs[target];
    // Wait for the provider to expose its primitive before losing its contract.
    if (f.system_heap != .unknown and mem.findScalar(ssa.Op, f.insts.items(.op), .extern_addr) == null and
        mem.findScalar(ssa.Op, f.insts.items(.op), .call) != null) return .calls;
    if (!leaves.get(target)) {
        const graph = graphs[target];
        if (graph.refused) |why| return why;
        if (graph.hasCall(@intCast(id))) return .recursion;
        if (f.ret_type.isPair() and graph.pair_words == 0) return .signature;
    }
    const ty = caller.insts.items(.ty)[site];
    if (!f.ret_type.isPair()) return if (ty.isPair()) .signature else null;
    const args = caller.callArgsOf(site);
    if (ty != f.ret_type or args.len != @as(usize, f.param_count) + 1 or !caller.pairSlot(args[0], ty)) {
        return .signature;
    }
    for (args[1..], 0..) |arg, i| if (!caller.insts.items(.ty)[arg].sameRegister(f.param_types[i])) return .signature;
    return null;
}

/// Whether the call is of a library function that always returns.
fn callsLibrary(module: *const Module, f: *const ssa.Function, call: usize) bool {
    if (f.insts.items(.op)[call] != .call_indirect) return false;
    const to = f.insts.items(.aux)[call];
    return to < f.insts.len and f.insts.items(.op)[to] == .extern_addr and
        @import("cfg.zig").returns(module.extern_syms.items[f.insts.items(.lhs)[to]]);
}

/// Whether no call in the body can unwind, and only a call can.
pub fn silentBody(module: *const Module, f: *const ssa.Function) bool {
    for (f.insts.items(.op), 0..) |op, i| switch (op) {
        .call => return false,
        .call_indirect => if (!callsLibrary(module, f, i)) return false,
        else => {},
    };
    return f.insts.len != 0;
}

/// Removes the landing pad of each call that cannot unwind: of the library, or of a function whose body cannot.
/// `silent`: those functions, found once for the module and only when a pad exists.
fn dropPads(a: Allocator, scratch: Allocator, module: *Module, id: usize, silent: *?Bitset) !bool {
    const f = &module.functions.items[id];
    const ops = f.insts.items(.op);
    if (mem.findScalar(ssa.Op, ops, .unwind) == null) return false;
    if (silent.* == null) {
        const set = try Bitset.init(scratch, module.functions.items.len);
        for (module.functions.items, 0..) |*g, k| {
            if (silentBody(module, g)) set.set(k);
        }
        silent.* = set;
    }
    const cfg = @import("cfg.zig");
    var changed = false;
    for (f.blocks.items) |b| {
        if (ops[b.inst_end - 1] != .unwind) continue;
        const target = f.insts.items(.aux)[b.inst_end - 2];
        const direct = ops[b.inst_end - 2] == .call and target < module.functions.items.len and silent.*.?.get(target);
        if (!direct and !callsLibrary(module, f, b.inst_end - 2)) continue;
        cfg.dropPad(f, b.inst_end - 2);
        changed = true;
    }
    if (changed) {
        const trace = Trace.get(module, id);
        if (trace) |t| try t.record(f, "unwind");
        _ = try cfg.simplify(a, f, scratch, trace);
    }
    return changed;
}

/// Whether `f` is one line of instructions without a call. They go where the call was, and no block of the caller is
/// cut.
fn straight(f: *ssa.Function, limit: usize) bool {
    const blocks = f.blocks.items;
    if (f.ret_type.isPair()) return pairLeaf(f);
    if (blocks.len == 0 or blocks.len > 64 or f.insts.len < 2 or f.insts.len > limit) return false;
    var slots = false;
    var at: BlockId = 0;
    // A line has no more blocks than the function. What goes on for longer is a loop.
    for (blocks) |_| {
        const block = blocks[at];
        for (f.insts.items(.op)[block.inst_start + 1 .. block.inst_end - 1], block.inst_start + 1..) |op, i| {
            switch (op) {
                .argument_area,
                .call,
                .call_indirect,
                .syscall,
                .vector,
                .encoded,
                .vfma,
                .memchr,
                .peek128,
                .phi,
                => return false,
                .stack_alloc => {
                    if (f.insts.items(.aux)[i] != NONE) return false;
                    slots = true;
                },
                else => {},
            }
        }
        const end = f.insts.get(block.inst_end - 1);
        switch (end.op) {
            .jump => at = end.aux,
            .ret => return !slots or localStack(f),
            else => return false,
        }
    }
    return false;
}

fn localStack(f: *ssa.Function) bool {
    // Only direct memory uses are safe. Reject even indirect escapes via
    // phi/select, stores of the address or passing it to a nested call.
    var storage: [1024]u8 = undefined;
    var buffer = heap.FixedBufferAllocator.init(&storage);
    const a = buffer.allocator();
    const slots = Bitset.init(a, f.insts.len) catch return false;
    @import("store_forward.zig").EscapeScan.direct(f, slots);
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

/// Whether a small CFG (`<= tiny_helper_blocks`) contains any cycle, independent of block numbering order.
fn hasCycleSmall(f: *const ssa.Function) bool {
    const blocks = f.blocks.items;
    const n = blocks.len;
    assert(n <= tiny_helper_blocks);
    var reach: [tiny_helper_blocks]u8 = @splat(0);
    for (blocks, 0..) |blk, bi| {
        if (blk.inst_end <= blk.inst_start) continue;
        var term = f.insts.get(blk.inst_end - 1);
        for (term.targets()) |target| {
            if (target) |t| {
                if (t.* < n) reach[bi] |= @as(u8, 1) << @intCast(t.*);
            }
        }
    }
    for (0..n) |k| {
        const bit = @as(u8, 1) << @intCast(k);
        for (0..n) |i| {
            if ((reach[i] & bit) != 0) reach[i] |= reach[k];
        }
    }
    for (0..n) |i| {
        if ((reach[i] & (@as(u8, 1) << @intCast(i))) != 0) return true;
    }
    return false;
}

/// Shape check for tiny loop-free helpers, ignoring `f.attrs.inlining` so `countOrder` can query `.never` bodies.
fn isTinyBody(f: *const ssa.Function, is_leaf: bool, graph: Graph, funcs: []const ssa.Function) bool {
    if ((f.attrs.cold and !f.profile_cold) or f.attrs.noreturn_) return false;
    if (f.insts.len > tiny_helper_insts) return false;
    if (is_leaf) return true;
    if (graph.refused != null) return false;
    if (f.blocks.items.len == 0 or f.blocks.items.len > tiny_helper_blocks) return false;
    var normal_calls: usize = 0;
    for (f.blocks.items) |blk| {
        if (blk.inst_end <= blk.inst_start) continue;
        if (f.insts.items(.op)[blk.inst_end - 1] == .trap) continue;
        for (f.insts.items(.op)[blk.inst_start..blk.inst_end], blk.inst_start..) |op, i| switch (op) {
            .call => {
                const target = f.insts.items(.aux)[i];
                if (target < funcs.len and funcs[target].attrs.noreturn_) continue;
                normal_calls += 1;
                if (normal_calls > 1) return false;
            },
            .call_indirect => {
                normal_calls += 1;
                if (normal_calls > 1) return false;
            },
            else => {},
        };
    }
    return !hasCycleSmall(f);
}

fn isTinyHelper(f: *const ssa.Function, is_leaf: bool, graph: Graph, funcs: []const ssa.Function) bool {
    if (f.attrs.inlining == .never) return false;
    return isTinyBody(f, is_leaf, graph, funcs);
}

fn effectiveAvailable(tiny: bool, fits_normal_room: bool, available: usize, tiny_available: usize) usize {
    if (!tiny) return available;
    return if (fits_normal_room) @max(available, tiny_available) else tiny_available;
}

/// The longest body that a call may bring in, whatever the call saves.
fn bodyLimit(asked: Inlining, hot_profiled: bool) usize {
    return switch (asked) {
        .always => 1024,
        .hint => if (hot_profiled) pgo_hot_body_limit else 896,
        .auto => if (hot_profiled) @max(choices.limits.graph, pgo_hot_body_limit) else choices.limits.graph,
        .never => choices.limits.graph,
    };
}

/// What copying a body takes, or why it stays where it is. The number of its blocks says nothing: a block that calls
/// is copied like any other.
fn classify(f: *const ssa.Function, id: usize, funcs: []const ssa.Function) Graph {
    var graph: Graph = .{};
    graph.refused = scan(f, id, funcs, &graph, f.attrs.inlining, false);
    return graph;
}

fn classifyMeta(f: *const ssa.Function, id: usize, metas: []const devirt.FnMeta, any_profile: bool) Graph {
    var graph: Graph = .{};
    graph.refused = scan(f, id, metas, &graph, f.attrs.inlining, any_profile);
    return graph;
}

fn scan(
    f: *const ssa.Function,
    id: usize,
    callees: anytype,
    graph: *Graph,
    asked: Inlining,
    any_profile: bool,
) ?call_graph.Refusal {
    const is_meta = @TypeOf(callees) == []const devirt.FnMeta;
    const blocks = f.blocks.items;
    if (blocks.len == 0) return .external;
    if (tails(f)) return .tail;
    if (blocks.len > 64 or f.insts.len > bodyLimit(asked, any_profile and f.profile_count > 0)) return .size;
    assert(blocks[0].inst_start == 0);
    if (f.ret_type.isPair()) {
        const bw = f.ret_type.byteWidth();
        if (bw < 16 or bw > 32 or (bw & 7) != 0) return .signature;
        graph.pair_words = bw / 8;
    }
    var stack = false;
    for (blocks) |blk| {
        const is_trap_blk = blk.inst_end > blk.inst_start and f.insts.items(.op)[blk.inst_end - 1] == .trap;
        for (blk.inst_start..blk.inst_end) |i| switch (f.insts.items(.op)[i]) {
            .argument_area, .syscall => return .system,
            .phi => if (i < blocks[0].inst_end) return .recursion,
            .stack_alloc => {
                if (f.insts.items(.aux)[i] != ssa.NONE) return .stack;
                stack = true;
            },
            .call => {
                const target = f.insts.items(.aux)[i];
                if (target == NONE) return .external;
                if (target == id) return .recursion;
                // Cold noreturn panic targets and calls in trap-terminated blocks never return normally.
                const is_noreturn = target < callees.len and if (is_meta)
                    callees[target].noreturn_
                else
                    callees[target].attrs.noreturn_;
                if (is_trap_blk or is_noreturn) continue;
                if (!graph.addCall(target)) return .calls;
            },
            else => {},
        };
    }
    if (stack and graph.pair_words == 0 and returnsStackSlot(f)) return .stack;
    // The fused entry cannot be a backedge target. Other cycles are safe
    // because relocation preassigns every value and block ID.
    var seen: u64 = 1;
    var pending: u64 = 1;
    var returns: usize = 0;
    while (pending != 0) {
        const b = blocks[@ctz(pending)];
        pending &= pending - 1;
        assert(b.inst_end > b.inst_start + 1);
        var term = f.insts.get(b.inst_end - 1);
        switch (term.op.terminator().?) {
            .ret => {
                if (graph.pair_words != 0) {
                    if (term.lhs == NONE or !f.pairSlot(term.lhs, f.ret_type)) return .signature;
                }
                returns += 1;
                if (returns > 32) return .size;
                continue;
            },
            .jump, .branch, .unwind => {},
            // A trap is copied in place and never reaches the continuation.
            .trap => continue,
        }
        var targets: u64 = 0;
        for (term.targets()) |target| {
            if (target) |t| {
                if (t.* == 0) return .recursion;
                targets |= @as(u64, 1) << @intCast(t.*);
            }
        }
        pending |= targets & ~seen;
        seen |= targets;
    }
    // Without a return edge the caller's continuation has no replacement value.
    if (returns == 0 or @popCount(seen) != blocks.len) return .diverges;
    graph.returns = @intCast(returns);
    return null;
}

test "inliner leaves a divergent callee without a return edge out of the caller" {
    var arena = heap.ArenaAllocator.init(testing.allocator);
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
    try testing.expectEqual(.diverges, classify(&spin, 0, &.{}).refused);
    spin.insts.set(spin.blocks.items[repeat].inst_end - 1, .{ .op = .trap, .ty = .void });
    try @import("cfg.zig").rebuildPreds(arena.allocator(), &spin);
    try testing.expectEqual(.diverges, classify(&spin, 0, &.{}).refused);
}

test "a call of the library has no landing pad, and one that may call the program keeps it" {
    const t = testing;
    for ([_][]const u8{ "memcmp", "free", "qsort", "frobnicate" }, [_]bool{ true, true, false, false }) |name, silent| {
        for ([_]bool{ false, true }) |wrapped| {
            var arena = heap.ArenaAllocator.init(t.allocator);
            defer arena.deinit();
            const a = arena.allocator();
            var m: Module = .{};
            const sym = try m.internExternSym(a, name);
            var inner = try ssa.SsaBuilder.init(a, "inner", &.{}, .u64);
            inner.switchToBlock(try inner.createBlock());
            try inner.ret(try inner.callIndirect(try inner.externAddr(sym), .u64, &.{}));
            const callee = try m.addFunction(a, try inner.finish());
            var b = try ssa.SsaBuilder.init(a, "outer", &.{}, .u64);
            b.switchToBlock(try b.createBlock());
            const normal = try b.createBlock();
            const pad = try b.createBlock();
            const result = if (wrapped)
                try b.call(callee, .u64, &.{})
            else
                try b.callIndirect(try b.externAddr(sym), .u64, &.{});
            try b.unwind(normal, pad);
            b.switchToBlock(normal);
            try b.ret(result);
            b.switchToBlock(pad);
            _ = try b.caught(.cleanup);
            try b.trap();
            const id = try m.addFunction(a, try b.finish());
            var found: ?Bitset = null;
            try t.expectEqual(silent, try dropPads(a, a, &m, id, &found));
            try ssa.validateModule(a, &m);
            try t.expectEqual(!silent, mem.findScalar(ssa.Op, m.functions.items[id].insts.items(.op), .unwind) != null);
        }
    }
}

test "a body with a trapping cleanup may be copied" {
    var arena = heap.ArenaAllocator.init(testing.allocator);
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
    try testing.expectEqual(null, classify(&f, 0, &.{}).refused);
}

test "inliner inlines branching pair64 callee preserving aliasing and dissolves cleanly" {
    const a = testing.allocator;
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

    // A question is a word too, and a `bool` is passed as one. A float in its place is not.
    for ([_]bool{ true, false }) |question| {
        var other_b = try ssa.SsaBuilder.init(a, "asks", &.{ .u64, .f64 }, .u64);
        defer other_b.deinit();
        other_b.switchToBlock(try other_b.createBlock());
        const word = try other_b.param(0);
        const place = try other_b.stackAlloc(16, 16);
        const given = if (question) try other_b.cmp(.cmp_ne, word, try other_b.constU64(0)) else try other_b.param(1);
        _ = try other_b.call(callee_id, .pair64, &.{ place, given });
        try other_b.ret(try other_b.load64(place, 8));
        _ = try m.addFunction(a, try other_b.finish());
    }

    try testing.expectEqual(@as(u32, 2), try inlineSmallFunctions(a, &m, 64));
    try ssa.validateModule(a, &m);
    for ([_]usize{ 0, 0, 1 }, m.functions.items[caller_id..]) |calls, *f| {
        try testing.expectEqual(calls, mem.countScalar(ssa.Op, f.insts.items(.op), .call));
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

pub fn relocate(
    a: Allocator,
    out: *ssa.Function,
    source: *const ssa.Function,
    i: usize,
    inst: *Inst,
    map: []const ValueId,
    blocks: BlockMap,
) !void {
    operands(inst, map);
    blocks.remap(inst);
    if (inst.op == .phi) {
        inst.lhs = @intCast(out.phi_incomings.items.len);
        for (source.phiArgsOf(i)) |inc| {
            try out.phi_incomings.append(a, .{ .block = blocks.exit(inc.block), .value = map[inc.value] });
        }
    } else switch (inst.op.operands()) {
        .arguments, .indirect => {
            inst.lhs = @intCast(out.call_args.items.len);
            for (source.callArgsOf(i)) |arg| try out.call_args.append(a, map[arg]);
        },
        .none, .lhs, .pair, .triple => {},
    }
}

test "inliner separates exclusive inputs only within the same call" {
    const a = testing.allocator;
    var m: Module = .{};
    defer m.deinit(a);
    var leaf = try ssa.SsaBuilder.init(a, "replace", &.{ .ptr, .ptr }, .u64);
    defer leaf.deinit();
    leaf.switchToBlock(try leaf.createBlock());
    const dest = try leaf.param(0);
    const src = try leaf.param(1);
    const old = try leaf.load64(src, 0);
    // Beside what the second call reads, which would otherwise be known.
    try leaf.store64(dest, old, 8);
    try leaf.ret(old);
    const id = try m.addFunction(a, try leaf.finish());
    m.functions.items[id].param_noalias_mask = 3;
    var b = try ssa.SsaBuilder.init(a, "swap", &.{ .ptr, .ptr }, .u64);
    defer b.deinit();
    b.switchToBlock(try b.createBlock());
    const x = try b.param(0);
    const y = try b.param(1);
    const first = try b.call(id, .u64, &.{ x, y });
    const second = try b.call(id, .u64, &.{ y, x });
    try b.ret(try b.add(first, second));
    const caller = try m.addFunction(a, try b.finish());
    try testing.expectEqual(2, try inlineSmallFunctions(a, &m, 64));
    const f = &m.functions.items[caller];
    try ssa.validateModule(a, &m);
    var copies: [4]ValueId = undefined;
    var count: usize = 0;
    for (f.insts.items(.op), 0..) |op, i| {
        if (op != .copy) continue;
        copies[count] = @intCast(i);
        count += 1;
    }
    try testing.expectEqual(4, count);
    try testing.expect(f.separate(copies[0], copies[1]));
    try testing.expect(!f.separate(copies[0], copies[3]));
    try testing.expectEqual(0, f.param_noalias_mask);
}

test "explain inliner keeps caller IDs through two graph splits without parameter copies" {
    const a = testing.allocator;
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
    try testing.expectEqual(2, try inlineSmallFunctions(a, &m, 64));
    try ssa.validateModule(a, &m);
    const f = &m.functions.items[caller];
    for (f.insts.items(.op)) |op| try testing.expect(op != .copy and op != .call);
    const result = f.insts.get(f.insts.items(.lhs)[f.insts.len - 1]);
    try testing.expectEqual(ssa.Op.add, result.op);
    try testing.expectEqual(ssa.Op.phi, f.insts.get(result.rhs).op);
    const incoming = f.phiArgsOf(result.lhs);
    try testing.expectEqual(42, f.constValueAt(incoming[0].value));
    try testing.expectEqual(result.rhs, f.insts.get(incoming[1].value).lhs);
    const sites = traces[caller].sites.items;
    try testing.expectEqual(2, sites.len);
    const stage = traces[caller].states.items[1];
    try testing.expectEqualSlices(u32, &.{ 0, 7 }, stage.blocks);
    for (sites, [_]u32{ 3, 5 }, [_]u32{ result.rhs, result.lhs }) |site, old, new| {
        try testing.expectEqual(callee, site.callee);
        try testing.expectEqual(old, site.site);
        try testing.expectEqual(new, site.result);
        try testing.expectEqual(new, stage.remap[old]);
        try testing.expectEqual(new + 1, site.end);
        try testing.expectEqual(ssa.Op.cmp_ult, f.insts.get(site.start).op);
    }
}

test "inliner maps two-word returns after argument side effects and keeps escaping slots local" {
    const a = testing.allocator;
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
    const site = mem.findScalar(ssa.Op, insts.items(.op), .call).?;
    insts.items(.rhs)[site] = 1;
    try testing.expectEqual(0, try inlineSmallFunctions(a, &m, 64));
    insts.items(.rhs)[site] = 2;
    try testing.expectEqual(1, try inlineSmallFunctions(a, &m, 64));
    try ssa.validateModule(a, &m);
    const f = &m.functions.items[caller];
    var stores: usize = 0;
    for (f.insts.items(.op), 0..) |op, i| {
        try testing.expect(op != .call);
        if (op != .store64) continue;
        const inst = f.insts.get(i);
        try testing.expectEqual(if (stores == 0) ssa.Op.param else ssa.Op.stack_alloc, f.insts.get(inst.lhs).op);
        const load = f.insts.get(inst.rhs);
        try testing.expectEqual(ssa.Op.param, f.insts.get(load.lhs).op);
        try testing.expectEqual(if (stores == 1) @as(u32, 0) else 8, load.rhs);
        stores += 1;
    }
    try testing.expectEqual(3, stores);
    const g = &m.functions.items[target];
    g.insts.items(.rhs)[g.insts.len - 2] = g.insts.get(g.insts.len - 1).lhs;
    try testing.expect(!pairLeaf(g));
}

test "inliner admits a two-word conditional update with a zero result" {
    const a = testing.allocator;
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
    try testing.expect(pairLeaf(&f));
}

test "a cold caller takes in what is hardly longer than its call" {
    const t = testing;
    const a = t.allocator;
    for ([_]usize{ 1, 12 }) |length| {
        for ([_]bool{ false, true }) |cold| {
            var m: Module = .{};
            defer m.deinit(a);
            var b = try ssa.SsaBuilder.init(a, "helper", &.{.u64}, .u64);
            defer b.deinit();
            b.switchToBlock(try b.createBlock());
            var x = try b.param(0);
            for (0..length) |_| x = try b.mul(x, try b.add(x, x));
            try b.ret(x);
            const target = try m.addFunction(a, try b.finish());
            for (0..2) |_| {
                var c = try ssa.SsaBuilder.init(a, "report", &.{.u64}, .u64);
                defer c.deinit();
                c.switchToBlock(try c.createBlock());
                try c.ret(try c.call(target, .u64, &.{try c.param(0)}));
                const caller = try m.addFunction(a, try c.finish());
                m.functions.items[caller].attrs.cold = cold;
            }
            try t.expectEqual(@as(u32, if (cold and length != 1) 0 else 2), try inlineSmallFunctions(a, &m, 155));
            try ssa.validateModule(a, &m);
        }
    }
}

test "inliner accounts for repeated copies in one caller separately from unrelated callers" {
    const t = testing;
    const a = t.allocator;
    var m: Module = .{};
    defer m.deinit(a);
    var b = try ssa.SsaBuilder.init(a, "mix", &.{.u64}, .u64);
    defer b.deinit();
    b.switchToBlock(try b.createBlock());
    const left = try b.createBlock();
    const right = try b.createBlock();
    const input = try b.param(0);
    var x = input;
    for (0..64) |_| x = try b.mul(x, try b.add(x, input));
    try b.branch(try b.cmp(.cmp_ult, x, input), left, right);
    b.switchToBlock(left);
    try b.ret(x);
    b.switchToBlock(right);
    try b.ret(input);
    const target = try m.addFunction(a, try b.finish());
    for ([_]usize{ 8, 1 }) |copies| {
        var c = try ssa.SsaBuilder.init(a, "series", &.{.u64}, .u64);
        defer c.deinit();
        c.switchToBlock(try c.createBlock());
        var next = try c.param(0);
        for (0..copies) |_| next = try c.call(target, .u64, &.{next});
        try c.ret(next);
        _ = try m.addFunction(a, try c.finish());
    }
    try t.expectEqual(1, try inlineSmallFunctions(a, &m, choices.limits.leaf));
    try ssa.validateModule(a, &m);
    // The eight remaining calls fit the caller budget when the source requires them.
    m.functions.items[target].attrs.inlining = .always;
    try t.expectEqual(8, try inlineSmallFunctions(a, &m, choices.limits.leaf));
    try ssa.validateModule(a, &m);
}

test "inliner saves scarce caller space for small or specialized calls" {
    for ([_]u16{ native_size, choices.limits.leaf }) |fields| try expectRoom(fields);
}

fn expectRoom(fields: u16) !void {
    const t = testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var b = try ssa.SsaBuilder.init(a, "table", &.{ .ptr, .u64 }, .void);
    defer b.deinit();
    b.switchToBlock(try b.createBlock());
    const out = try b.param(0);
    const base = try b.param(1);
    for (0..fields) |i| try b.store64(out, try b.add(base, try b.constU64(i)), @intCast(8 * i));
    try b.ret(null);
    var table = try b.finish();
    var c = try ssa.SsaBuilder.init(a, "caller", &.{.u64}, .void);
    defer c.deinit();
    c.switchToBlock(try c.createBlock());
    const x = try c.param(0);
    const slot = try c.stackAlloc(8 * fields, 8);
    _ = try c.call(0, .void, &.{ slot, x });
    _ = try c.call(0, .void, &.{ slot, try c.constU64(8) });
    try c.ret(null);
    const caller = try c.finish();
    const ops = caller.insts.items(.op);
    const site = mem.findScalar(ssa.Op, ops, .call).?;
    var call = Call{
        .caller = &caller,
        .site = site,
        .callee = &table,
        .uses = 1,
        .limit = choices.limits.graph,
        .available = choices.limits.caller,
        .program = choices.limits.caller,
        .room = table.insts.len + choices.limits.leaf,
        .raw = table.insts.len,
    };
    try t.expect(why_inlined(call).refused == null);
    call.room -= 1;
    const expected: ?call_graph.Refusal = if (fields == native_size) null else .cost;
    try t.expectEqual(expected, why_inlined(call).refused);
    call.uses = 2;
    try t.expect(why_inlined(call).refused == .cost);
    try t.expect(decide(call, .hint).refused == null);
    table.profile_count = 1;
    try t.expect(why_inlined(call).refused == null);
    table.profile_count = 0;
    call.site = mem.findScalarPos(ssa.Op, ops, site + 1, .call).?;
    try t.expect(why_inlined(call).refused == null);
    call.room = call.raw - 1;
    try t.expect(why_inlined(call).refused == .budget);
}

test "native samples limit automatic inline growth but preserve explicit and unmeasured calls" {
    const t = testing;
    for ([_]u64{ 0, 1, 800, math.maxInt(u64) }) |count| {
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
        try ssa.validateModule(a, &m);
    }
}

test "inliner propagates cleaned results through a deep chain in either module order" {
    const a = testing.allocator;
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
        try ssa.validateModule(a, &m);
        const root = &m.functions.items[if (reverse) depth - 1 else 0];
        const result = root.insts.get(root.insts.len - 1).lhs;
        try testing.expectEqual(ssa.Op.const_u64, root.insts.get(result).op);
        try testing.expectEqual(depth, root.constValueAt(result));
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
    var graphs = [_]Graph{ single(1), single(2), single(3), single(1), single(0), .{} };
    try call_graph.stopCycles(testing.allocator, &graphs);
    try testing.expect(graphs[0].refused == null and graphs[0].hasCall(1));
    for (graphs[1..4]) |g| try testing.expectEqual(.recursion, g.refused);
    try testing.expect(graphs[4].refused == null and graphs[4].hasCall(0));
    try testing.expectEqual(@as(u8, 0), graphs[5].call_count);
}

test "inliner leaves an exhausted caller intact and still processes another caller" {
    var arena = heap.ArenaAllocator.init(testing.allocator);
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
    try testing.expectEqual(1, try inlineActive(a, &m, 155, &changed, false, null, &work));
    try testing.expectEqualSlices(bool, &.{ false, false, true }, &changed);
    try testing.expect(mem.findScalar(ssa.Op, m.functions.items[1].insts.items(.op), .call) != null);
    try ssa.validateModule(a, &m);
}

test "a copy that says something of a parameter does not stop the replacement of a small function" {
    const t = testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var m: Module = .{};
    const Body = enum { identity, forward, read, twice };
    for (enums.values(Body)) |body| {
        var b = try ssa.SsaBuilder.init(a, @tagName(body), &.{.u64}, .u64);
        b.switchToBlock(try b.createBlock());
        const p = try b.know(try b.param(0), .{ .nonzero = true });
        try b.ret(switch (body) {
            .identity => p,
            .forward => try b.call(@backingInt(Body.identity), .u64, &.{p}),
            .read => try b.load64(p, 8),
            .twice => try b.add(try b.load64(p, 8), p),
        });
        var f = try b.finish();
        f.attrs.inlining = .hint;
        _ = try m.addFunction(a, f);
    }
    var b = try ssa.SsaBuilder.init(a, "caller", &.{.u64}, .u64);
    b.switchToBlock(try b.createBlock());
    var v = try b.param(0);
    for (0..enums.values(Body).len) |callee| v = try b.call(@intCast(callee), .u64, &.{v});
    try b.ret(v);
    const caller = try m.addFunction(a, try b.finish());
    const view = try inlineSingle(a, &m);
    try ssa.validateModule(a, &view);
    const ops = view.functions.items[caller].insts.items(.op);
    try t.expectEqual(0, mem.countScalar(ssa.Op, ops, .call));
    try t.expectEqual(2, mem.countScalar(ssa.Op, ops, .load64));
}

test "explain inliner splices forward identity chains in place and drops only removed argument rows" {
    const t = testing;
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
    try ssa.validateModule(a, &m);
    try t.expect(f.insts.items(.op).ptr == storage);
    try t.expectEqual(3, f.call_args.items.len);
    const vec = mem.findScalar(ssa.Op, f.insts.items(.op), .vector).?;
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
    try t.expectEqual(0, mem.countScalar(ssa.Op, f.insts.items(.op), .copy));
}

test "inliner charges only the reachable arm of a known length check" {
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var m: Module = .{};
    var b = try ssa.SsaBuilder.init(a, "checked", &.{.u64}, .u64);
    defer b.deinit();
    const entry = try b.createBlock();
    const ok = try b.createBlock();
    const slow = try b.createBlock();
    b.switchToBlock(entry);
    const len = try b.param(0);
    const zero = try b.constU64(0);
    try b.branch(try b.cmp(.cmp_ult, zero, len), ok, slow);
    b.switchToBlock(ok);
    try b.ret(len);
    b.switchToBlock(slow);
    try b.ret(try b.add(len, len));
    const target = try m.addFunction(a, try b.finish());
    var c = try ssa.SsaBuilder.init(a, "caller", &.{.u64}, .u64);
    defer c.deinit();
    c.switchToBlock(try c.createBlock());
    const x = try c.call(target, .u64, &.{try c.param(0)});
    const y = try c.call(target, .u64, &.{try c.constU64(8)});
    try c.ret(try c.add(x, y));
    _ = try m.addFunction(a, try c.finish());
    var work = try call_graph.Work.init(a, 2);
    // No room to grow, but a call that shrinks the program goes in all the same.
    work.program_remaining = 0;
    try testing.expectEqual(1, try inlineActive(a, &m, 155, null, false, null, &work));
    try testing.expectEqual(0, work.program_remaining.?);
    try testing.expectEqual(1, mem.countScalar(ssa.Op, m.functions.items[1].insts.items(.op), .call));
    try ssa.validateModule(a, &m);
}

test "a wrapper of a callback goes into its callers, and a known callback becomes a direct call" {
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var m: Module = .{};
    var leaf = try ssa.SsaBuilder.init(a, "value", &.{}, .u64);
    defer leaf.deinit();
    leaf.switchToBlock(try leaf.createBlock());
    try leaf.ret(try leaf.constU64(37));
    const value = try m.addFunction(a, try leaf.finish());
    var wrapper = try ssa.SsaBuilder.init(a, "apply", &.{.ptr}, .u64);
    defer wrapper.deinit();
    wrapper.switchToBlock(try wrapper.createBlock());
    try wrapper.ret(try wrapper.callIndirect(try wrapper.param(0), .u64, &.{}));
    const apply = try m.addFunction(a, try wrapper.finish());
    var b = try ssa.SsaBuilder.init(a, "caller", &.{.ptr}, .u64);
    defer b.deinit();
    b.switchToBlock(try b.createBlock());
    const x = try b.call(apply, .u64, &.{try b.param(0)});
    const y = try b.call(apply, .u64, &.{try b.fnPtr(value)});
    try b.ret(try b.add(x, y));
    const id = try m.addFunction(a, try b.finish());
    const site = mem.findScalarLast(ssa.Op, m.functions.items[id].insts.items(.op), .call).?;
    const why = why_inlined(.{
        .caller = &m.functions.items[id],
        .site = site,
        .callee = &m.functions.items[apply],
        .uses = 2,
        .limit = 32,
        .available = 64,
        .program = 64,
        .room = 64,
        .raw = 4,
    });
    try testing.expectEqual(1, why.direct);
    try testing.expect(why.refused == null);
    try testing.expectEqual(2, try inlineSmallFunctions(a, &m, 32));
    try testing.expectEqual(1, try devirt.promote(a, &m, id, false));
    const caller = &m.functions.items[id];
    try testing.expectEqual(1, mem.countScalar(ssa.Op, caller.insts.items(.op), .call));
    try testing.expectEqual(1, mem.countScalar(ssa.Op, caller.insts.items(.op), .call_indirect));
    try ssa.validateModule(a, &m);
}

test "a body of one block that calls is copied, and each call that stays has its reason" {
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var m: Module = .{};
    const Body = enum { leaf, wrapper, again, kept, root };
    for (enums.values(Body)) |body| {
        var b = try ssa.SsaBuilder.init(a, @tagName(body), &.{.u64}, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const x = try b.param(0);
        try b.ret(switch (body) {
            .leaf => try b.mul(x, x),
            .wrapper => try b.add(try b.call(0, .u64, &.{x}), try b.call(0, .u64, &.{try b.add(x, x)})),
            .again => try b.add(x, try b.call(2, .u64, &.{x})),
            .kept => try b.add(try b.call(0, .u64, &.{x}), x),
            .root => try b.add(
                try b.call(1, .u64, &.{x}),
                try b.add(try b.call(2, .u64, &.{x}), try b.call(3, .u64, &.{x})),
            ),
        });
        const id = try m.addFunction(a, try b.finish());
        if (body == .kept) m.functions.items[id].attrs.inlining = .never;
    }
    const root = &m.functions.items[4];
    // The leaf is not in the wrapper yet, so the wrapper goes in with its calls.
    const leaves = try Bitset.init(a, 5);
    var graphs: [5]Graph = undefined;
    for (&graphs, m.functions.items, 0..) |*g, *f, i| {
        g.* = if (f.attrs.inlining == .never) .{ .refused = .never } else classify(f, i, m.functions.items);
    }
    try call_graph.stopCycles(a, &graphs);
    var why: [3]?call_graph.Refusal = undefined;
    var n: usize = 0;
    for (root.insts.items(.op), 0..) |op, site| {
        if (op == .call) {
            why[n] = refusal(4, m.functions.items, site, leaves, &graphs);
            n += 1;
        }
    }
    try testing.expectEqualSlices(?call_graph.Refusal, &.{ null, .recursion, .never }, why[0..n]);
    _ = try inlineSmallFunctions(a, &m, 32);
    _ = try inlineSmallFunctions(a, &m, 32);
    try ssa.validateModule(a, &m);
    for (root.insts.items(.op), root.insts.items(.aux)) |op, target| if (op == .call) try testing.expect(target >= 2);
}

test "explain inliner says which orders of the source changed a decision" {
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var m: Module = .{};
    const Body = enum { small, kept, endless, root };
    for (enums.values(Body)) |body| {
        var b = try ssa.SsaBuilder.init(a, @tagName(body), &.{.u64}, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const x = try b.param(0);
        try b.ret(switch (body) {
            .small, .kept => try b.mul(x, x),
            .endless => try b.add(x, try b.call(2, .u64, &.{x})),
            .root => try b.add(
                try b.call(0, .u64, &.{x}),
                try b.add(try b.call(1, .u64, &.{x}), try b.call(2, .u64, &.{x})),
            ),
        });
        const id = try m.addFunction(a, try b.finish());
        m.functions.items[id].attrs.inlining = switch (body) {
            .small => .always,
            .kept, .endless => .never,
            .root => .auto,
        };
    }
    var traces: [4]Trace = @splat(.{});
    defer for (&traces) |*t| t.arena.deinit();
    for (&traces, m.functions.items) |*t, *f| try t.record(f, "input");
    m.traces = &traces;
    _ = try inlineSmallFunctions(a, &m, 32);
    const t = testing;
    // A small body goes in without being told to, and a body that calls itself never does.
    try t.expect(traces[0].asked.decisions == 1 and traces[0].asked.changed == 0);
    try t.expect(traces[1].asked.decisions == 1 and traces[1].asked.changed == 1);
    try t.expect(traces[2].asked.decisions == 1 and traces[2].asked.changed == 0);
}

test "inliner inlineSingle collapses nested SIMD intrinsic wrappers and compacts local aligned slots" {
    const t = testing;
    var saved_arena = heap.ArenaAllocator.init(t.allocator);
    defer saved_arena.deinit();
    var baseline: ?ssa.Function = null;
    // Verify order-independence by comparing normalized IR across forward and reversed function orders.
    for ([_]bool{ false, true }) |reversed| {
        var arena = heap.ArenaAllocator.init(t.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        var m: Module = .{};

        const copy_id: ssa.FnId = if (reversed) 3 else 0;
        const intrin_id: ssa.FnId = if (reversed) 2 else 1;
        const wrap_id: ssa.FnId = if (reversed) 1 else 2;
        const caller_id: ssa.FnId = if (reversed) 0 else 3;

        // as_lanes(dst, src) -> void (#[inline], copies 32 bytes as two 128-bit lanes)
        var copy_b = try ssa.SsaBuilder.init(a, "as_lanes", &.{ .u64, .u64 }, .void);
        defer copy_b.deinit();
        copy_b.switchToBlock(try copy_b.createBlock());
        const cp_dst = try copy_b.param(0);
        const cp_src = try copy_b.param(1);
        try copy_b.store128(cp_dst, try copy_b.load128(.u8x16, cp_src, 0), 0);
        try copy_b.store128(cp_dst, try copy_b.load128(.u8x16, cp_src, 16), 16);
        try copy_b.ret(null);
        var copy_f = try copy_b.finish();
        copy_f.attrs.inlining = .hint;

        // vec_add(dst, lhs, rhs) -> void (#[inline], aligned temps + 2x as_lanes + 2x vadd_u32x4)
        var intrin_b = try ssa.SsaBuilder.init(a, "vec_add", &.{ .u64, .u64, .u64 }, .void);
        defer intrin_b.deinit();
        intrin_b.switchToBlock(try intrin_b.createBlock());
        const i_dst = try intrin_b.param(0);
        const i_lhs = try intrin_b.param(1);
        const i_rhs = try intrin_b.param(2);
        const c31 = try intrin_b.constU64(31);
        const cmask = try intrin_b.constU64(~@as(u64, 31));
        const s0 = try intrin_b.bitAnd(try intrin_b.add(try intrin_b.stackAlloc(48, 16), c31), cmask);
        const s1 = try intrin_b.bitAnd(try intrin_b.add(try intrin_b.stackAlloc(48, 16), c31), cmask);
        const s2 = try intrin_b.bitAnd(try intrin_b.add(try intrin_b.stackAlloc(48, 16), c31), cmask);
        _ = try intrin_b.call(copy_id, .void, &.{ s1, i_lhs });
        _ = try intrin_b.call(copy_id, .void, &.{ s2, i_rhs });
        try intrin_b.store128(
            s0,
            try intrin_b.v128(.vadd_u32x4, try intrin_b.load128(.u8x16, s1, 0), try intrin_b.load128(.u8x16, s2, 0)),
            0,
        );
        try intrin_b.store128(
            s0,
            try intrin_b.v128(.vadd_u32x4, try intrin_b.load128(.u8x16, s1, 16), try intrin_b.load128(.u8x16, s2, 16)),
            16,
        );
        try intrin_b.store128(i_dst, try intrin_b.load128(.u8x16, s0, 0), 0);
        try intrin_b.store128(i_dst, try intrin_b.load128(.u8x16, s0, 16), 16);
        try intrin_b.ret(null);
        var intrin_f = try intrin_b.finish();
        intrin_f.attrs.inlining = .hint;

        // add_wrap(dst, lhs, rhs) -> void (#[inline(always)] forwarding wrapper)
        var wrap_b = try ssa.SsaBuilder.init(a, "add_wrap", &.{ .u64, .u64, .u64 }, .void);
        defer wrap_b.deinit();
        wrap_b.switchToBlock(try wrap_b.createBlock());
        _ = try wrap_b.call(intrin_id, .void, &.{ try wrap_b.param(0), try wrap_b.param(1), try wrap_b.param(2) });
        try wrap_b.ret(null);
        var wrap_f = try wrap_b.finish();
        wrap_f.attrs.inlining = .always;

        // caller(dst, lhs, rhs) -> void (passes .ptr args to .u64 params)
        var caller_b = try ssa.SsaBuilder.init(a, "caller", &.{ .ptr, .ptr, .ptr }, .void);
        defer caller_b.deinit();
        caller_b.switchToBlock(try caller_b.createBlock());
        _ = try caller_b.call(
            wrap_id,
            .void,
            &.{ try caller_b.param(0), try caller_b.param(1), try caller_b.param(2) },
        );
        try caller_b.ret(null);
        const caller_f = try caller_b.finish();

        if (reversed) {
            _ = try m.addFunction(a, caller_f);
            _ = try m.addFunction(a, wrap_f);
            _ = try m.addFunction(a, intrin_f);
            _ = try m.addFunction(a, copy_f);
        } else {
            _ = try m.addFunction(a, copy_f);
            _ = try m.addFunction(a, intrin_f);
            _ = try m.addFunction(a, wrap_f);
            _ = try m.addFunction(a, caller_f);
        }

        const view = try inlineSingle(a, &m);
        try ssa.validateModule(a, &view);
        const got = &view.functions.items[caller_id];
        const ops = got.insts.items(.op);
        try t.expectEqual(0, mem.countScalar(ssa.Op, ops, .call));
        try t.expectEqual(0, mem.countScalar(ssa.Op, ops, .stack_alloc));
        try t.expectEqual(2, mem.countScalar(ssa.Op, ops, .v128));
        try t.expectEqual(4, mem.countScalar(ssa.Op, ops, .load128));
        try t.expectEqual(2, mem.countScalar(ssa.Op, ops, .store128));
        if (baseline) |*prev| {
            try t.expectEqualSlices(ssa.Op, prev.insts.items(.op), got.insts.items(.op));
            try t.expectEqualSlices(ssa.IrType, prev.insts.items(.ty), got.insts.items(.ty));
            try t.expectEqualSlices(u32, prev.insts.items(.lhs), got.insts.items(.lhs));
            try t.expectEqualSlices(u32, prev.insts.items(.rhs), got.insts.items(.rhs));
            try t.expectEqualSlices(u32, prev.insts.items(.aux), got.insts.items(.aux));
        } else {
            baseline = try got.clone(saved_arena.allocator());
        }
    }
}

test "inliner inlineSingle enforces stack locality, global exclusion, encoded compaction, coercion safety, and cycle stops" {
    const t = testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var m: Module = .{};

    // 0: #[inline(always)] writing to a global via store128 must NOT inline.
    var glob_b = try ssa.SsaBuilder.init(a, "store_global", &.{.ptr}, .void);
    defer glob_b.deinit();
    glob_b.switchToBlock(try glob_b.createBlock());
    try glob_b.store128(try glob_b.globalAddr(0), try glob_b.load128(.u8x16, try glob_b.param(0), 0), 0);
    try glob_b.ret(null);
    var glob_f = try glob_b.finish();
    glob_f.attrs.inlining = .always;
    const glob_id = try m.addFunction(a, glob_f);

    // 1: #[inline(always)] encoded vector leaf WITH over-aligned temp slot MUST compact and inline.
    var enc_b = try ssa.SsaBuilder.init(a, "encoded_op", &.{ .ptr, .ptr }, .void);
    defer enc_b.deinit();
    enc_b.switchToBlock(try enc_b.createBlock());
    const e_in = try enc_b.param(0);
    const e_dst = try enc_b.param(1);
    const e_tmp = try enc_b.bitAnd(
        try enc_b.add(try enc_b.stackAlloc(48, 16), try enc_b.constU64(31)),
        try enc_b.constU64(~@as(u64, 31)),
    );
    try enc_b.store128(e_tmp, try enc_b.load128(.u8x16, e_in, 0), 0);
    const e_out = try enc_b.encoded(@bitCast(@as(u32, 0x4e284800)), .u8x16, &.{try enc_b.load128(.u8x16, e_tmp, 0)});
    try enc_b.store128(e_dst, e_out, 0);
    try enc_b.ret(null);
    var enc_f = try enc_b.finish();
    enc_f.attrs.inlining = .always;
    const enc_id = try m.addFunction(a, enc_f);

    // 2: #[inline(always)] vector candidate that escapes its local stack slot via a store MUST NOT inline.
    var esc_b = try ssa.SsaBuilder.init(a, "escape_stack", &.{.ptr}, .void);
    defer esc_b.deinit();
    esc_b.switchToBlock(try esc_b.createBlock());
    const esc_out = try esc_b.param(0);
    const esc_slot = try esc_b.bitAnd(
        try esc_b.add(try esc_b.stackAlloc(48, 16), try esc_b.constU64(31)),
        try esc_b.constU64(~@as(u64, 31)),
    );
    const esc_vec = try esc_b.v128(.vsplat64, esc_slot, NONE);
    try esc_b.store128(esc_out, esc_vec, 0);
    try esc_b.ret(null);
    var esc_f = try esc_b.finish();
    esc_f.attrs.inlining = .always;
    const esc_id = try m.addFunction(a, esc_f);

    // 3: #[inline(always)] scalar .encoded consuming .u64 must NOT coerce a .ptr argument.
    var senc_b = try ssa.SsaBuilder.init(a, "scalar_encoded", &.{.u64}, .u64);
    defer senc_b.deinit();
    senc_b.switchToBlock(try senc_b.createBlock());
    const sp = try senc_b.param(0);
    try senc_b.ret(try senc_b.encoded(@bitCast(@as(u32, 0x9ac05c00)), .u64, &.{sp}));
    var senc_f = try senc_b.finish();
    senc_f.attrs.inlining = .always;
    const senc_id = try m.addFunction(a, senc_f);

    // 4: #[inline(always)] returning its .u64 param directly alongside a vector op must NOT coerce a .ptr arg.
    var retp_b = try ssa.SsaBuilder.init(a, "ret_param_vec", &.{ .ptr, .u64 }, .u64);
    defer retp_b.deinit();
    retp_b.switchToBlock(try retp_b.createBlock());
    const rp_dst = try retp_b.param(0);
    const rp_x = try retp_b.param(1);
    try retp_b.store128(rp_dst, try retp_b.v128(.vsplat64, rp_x, NONE), 0);
    try retp_b.ret(rp_x);
    var retp_f = try retp_b.finish();
    retp_f.attrs.inlining = .always;
    const retp_id = try m.addFunction(a, retp_f);

    // 5 & 6: mutually recursive #[inline(always)] forwarders must be stopped by cycle detection.
    var rec_a = try ssa.SsaBuilder.init(a, "rec_a", &.{.ptr}, .void);
    defer rec_a.deinit();
    rec_a.switchToBlock(try rec_a.createBlock());
    _ = try rec_a.call(6, .void, &.{try rec_a.param(0)});
    try rec_a.ret(null);
    var rec_af = try rec_a.finish();
    rec_af.attrs.inlining = .always;
    const rec_a_id = try m.addFunction(a, rec_af);

    var rec_b = try ssa.SsaBuilder.init(a, "rec_b", &.{.ptr}, .void);
    defer rec_b.deinit();
    rec_b.switchToBlock(try rec_b.createBlock());
    _ = try rec_b.call(rec_a_id, .void, &.{try rec_b.param(0)});
    try rec_b.ret(null);
    var rec_bf = try rec_b.finish();
    rec_bf.attrs.inlining = .always;
    _ = try m.addFunction(a, rec_bf);

    // 7: caller invoking all of the above (passing .ptr into scalar_encoded & ret_param_vec -> select condition).
    var call_b = try ssa.SsaBuilder.init(a, "caller", &.{ .ptr, .ptr }, .u64);
    defer call_b.deinit();
    call_b.switchToBlock(try call_b.createBlock());
    const p0 = try call_b.param(0);
    const p1 = try call_b.param(1);
    _ = try call_b.call(glob_id, .void, &.{p0});
    _ = try call_b.call(enc_id, .void, &.{ p0, p1 });
    _ = try call_b.call(esc_id, .void, &.{p0});
    const r0 = try call_b.call(senc_id, .u64, &.{p0});
    const r1 = try call_b.call(retp_id, .u64, &.{ p1, p0 });
    _ = try call_b.call(rec_a_id, .void, &.{p0});
    try call_b.ret(try call_b.select(.u64, r1, r0, r1));
    const caller_id = try m.addFunction(a, try call_b.finish());

    const view = try inlineSingle(a, &m);
    try ssa.validateModule(a, &view);
    const caller_v = &view.functions.items[caller_id];
    const ops = caller_v.insts.items(.op);
    // Only enc_id inlines (compacted to 0 stack_allocs); the other 5 calls remain intact.
    try t.expectEqual(5, mem.countScalar(ssa.Op, ops, .call));
    try t.expectEqual(1, mem.countScalar(ssa.Op, ops, .encoded));
    try t.expectEqual(0, mem.countScalar(ssa.Op, ops, .stack_alloc));
    // Only enc_id split a block (1 -> 2); rec_a was stopped by cycle detection rather than expanding to rec_b.
    try t.expectEqual(2, caller_v.blocks.items.len);
    var kept_rec_a = false;
    for (ops, caller_v.insts.items(.aux)) |op, target| {
        if (op == .call) {
            try t.expect(target != 6);
            if (target == rec_a_id) kept_rec_a = true;
        }
    }
    try t.expect(kept_rec_a);
    // Both mutually recursive forwarders keep their original single call intact.
    try t.expectEqual(1, mem.countScalar(ssa.Op, view.functions.items[rec_a_id].insts.items(.op), .call));
    try t.expectEqual(1, mem.countScalar(ssa.Op, view.functions.items[6].insts.items(.op), .call));
    // Scalar .encoded is NOT classified as a vector candidate (cannot use the 512-inst vector budget).
    try t.expectEqual(NativeKind.none, nativeCandidate(&m.functions.items[senc_id], senc_id, m.functions.items));
}

test "inliner optimizeModule eliminates aligned vector temporaries hidden behind inlined borrow copies" {
    const t = testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var m: Module = .{};

    // 0: borrow-annotated leaf with exclusive noalias mask + nonzero alignment so Scope.argument emits ssa.Borrow
    // copies.
    var leaf_b = try ssa.SsaBuilder.init(a, "add_borrowed", &.{ .u64, .u64, .u64 }, .void);
    defer leaf_b.deinit();
    leaf_b.switchToBlock(try leaf_b.createBlock());
    const l_dst = try leaf_b.param(0);
    const l_a = try leaf_b.param(1);
    const l_b = try leaf_b.param(2);
    leaf_b.insts.items(.rhs)[l_dst] = @bitCast(ssa.Borrow{
        .input = 0,
        .exclusive = true,
        .alignment = 32,
        .bytes = 32,
    });
    leaf_b.insts.items(.rhs)[l_a] = @bitCast(ssa.Borrow{ .input = 1, .alignment = 32, .bytes = 32 });
    leaf_b.insts.items(.rhs)[l_b] = @bitCast(ssa.Borrow{ .input = 2, .alignment = 32, .bytes = 32 });
    try leaf_b.store128(
        l_dst,
        try leaf_b.v128(.vadd_u32x4, try leaf_b.load128(.u8x16, l_a, 0), try leaf_b.load128(.u8x16, l_b, 0)),
        0,
    );
    try leaf_b.store128(
        l_dst,
        try leaf_b.v128(.vadd_u32x4, try leaf_b.load128(.u8x16, l_a, 16), try leaf_b.load128(.u8x16, l_b, 16)),
        16,
    );
    try leaf_b.ret(null);
    var leaf_f = try leaf_b.finish();
    leaf_f.param_noalias_mask = 1;
    leaf_f.attrs.inlining = .always;
    const leaf_id = try m.addFunction(a, leaf_f);

    // 1: caller with over-aligned temporary stack slot and NO mul/div ops (driver must still run final forget+slots).
    var caller_b = try ssa.SsaBuilder.init(a, "caller", &.{ .u64, .u64, .u64 }, .void);
    defer caller_b.deinit();
    caller_b.switchToBlock(try caller_b.createBlock());
    const out = try caller_b.param(0);
    const x = try caller_b.param(1);
    const y = try caller_b.param(2);
    const c31 = try caller_b.constU64(31);
    const cmask = try caller_b.constU64(~@as(u64, 31));
    const tmp = try caller_b.bitAnd(try caller_b.add(try caller_b.stackAlloc(48, 16), c31), cmask);
    _ = try caller_b.call(leaf_id, .void, &.{ tmp, x, y });
    _ = try caller_b.call(leaf_id, .void, &.{ out, tmp, y });
    try caller_b.ret(null);
    const caller_id = try m.addFunction(a, try caller_b.finish());

    // First verify on a clone that inlining actually emits scoped borrow copies hiding the aligned slot.
    var probe = m;
    probe.functions = try m.functions.clone(a);
    for (probe.functions.items) |*f| f.* = try f.clone(a);
    try t.expectEqual(2, try inlineSmallFunctions(a, &probe, 64));
    try t.expect(pipeline.hasBorrows(&probe.functions.items[caller_id]));

    _ = try driver.optimizeModule(a, &m);
    try ssa.validateModule(a, &m);
    const ops = m.functions.items[caller_id].insts.items(.op);
    try t.expect(!pipeline.hasBorrows(&m.functions.items[caller_id]));
    try t.expectEqual(0, mem.countScalar(ssa.Op, ops, .call));
    try t.expectEqual(0, mem.countScalar(ssa.Op, ops, .stack_alloc));
    try t.expectEqual(0, mem.countScalar(ssa.Op, ops, .bit_and));
    try t.expectEqual(4, mem.countScalar(ssa.Op, ops, .v128));
}

test "inliner inlines tiny leaves and small loop-free helpers into callers over 8192 instructions" {
    const t = testing;
    var serial_arena = heap.ArenaAllocator.init(t.allocator);
    defer serial_arena.deinit();
    var serial_ir: [2]?ssa.Function = .{ null, null };

    for ([_]bool{ false, true }) |parallel| {
        var arena = heap.ArenaAllocator.init(t.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        var m: Module = .{};

        // 0: tiny straight-line leaf (5 insts)
        var leaf_b = try ssa.SsaBuilder.init(a, "inc", &.{.u64}, .u64);
        defer leaf_b.deinit();
        leaf_b.switchToBlock(try leaf_b.createBlock());
        try leaf_b.ret(try leaf_b.add(try leaf_b.param(0), try leaf_b.constU64(1)));
        const leaf_id = try m.addFunction(a, try leaf_b.finish());

        // 1: tiny 3-block loop-free Range::next-like pair64 helper (17 insts)
        var iter_b = try ssa.SsaBuilder.init(a, "range_next", &.{.u64}, .pair64);
        defer iter_b.deinit();
        const i_entry = try iter_b.createBlock();
        const i_none = try iter_b.createBlock();
        const i_some = try iter_b.createBlock();
        iter_b.switchToBlock(i_entry);
        const ix = try iter_b.param(0);
        const i_out = try iter_b.stackAlloc(16, 16);
        const i_zero = try iter_b.constU64(0);
        try iter_b.branch(try iter_b.cmp(.cmp_eq, ix, i_zero), i_none, i_some);
        iter_b.switchToBlock(i_none);
        try iter_b.store64(i_out, i_zero, 0);
        try iter_b.store64(i_out, i_zero, 8);
        try iter_b.ret(i_out);
        iter_b.switchToBlock(i_some);
        try iter_b.store64(i_out, try iter_b.constU64(1), 0);
        try iter_b.store64(i_out, try iter_b.add(ix, try iter_b.constU64(1)), 8);
        try iter_b.ret(i_out);
        const iter_id = try m.addFunction(a, try iter_b.finish());

        // 2: tiny 4-block callee with a 2-block cycle (must stay out of >8192 callers)
        var loop_b = try ssa.SsaBuilder.init(a, "tiny_cycle", &.{.u64}, .u64);
        defer loop_b.deinit();
        const l_entry = try loop_b.createBlock();
        const l_a = try loop_b.createBlock();
        const l_b = try loop_b.createBlock();
        const l_exit = try loop_b.createBlock();
        loop_b.switchToBlock(l_entry);
        const lx = try loop_b.param(0);
        try loop_b.writeVar(0, l_entry, lx);
        try loop_b.jump(l_a);
        loop_b.switchToBlock(l_a);
        const cur = try loop_b.readVar(0, l_a);
        try loop_b.branch(try loop_b.cmp(.cmp_ne, cur, try loop_b.constU64(0)), l_b, l_exit);
        loop_b.switchToBlock(l_b);
        try loop_b.writeVar(0, l_b, try loop_b.sub(cur, try loop_b.constU64(1)));
        try loop_b.jump(l_a);
        loop_b.switchToBlock(l_exit);
        try loop_b.ret(cur);
        const loop_id = try m.addFunction(a, try loop_b.finish());

        // 3: larger straight-line leaf (> tiny_helper_insts, must stay out of >8192 callers)
        var med_b = try ssa.SsaBuilder.init(a, "medium_leaf", &.{.u64}, .u64);
        defer med_b.deinit();
        med_b.switchToBlock(try med_b.createBlock());
        var mv = try med_b.param(0);
        for (0..32) |_| mv = try med_b.add(mv, mv);
        try med_b.ret(mv);
        const med_id = try m.addFunction(a, try med_b.finish());

        // 4: #[inline(never)] opaque sink + 5: tiny body calling sink twice (distinct call_count == 1, sites == 2)
        var sink_b = try ssa.SsaBuilder.init(a, "opaque", &.{.u64}, .u64);
        defer sink_b.deinit();
        sink_b.switchToBlock(try sink_b.createBlock());
        try sink_b.ret(try sink_b.param(0));
        var sink_f = try sink_b.finish();
        sink_f.attrs.inlining = .never;
        const sink_id = try m.addFunction(a, sink_f);

        var twice_b = try ssa.SsaBuilder.init(a, "call_twice", &.{.u64}, .u64);
        defer twice_b.deinit();
        twice_b.switchToBlock(try twice_b.createBlock());
        const t1 = try twice_b.call(sink_id, .u64, &.{try twice_b.param(0)});
        try twice_b.ret(try twice_b.call(sink_id, .u64, &.{t1}));
        const twice_id = try m.addFunction(a, try twice_b.finish());

        // 6 & 7: two large callers (> 9000 instructions) rewritten concurrently when parallel
        var big_ids: [2]u32 = undefined;
        for (&big_ids, 0..) |*big_id, k| {
            var big_b = try ssa.SsaBuilder.init(a, if (k == 0) "big_a" else "big_b", &.{.u64}, .u64);
            defer big_b.deinit();
            big_b.switchToBlock(try big_b.createBlock());
            var acc = try big_b.param(0);
            const slot = try big_b.stackAlloc(16, 16);
            const one = try big_b.constU64(1);
            for (0..9000) |_| acc = try big_b.add(acc, one);
            acc = try big_b.call(leaf_id, .u64, &.{acc});
            _ = try big_b.call(iter_id, .pair64, &.{ slot, acc });
            acc = try big_b.add(acc, try big_b.load64(slot, 8));
            acc = try big_b.call(loop_id, .u64, &.{acc});
            acc = try big_b.call(med_id, .u64, &.{acc});
            acc = try big_b.call(twice_id, .u64, &.{acc});
            try big_b.ret(acc);
            big_id.* = try m.addFunction(a, try big_b.finish());
            try t.expect(m.functions.items[big_id.*].insts.len > normal_caller_limit);
        }

        // 8: boundary caller at 65535 insts — tiny leaf (raw 3) exceeds tiny_caller_limit (65536) and must stay out
        var cap_b = try ssa.SsaBuilder.init(a, "at_ceiling", &.{.u64}, .u64);
        defer cap_b.deinit();
        cap_b.switchToBlock(try cap_b.createBlock());
        var cacc = try cap_b.param(0);
        const cone = try cap_b.constU64(1);
        for (0..tiny_caller_limit - 6) |_| cacc = try cap_b.add(cacc, cone);
        cacc = try cap_b.call(leaf_id, .u64, &.{cacc});
        try cap_b.ret(cacc);
        const cap_id = try m.addFunction(a, try cap_b.finish());
        try t.expectEqual(tiny_caller_limit - 1, m.functions.items[cap_id].insts.len);

        var work = try call_graph.Work.init(a, m.functions.items.len);
        const team = if (parallel) try pool.WorkPool.init(t.allocator, t.io, 2) else null;
        defer if (team) |tp| tp.deinit();

        const count = try inlineActive(a, &m, choices.limits.leaf, null, false, team, &work);
        try t.expectEqual(@as(u32, 4), count);
        try ssa.validateModule(a, &m);

        // Boundary caller stayed intact.
        try t.expectEqual(@as(usize, 1), mem.countScalar(ssa.Op, m.functions.items[cap_id].insts.items(.op), .call));

        for (big_ids, 0..) |big_id, k| {
            const got = &m.functions.items[big_id];
            var kept: [3]u32 = undefined;
            var kept_n: usize = 0;
            for (got.insts.items(.op), got.insts.items(.aux)) |op, target| {
                if (op == .call) {
                    kept[kept_n] = target;
                    kept_n += 1;
                }
            }
            try t.expectEqual(@as(usize, 3), kept_n);
            try t.expectEqualSlices(u32, &.{ loop_id, med_id, twice_id }, &kept);

            if (serial_ir[k]) |*prev| {
                try t.expectEqualSlices(ssa.Op, prev.insts.items(.op), got.insts.items(.op));
                try t.expectEqualSlices(ssa.IrType, prev.insts.items(.ty), got.insts.items(.ty));
                try t.expectEqualSlices(u32, prev.insts.items(.lhs), got.insts.items(.lhs));
                try t.expectEqualSlices(u32, prev.insts.items(.rhs), got.insts.items(.rhs));
                try t.expectEqualSlices(u32, prev.insts.items(.aux), got.insts.items(.aux));
            } else {
                serial_ir[k] = try got.clone(serial_arena.allocator());
            }
        }
    }
}

test "inliner allows tiny helpers after normal caller budget is spent while honoring aggregate fuel" {
    const t = testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var m: Module = .{};

    // 0: medium leaf (cost 64, > tiny_helper_insts; 64 calls spend choices.limits.caller = 4096 exactly)
    var med_b = try ssa.SsaBuilder.init(a, "medium", &.{.u64}, .u64);
    defer med_b.deinit();
    med_b.switchToBlock(try med_b.createBlock());
    var mv = try med_b.param(0);
    for (0..64) |_| mv = try med_b.add(mv, mv);
    try med_b.ret(mv);
    const med_id = try m.addFunction(a, try med_b.finish());

    // 1: tiny leaf (cost 2, 5 insts)
    var leaf_b = try ssa.SsaBuilder.init(a, "tiny_leaf", &.{.u64}, .u64);
    defer leaf_b.deinit();
    leaf_b.switchToBlock(try leaf_b.createBlock());
    try leaf_b.ret(try leaf_b.add(try leaf_b.param(0), try leaf_b.constU64(7)));
    const leaf_id = try m.addFunction(a, try leaf_b.finish());

    // 2: tiny 3-block loop-free helper (cost 4, 10 insts)
    var cfg_b = try ssa.SsaBuilder.init(a, "tiny_cfg", &.{.u64}, .u64);
    defer cfg_b.deinit();
    const c_entry = try cfg_b.createBlock();
    const c_zero = try cfg_b.createBlock();
    const c_nz = try cfg_b.createBlock();
    cfg_b.switchToBlock(c_entry);
    const cx = try cfg_b.param(0);
    try cfg_b.branch(try cfg_b.cmp(.cmp_eq, cx, try cfg_b.constU64(0)), c_zero, c_nz);
    cfg_b.switchToBlock(c_zero);
    try cfg_b.ret(try cfg_b.constU64(1));
    cfg_b.switchToBlock(c_nz);
    try cfg_b.ret(cx);
    const cfg_id = try m.addFunction(a, try cfg_b.finish());

    // 3: caller with work.remaining == 1 must refuse tiny_leaf (cost 2) — never overspends aggregate fuel.
    var one_b = try ssa.SsaBuilder.init(a, "one_fuel", &.{.u64}, .u64);
    defer one_b.deinit();
    one_b.switchToBlock(try one_b.createBlock());
    try one_b.ret(try one_b.call(leaf_id, .u64, &.{try one_b.param(0)}));
    const one_id = try m.addFunction(a, try one_b.finish());

    // 4: caller exhausting normal available (64 * 64 = 4096 -> available == 0) with aggregate remaining = 4096 + 6:
    // the 65th medium is refused; tiny_leaf (2) + 1st tiny_cfg (4) inline via fallback; 2nd tiny_cfg hits aggregate 0.
    var c1 = try ssa.SsaBuilder.init(a, "exhaust_normal", &.{.u64}, .u64);
    defer c1.deinit();
    c1.switchToBlock(try c1.createBlock());
    var v1 = try c1.param(0);
    for (0..65) |_| v1 = try c1.call(med_id, .u64, &.{v1});
    v1 = try c1.call(leaf_id, .u64, &.{v1});
    v1 = try c1.call(cfg_id, .u64, &.{v1});
    v1 = try c1.call(cfg_id, .u64, &.{v1});
    try c1.ret(v1);
    const c1_id = try m.addFunction(a, try c1.finish());

    var work = try call_graph.Work.init(a, m.functions.items.len);
    work.remaining[one_id] = 1;
    work.remaining[c1_id] = choices.limits.caller + 6;
    try t.expectEqual(@as(u32, 66), try inlineActive(a, &m, choices.limits.leaf, null, false, null, &work));
    try ssa.validateModule(a, &m);
    // one_id kept its call and its 1 remaining fuel unit.
    try t.expectEqual(@as(usize, 1), mem.countScalar(ssa.Op, m.functions.items[one_id].insts.items(.op), .call));
    try t.expectEqual(@as(u16, 1), work.remaining[one_id]);
    // c1_id kept the 65th medium and the 2nd tiny_cfg after exhausting aggregate fuel to 0.
    const f1 = &m.functions.items[c1_id];
    var kept: [2]u32 = undefined;
    var kept_n: usize = 0;
    for (f1.insts.items(.op), f1.insts.items(.aux)) |op, target| {
        if (op == .call) {
            kept[kept_n] = target;
            kept_n += 1;
        }
    }
    try t.expectEqual(@as(usize, 2), kept_n);
    try t.expectEqualSlices(u32, &.{ med_id, cfg_id }, &kept);
    try t.expectEqual(@as(u16, 0), work.remaining[c1_id]);
    try t.expectEqual(@as(u32, 0), try inlineActive(a, &m, choices.limits.leaf, null, false, null, &work));
}

test "inliner inlineSingle inlines tiny scalar leaves and forwarders into large callers past 128 growth" {
    const t = testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var m: Module = .{};

    // 0: #[inline] net-shrinking scalar leaf (6 insts, 1 param -> 3 body ops, net growth 0)
    var scalar_b = try ssa.SsaBuilder.init(a, "load_inc", &.{.ptr}, .u64);
    defer scalar_b.deinit();
    scalar_b.switchToBlock(try scalar_b.createBlock());
    const p = try scalar_b.param(0);
    try scalar_b.ret(try scalar_b.add(try scalar_b.load64(p, 0), try scalar_b.constU64(1)));
    var scalar_f = try scalar_b.finish();
    scalar_f.attrs.inlining = .hint;
    const scalar_id = try m.addFunction(a, scalar_f);

    // 1: #[inline] growing scalar leaf (11 insts, 1 param -> 8 body ops, net growth 5)
    var grow_b = try ssa.SsaBuilder.init(a, "grow_scalar", &.{.u64}, .u64);
    defer grow_b.deinit();
    grow_b.switchToBlock(try grow_b.createBlock());
    var gx = try grow_b.param(0);
    for (0..8) |_| gx = try grow_b.add(gx, gx);
    try grow_b.ret(gx);
    var grow_f = try grow_b.finish();
    grow_f.attrs.inlining = .hint;
    const grow_id = try m.addFunction(a, grow_f);

    // 2: #[inline(never)] target for forwarder
    var sink_b = try ssa.SsaBuilder.init(a, "sink", &.{.u64}, .u64);
    defer sink_b.deinit();
    sink_b.switchToBlock(try sink_b.createBlock());
    try sink_b.ret(try sink_b.param(0));
    var sink_f = try sink_b.finish();
    sink_f.attrs.inlining = .never;
    const sink_id = try m.addFunction(a, sink_f);

    // 3: #[inline(always)] forwarder to sink
    var wrap_b = try ssa.SsaBuilder.init(a, "wrap", &.{.u64}, .u64);
    defer wrap_b.deinit();
    wrap_b.switchToBlock(try wrap_b.createBlock());
    try wrap_b.ret(try wrap_b.call(sink_id, .u64, &.{try wrap_b.param(0)}));
    var wrap_f = try wrap_b.finish();
    wrap_f.attrs.inlining = .always;
    const wrap_id = try m.addFunction(a, wrap_f);

    // 4: #[inline] vector leaf (must stay capped at native_caller_limit = 8192)
    var vec_b = try ssa.SsaBuilder.init(a, "vec_copy", &.{ .ptr, .ptr }, .void);
    defer vec_b.deinit();
    vec_b.switchToBlock(try vec_b.createBlock());
    try vec_b.store128(try vec_b.param(0), try vec_b.load128(.u8x16, try vec_b.param(1), 0), 0);
    try vec_b.ret(null);
    var vec_f = try vec_b.finish();
    vec_f.attrs.inlining = .hint;
    const vec_id = try m.addFunction(a, vec_f);

    // 5: large caller (> 9000 insts) calling net-shrinking scalar leaf 60x (> 128 raw), forwarder 1x, vector leaf 1x
    var big_b = try ssa.SsaBuilder.init(a, "large_native_caller", &.{ .ptr, .ptr }, .u64);
    defer big_b.deinit();
    big_b.switchToBlock(try big_b.createBlock());
    const dst = try big_b.param(0);
    const src = try big_b.param(1);
    var acc = try big_b.constU64(0);
    const one = try big_b.constU64(1);
    for (0..9000) |_| acc = try big_b.add(acc, one);
    for (0..60) |_| acc = try big_b.add(acc, try big_b.call(scalar_id, .u64, &.{src}));
    acc = try big_b.call(wrap_id, .u64, &.{acc});
    _ = try big_b.call(vec_id, .void, &.{ dst, src });
    try big_b.ret(acc);
    const big_id = try m.addFunction(a, try big_b.finish());
    try t.expect(m.functions.items[big_id].insts.len > native_caller_limit);

    // 6: normal caller mixing vector leaves (> 128 raw) with growing scalar leaves (capped at 128 net -> 25 of 30)
    var mix_b = try ssa.SsaBuilder.init(a, "mixed_native_caller", &.{ .ptr, .ptr, .u64 }, .u64);
    defer mix_b.deinit();
    mix_b.switchToBlock(try mix_b.createBlock());
    const mdst = try mix_b.param(0);
    const msrc = try mix_b.param(1);
    var macc = try mix_b.param(2);
    for (0..45) |_| _ = try mix_b.call(vec_id, .void, &.{ mdst, msrc });
    for (0..30) |_| macc = try mix_b.call(grow_id, .u64, &.{macc});
    try mix_b.ret(macc);
    const mix_id = try m.addFunction(a, try mix_b.finish());

    const view = try inlineSingle(a, &m);
    try ssa.validateModule(a, &view);
    const got = &view.functions.items[big_id];
    const ops = got.insts.items(.op);
    try t.expectEqual(@as(usize, 60), mem.countScalar(ssa.Op, ops, .load64));
    var kept_sink: usize = 0;
    var kept_vec: usize = 0;
    var total_calls: usize = 0;
    for (ops, got.insts.items(.aux)) |op, target| {
        if (op == .call) {
            total_calls += 1;
            if (target == sink_id) kept_sink += 1;
            if (target == vec_id) kept_vec += 1;
        }
    }
    // Only the unwrapped direct call to sink and the capped vector leaf remain.
    try t.expectEqual(@as(usize, 2), total_calls);
    try t.expectEqual(@as(usize, 1), kept_sink);
    try t.expectEqual(@as(usize, 1), kept_vec);

    // Mixed caller: all 45 vector leaves (135 raw <= 512) and 25 growing scalar leaves (25 * 5 = 125 <= 128) inlined.
    const mixed = &view.functions.items[mix_id];
    try t.expectEqual(@as(usize, 45), mem.countScalar(ssa.Op, mixed.insts.items(.op), .store128));
    try t.expectEqual(@as(usize, 5), mem.countScalar(ssa.Op, mixed.insts.items(.op), .call));
}

test "profile_cold preserves inlining of small and #[inline] helpers in hot callers while keeping cold callees out" {
    const t = testing;
    const a = t.allocator;
    const makeHelper = struct {
        fn build(alloc: Allocator, name: []const u8, steps: usize) !ssa.Function {
            var b = try ssa.SsaBuilder.init(alloc, name, &.{.u64}, .u64);
            defer b.deinit();
            b.switchToBlock(try b.createBlock());
            var x = try b.param(0);
            const one = try b.constU64(1);
            for (0..steps) |_| x = try b.add(x, one);
            try b.ret(x);
            return b.finish();
        }
    }.build;

    var m: Module = .{};
    defer m.deinit(a);

    // 0: #[inline] helper (> tiny_helper_insts) marked profile_cold (out-of-line copy had 0 samples)
    var hint_helper = try makeHelper(a, "hint_helper", 30);
    hint_helper.attrs.inlining = .hint;
    hint_helper.attrs.cold = true;
    hint_helper.profile_cold = true;
    const hint_id = try m.addFunction(a, hint_helper);

    // 1: tiny .auto helper (<= tiny_helper_insts) marked profile_cold
    var tiny_helper = try makeHelper(a, "tiny_helper", 4);
    tiny_helper.attrs.cold = true;
    tiny_helper.profile_cold = true;
    const tiny_id = try m.addFunction(a, tiny_helper);

    // 2: non-tiny .auto callee (> tiny_helper_insts) marked profile_cold — must stay cold
    var cold_auto = try makeHelper(a, "cold_auto", 30);
    cold_auto.attrs.cold = true;
    cold_auto.profile_cold = true;
    const cold_auto_id = try m.addFunction(a, cold_auto);

    // 3: source #[cold] #[inline] tiny helper (profile_cold == false) — must stay cold
    var src_cold = try makeHelper(a, "src_cold", 4);
    src_cold.attrs.inlining = .hint;
    src_cold.attrs.cold = true;
    src_cold.profile_cold = false;
    const src_cold_id = try m.addFunction(a, src_cold);

    // 4: hot caller calling all four callees
    var hot_b = try ssa.SsaBuilder.init(a, "hot_caller", &.{.u64}, .u64);
    defer hot_b.deinit();
    hot_b.switchToBlock(try hot_b.createBlock());
    var acc = try hot_b.param(0);
    acc = try hot_b.call(hint_id, .u64, &.{acc});
    acc = try hot_b.call(tiny_id, .u64, &.{acc});
    acc = try hot_b.call(cold_auto_id, .u64, &.{acc});
    acc = try hot_b.call(src_cold_id, .u64, &.{acc});
    try hot_b.ret(acc);
    var hot_caller = try hot_b.finish();
    hot_caller.profile_count = 1000;
    const hot_id = try m.addFunction(a, hot_caller);

    // 5: cold caller calling hint_helper and tiny_helper — must NOT inline profile_cold callees
    var cold_b = try ssa.SsaBuilder.init(a, "cold_caller", &.{.u64}, .u64);
    defer cold_b.deinit();
    cold_b.switchToBlock(try cold_b.createBlock());
    var cacc = try cold_b.param(0);
    cacc = try cold_b.call(hint_id, .u64, &.{cacc});
    cacc = try cold_b.call(tiny_id, .u64, &.{cacc});
    try cold_b.ret(cacc);
    var cold_caller = try cold_b.finish();
    cold_caller.attrs.cold = true;
    cold_caller.profile_cold = true;
    const cold_id = try m.addFunction(a, cold_caller);

    // First verify inlineSingle inlines profile_cold #[inline] tiny leaves into non-cold callers only.
    var single_m: Module = .{};
    defer single_m.deinit(a);
    var one_op = try makeHelper(a, "one_op", 1);
    one_op.attrs.inlining = .hint;
    one_op.attrs.cold = true;
    one_op.profile_cold = true;
    const one_op_id = try single_m.addFunction(a, one_op);
    var sc_hot_b = try ssa.SsaBuilder.init(a, "sc_hot", &.{.u64}, .u64);
    defer sc_hot_b.deinit();
    sc_hot_b.switchToBlock(try sc_hot_b.createBlock());
    try sc_hot_b.ret(try sc_hot_b.call(one_op_id, .u64, &.{try sc_hot_b.param(0)}));
    var sc_hot = try sc_hot_b.finish();
    sc_hot.profile_count = 500;
    const sc_hot_id = try single_m.addFunction(a, sc_hot);
    var sc_cold_b = try ssa.SsaBuilder.init(a, "sc_cold", &.{.u64}, .u64);
    defer sc_cold_b.deinit();
    sc_cold_b.switchToBlock(try sc_cold_b.createBlock());
    try sc_cold_b.ret(try sc_cold_b.call(one_op_id, .u64, &.{try sc_cold_b.param(0)}));
    var sc_cold = try sc_cold_b.finish();
    sc_cold.attrs.cold = true;
    sc_cold.profile_cold = true;
    const sc_cold_id = try single_m.addFunction(a, sc_cold);
    var single_arena = heap.ArenaAllocator.init(a);
    defer single_arena.deinit();
    const single_view = try inlineSingle(single_arena.allocator(), &single_m);
    try t.expectEqual(
        @as(usize, 0),
        mem.countScalar(ssa.Op, single_view.functions.items[sc_hot_id].insts.items(.op), .call),
    );
    try t.expectEqual(
        @as(usize, 1),
        mem.countScalar(ssa.Op, single_view.functions.items[sc_cold_id].insts.items(.op), .call),
    );

    // Also verify a cold caller calling a non-cold forwarder to a profile_cold identity helper keeps the call.
    var fwd_m: Module = .{};
    defer fwd_m.deinit(a);
    var id_b = try ssa.SsaBuilder.init(a, "id_helper", &.{.u64}, .u64);
    defer id_b.deinit();
    id_b.switchToBlock(try id_b.createBlock());
    try id_b.ret(try id_b.param(0));
    var id_fn = try id_b.finish();
    id_fn.attrs.inlining = .hint;
    id_fn.attrs.cold = true;
    id_fn.profile_cold = true;
    const id_fn_id = try fwd_m.addFunction(a, id_fn);
    var wrap_b = try ssa.SsaBuilder.init(a, "non_cold_forwarder", &.{.u64}, .u64);
    defer wrap_b.deinit();
    wrap_b.switchToBlock(try wrap_b.createBlock());
    try wrap_b.ret(try wrap_b.call(id_fn_id, .u64, &.{try wrap_b.param(0)}));
    var wrap_fn = try wrap_b.finish();
    wrap_fn.attrs.inlining = .hint;
    const wrap_fn_id = try fwd_m.addFunction(a, wrap_fn);
    var fc_hot_b = try ssa.SsaBuilder.init(a, "fc_hot", &.{.u64}, .u64);
    defer fc_hot_b.deinit();
    fc_hot_b.switchToBlock(try fc_hot_b.createBlock());
    try fc_hot_b.ret(try fc_hot_b.call(wrap_fn_id, .u64, &.{try fc_hot_b.param(0)}));
    var fc_hot = try fc_hot_b.finish();
    fc_hot.profile_count = 500;
    const fc_hot_id = try fwd_m.addFunction(a, fc_hot);
    var fc_cold_b = try ssa.SsaBuilder.init(a, "fc_cold", &.{.u64}, .u64);
    defer fc_cold_b.deinit();
    fc_cold_b.switchToBlock(try fc_cold_b.createBlock());
    try fc_cold_b.ret(try fc_cold_b.call(wrap_fn_id, .u64, &.{try fc_cold_b.param(0)}));
    var fc_cold = try fc_cold_b.finish();
    fc_cold.attrs.cold = true;
    fc_cold.profile_cold = true;
    const fc_cold_id = try fwd_m.addFunction(a, fc_cold);
    const fwd_view = try inlineSingle(single_arena.allocator(), &fwd_m);
    try t.expectEqual(
        @as(usize, 0),
        mem.countScalar(ssa.Op, fwd_view.functions.items[fc_hot_id].insts.items(.op), .call),
    );
    try t.expectEqual(
        @as(usize, 1),
        mem.countScalar(ssa.Op, fwd_view.functions.items[fc_cold_id].insts.items(.op), .call),
    );

    // Now verify inlineSmallFunctions inlines only hint_helper and tiny_helper into hot_caller.
    try t.expectEqual(@as(u32, 2), try inlineSmallFunctions(a, &m, choices.limits.leaf));
    try ssa.validateModule(a, &m);
    const hot_ops = m.functions.items[hot_id].insts.items(.op);
    const hot_aux = m.functions.items[hot_id].insts.items(.aux);
    var kept_cold_auto: usize = 0;
    var kept_src_cold: usize = 0;
    var hot_calls: usize = 0;
    for (hot_ops, hot_aux) |op, target| {
        if (op != .call) continue;
        hot_calls += 1;
        if (target == cold_auto_id) kept_cold_auto += 1;
        if (target == src_cold_id) kept_src_cold += 1;
    }
    try t.expectEqual(@as(usize, 2), hot_calls);
    try t.expectEqual(@as(usize, 1), kept_cold_auto);
    try t.expectEqual(@as(usize, 1), kept_src_cold);
    try t.expectEqual(@as(usize, 2), mem.countScalar(ssa.Op, m.functions.items[cold_id].insts.items(.op), .call));
}

test "inliner estimate ignores non-entry trap blocks when pricing hot fast paths" {
    const t = testing;
    const a = t.allocator;
    var m: Module = .{};
    defer m.deinit(a);

    var callee_b = try ssa.SsaBuilder.init(a, "checked_unwrap", &.{.u64}, .u64);
    defer callee_b.deinit();
    const entry = try callee_b.createBlock();
    const ok_blk = try callee_b.createBlock();
    const panic_blk = try callee_b.createBlock();
    callee_b.switchToBlock(entry);
    const x = try callee_b.param(0);
    try callee_b.branch(try callee_b.cmp(.cmp_ne, x, try callee_b.constU64(0)), ok_blk, panic_blk);
    callee_b.switchToBlock(ok_blk);
    try callee_b.ret(x);
    callee_b.switchToBlock(panic_blk);
    // Heavy cold formatting/error prep inside a trap-terminated block.
    var acc = x;
    for (0..24) |k| acc = try callee_b.add(acc, try callee_b.constU64(k + 1));
    try callee_b.trap();
    const callee_id = try m.addFunction(a, try callee_b.finish());

    var caller_b = try ssa.SsaBuilder.init(a, "caller", &.{.u64}, .u64);
    defer caller_b.deinit();
    caller_b.switchToBlock(try caller_b.createBlock());
    const res = try caller_b.call(callee_id, .u64, &.{try caller_b.param(0)});
    try caller_b.ret(res);
    const caller_id = try m.addFunction(a, try caller_b.finish());
    const site = mem.findScalar(ssa.Op, m.functions.items[caller_id].insts.items(.op), .call).?;

    const d = why_inlined(.{
        .caller = &m.functions.items[caller_id],
        .site = site,
        .callee = &m.functions.items[callee_id],
        .uses = 2,
        .limit = 8,
        .available = 64,
        .program = 64,
        .room = 64,
        .raw = m.functions.items[callee_id].insts.len,
    });
    try t.expectEqual(@as(?call_graph.Refusal, null), d.refused);
    try t.expect(d.cost <= 4);
    try t.expect(d.trap_cost >= 24);

    // Zero program-growth budget must still refuse duplicating the large trap arm.
    const d_zero = why_inlined(.{
        .caller = &m.functions.items[caller_id],
        .site = site,
        .callee = &m.functions.items[callee_id],
        .uses = 2,
        .limit = 8,
        .available = 64,
        .program = 0,
        .room = 64,
        .raw = m.functions.items[callee_id].insts.len,
    });
    try t.expectEqual(@as(?call_graph.Refusal, .budget), d_zero.refused);

    // Two calls in one caller must both deduct `cost + trap_cost` against a single cumulative caller budget.
    var multi_b = try ssa.SsaBuilder.init(a, "multi_caller", &.{.u64}, .u64);
    defer multi_b.deinit();
    multi_b.switchToBlock(try multi_b.createBlock());
    const p0 = try multi_b.param(0);
    const c1 = try multi_b.call(callee_id, .u64, &.{p0});
    const c2 = try multi_b.call(callee_id, .u64, &.{c1});
    try multi_b.ret(c2);
    const multi_id = try m.addFunction(a, try multi_b.finish());
    var work_arena = heap.ArenaAllocator.init(a);
    defer work_arena.deinit();
    var work = try call_graph.Work.init(work_arena.allocator(), m.functions.items.len);
    work.remaining[multi_id] = 80;
    work.program_remaining = 200;
    _ = try inlineActive(a, &m, choices.limits.leaf, null, false, null, &work);
    // Each call charges `cost + trap_cost` (~51), so a caller budget of 80 admits exactly one inline.
    try t.expectEqual(
        @as(usize, 1),
        mem.countScalar(ssa.Op, m.functions.items[multi_id].insts.items(.op), .call),
    );
    try t.expect(work.remaining[multi_id] < 40);
}

test "inliner refuses large stack frames in recursive callers while allowing tiny, non-recursive, and always calls" {
    const t = testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var m: Module = .{};

    // 0: callee with a 256-byte scratch stack_alloc (asked == .auto)
    var big_stack_b = try ssa.SsaBuilder.init(a, "scratch_helper", &.{ .ptr, .u64 }, .u64);
    defer big_stack_b.deinit();
    big_stack_b.switchToBlock(try big_stack_b.createBlock());
    const p_in = try big_stack_b.param(0);
    const n_in = try big_stack_b.param(1);
    const buf = try big_stack_b.stackAlloc(256, 8);
    try big_stack_b.store64(buf, try big_stack_b.load64(p_in, 0), 0);
    try big_stack_b.ret(try big_stack_b.add(try big_stack_b.load64(buf, 0), n_in));
    const big_stack_id = try m.addFunction(a, try big_stack_b.finish());

    // 1: leaf callee with four small 16-byte temporaries (sum 64 B, each <= 32 B; must still inline into recursive
    // callers)
    var leaf_b = try ssa.SsaBuilder.init(a, "tiny_leaf", &.{.u64}, .u64);
    defer leaf_b.deinit();
    leaf_b.switchToBlock(try leaf_b.createBlock());
    const lx = try leaf_b.param(0);
    var lsum = lx;
    for (0..4) |_| {
        const small_slot = try leaf_b.stackAlloc(16, 8);
        try leaf_b.store64(small_slot, lsum, 0);
        lsum = try leaf_b.add(try leaf_b.load64(small_slot, 0), try leaf_b.constU64(1));
    }
    try leaf_b.ret(lsum);
    const leaf_id = try m.addFunction(a, try leaf_b.finish());

    // 2: #[inline(always)] callee with a 256-byte stack_alloc (must still honor .always)
    var always_b = try ssa.SsaBuilder.init(a, "always_scratch", &.{ .ptr, .u64 }, .u64);
    defer always_b.deinit();
    always_b.switchToBlock(try always_b.createBlock());
    const ap = try always_b.param(0);
    const an = try always_b.param(1);
    const abuf = try always_b.stackAlloc(256, 8);
    try always_b.store64(abuf, try always_b.load64(ap, 0), 0);
    try always_b.ret(try always_b.add(try always_b.load64(abuf, 0), an));
    var always_f = try always_b.finish();
    always_f.attrs.inlining = .always;
    const always_id = try m.addFunction(a, always_f);

    // 3: self-recursive caller invoking scratch_helper (refused .stack) and tiny_leaf (inlined)
    var rec_b = try ssa.SsaBuilder.init(a, "rec_caller", &.{ .ptr, .u64 }, .u64);
    defer rec_b.deinit();
    const r_entry = try rec_b.createBlock();
    const r_base = try rec_b.createBlock();
    const r_step = try rec_b.createBlock();
    rec_b.switchToBlock(r_entry);
    const rp = try rec_b.param(0);
    const rn = try rec_b.param(1);
    try rec_b.branch(try rec_b.cmp(.cmp_ule, rn, try rec_b.constU64(32)), r_base, r_step);
    rec_b.switchToBlock(r_base);
    try rec_b.ret(try rec_b.call(big_stack_id, .u64, &.{ rp, rn }));
    rec_b.switchToBlock(r_step);
    const next_n = try rec_b.call(leaf_id, .u64, &.{try rec_b.sub(rn, try rec_b.constU64(2))});
    try rec_b.ret(try rec_b.call(3, .u64, &.{ rp, next_n }));
    const rec_id = try m.addFunction(a, try rec_b.finish());

    // 4: non-recursive caller calling scratch_helper (must inline normally)
    var plain_b = try ssa.SsaBuilder.init(a, "plain_caller", &.{ .ptr, .u64 }, .u64);
    defer plain_b.deinit();
    plain_b.switchToBlock(try plain_b.createBlock());
    const pp = try plain_b.param(0);
    const pn = try plain_b.param(1);
    try plain_b.ret(try plain_b.call(big_stack_id, .u64, &.{ pp, pn }));
    const plain_id = try m.addFunction(a, try plain_b.finish());

    // 5: self-recursive caller invoking #[inline(always)] always_scratch (must honor .always)
    var rec_always_b = try ssa.SsaBuilder.init(a, "rec_always", &.{ .ptr, .u64 }, .u64);
    defer rec_always_b.deinit();
    const ra_entry = try rec_always_b.createBlock();
    const ra_base = try rec_always_b.createBlock();
    const ra_step = try rec_always_b.createBlock();
    rec_always_b.switchToBlock(ra_entry);
    const rap = try rec_always_b.param(0);
    const ran = try rec_always_b.param(1);
    try rec_always_b.branch(try rec_always_b.cmp(.cmp_ule, ran, try rec_always_b.constU64(32)), ra_base, ra_step);
    rec_always_b.switchToBlock(ra_base);
    try rec_always_b.ret(try rec_always_b.call(always_id, .u64, &.{ rap, ran }));
    rec_always_b.switchToBlock(ra_step);
    try rec_always_b.ret(try rec_always_b.call(
        5,
        .u64,
        &.{ rap, try rec_always_b.sub(ran, try rec_always_b.constU64(1)) },
    ));
    const rec_always_id = try m.addFunction(a, try rec_always_b.finish());

    // 6 & 7: mutually recursive pair calling scratch_helper (must refuse hoisting into mutual recursion too)
    var mut_a_b = try ssa.SsaBuilder.init(a, "mut_a", &.{ .ptr, .u64 }, .u64);
    defer mut_a_b.deinit();
    const ma_entry = try mut_a_b.createBlock();
    const ma_base = try mut_a_b.createBlock();
    const ma_step = try mut_a_b.createBlock();
    mut_a_b.switchToBlock(ma_entry);
    const map = try mut_a_b.param(0);
    const man = try mut_a_b.param(1);
    try mut_a_b.branch(try mut_a_b.cmp(.cmp_ule, man, try mut_a_b.constU64(32)), ma_base, ma_step);
    mut_a_b.switchToBlock(ma_base);
    try mut_a_b.ret(try mut_a_b.call(big_stack_id, .u64, &.{ map, man }));
    mut_a_b.switchToBlock(ma_step);
    try mut_a_b.ret(try mut_a_b.call(7, .u64, &.{ map, try mut_a_b.sub(man, try mut_a_b.constU64(1)) }));
    const mut_a_id = try m.addFunction(a, try mut_a_b.finish());

    var mut_b_b = try ssa.SsaBuilder.init(a, "mut_b", &.{ .ptr, .u64 }, .u64);
    defer mut_b_b.deinit();
    mut_b_b.switchToBlock(try mut_b_b.createBlock());
    const mbp = try mut_b_b.param(0);
    const mbn = try mut_b_b.param(1);
    try mut_b_b.ret(try mut_b_b.call(mut_a_id, .u64, &.{ mbp, mbn }));
    _ = try m.addFunction(a, try mut_b_b.finish());

    // 8: non-recursive caller whose entry block has a CFG loop backedge (must NOT be treated as recursive)
    var loop_b = try ssa.SsaBuilder.init(a, "entry_loop_caller", &.{ .ptr, .u64 }, .u64);
    defer loop_b.deinit();
    const l_entry = try loop_b.createBlock();
    const l_exit = try loop_b.createBlock();
    loop_b.switchToBlock(l_entry);
    const lp = try loop_b.param(0);
    const ln = try loop_b.param(1);
    try loop_b.branch(try loop_b.cmp(.cmp_eq, ln, try loop_b.constU64(0)), l_exit, l_entry);
    loop_b.switchToBlock(l_exit);
    try loop_b.ret(try loop_b.call(big_stack_id, .u64, &.{ lp, ln }));
    const loop_id = try m.addFunction(a, try loop_b.finish());
    const loop_graph = classify(&m.functions.items[loop_id], loop_id, m.functions.items);
    try t.expectEqual(@as(?call_graph.Refusal, .recursion), loop_graph.refused);

    // Verify direct why_inlined reports .stack and exact byte size for recursive caller.
    const rec_site = mem.findScalar(ssa.Op, m.functions.items[rec_id].insts.items(.op), .call).?;
    const d_rec = why_inlined(.{
        .caller = &m.functions.items[rec_id],
        .site = rec_site,
        .callee = &m.functions.items[big_stack_id],
        .uses = 1,
        .limit = choices.limits.leaf,
        .available = choices.limits.caller,
        .program = choices.limits.caller,
        .room = normal_caller_limit,
        .raw = m.functions.items[big_stack_id].insts.len,
        .caller_recursive = true,
        .return_exit = true,
    });
    try t.expectEqual(@as(?call_graph.Refusal, .stack), d_rec.refused);
    try t.expectEqual(@as(usize, 256), d_rec.stack_bytes);

    // Pair-return result slot > 32 B is elided on leaf inlining and must not trigger .stack.
    var pair_b = try ssa.SsaBuilder.init(a, "pair_oversized_slot", &.{.u64}, .pair64);
    defer pair_b.deinit();
    pair_b.switchToBlock(try pair_b.createBlock());
    const px = try pair_b.param(0);
    const pslot = try pair_b.stackAlloc(64, 16);
    try pair_b.store64(pslot, px, 0);
    try pair_b.store64(pslot, px, 8);
    try pair_b.ret(pslot);
    const pair_fn = try pair_b.finish();
    const d_pair = why_inlined(.{
        .caller = &m.functions.items[rec_id],
        .site = rec_site,
        .callee = &pair_fn,
        .uses = 1,
        .limit = choices.limits.leaf,
        .available = choices.limits.caller,
        .program = choices.limits.caller,
        .room = normal_caller_limit,
        .raw = pair_fn.insts.len,
        .caller_recursive = true,
        .return_exit = true,
    });
    try t.expectEqual(@as(?call_graph.Refusal, null), d_pair.refused);
    try t.expectEqual(@as(usize, 0), d_pair.stack_bytes);
    try t.expectEqual(@as(usize, 0), stackBytes(&pair_fn));

    // Run full inlining pass: tiny_leaf into rec_caller, big_stack into plain_caller and entry_loop_caller, always into
    // rec_always.
    try t.expectEqual(@as(u32, 4), try inlineSmallFunctions(a, &m, choices.limits.leaf));
    try ssa.validateModule(a, &m);

    // rec_caller kept scratch_helper out-of-line (only tiny_leaf's four 16 B temporaries inlined); mut_a hoisted 0
    // slots.
    try t.expectEqual(@as(usize, 4), mem.countScalar(ssa.Op, m.functions.items[rec_id].insts.items(.op), .stack_alloc));
    for (m.functions.items[rec_id].insts.items(.op), m.functions.items[rec_id].insts.items(.lhs)) |op, size| {
        if (op == .stack_alloc) try t.expectEqual(@as(u32, 16), size);
    }
    try t.expectEqual(@as(usize, 2), mem.countScalar(ssa.Op, m.functions.items[rec_id].insts.items(.op), .call));
    try t.expectEqual(
        @as(usize, 0),
        mem.countScalar(ssa.Op, m.functions.items[mut_a_id].insts.items(.op), .stack_alloc),
    );
    try t.expectEqual(@as(usize, 2), mem.countScalar(ssa.Op, m.functions.items[mut_a_id].insts.items(.op), .call));
    // plain_caller and entry_loop_caller both inlined scratch_helper normally.
    try t.expectEqual(@as(usize, 0), mem.countScalar(ssa.Op, m.functions.items[plain_id].insts.items(.op), .call));
    try t.expectEqual(
        @as(usize, 1),
        mem.countScalar(ssa.Op, m.functions.items[plain_id].insts.items(.op), .stack_alloc),
    );
    try t.expectEqual(@as(usize, 0), mem.countScalar(ssa.Op, m.functions.items[loop_id].insts.items(.op), .call));
    try t.expectEqual(
        @as(usize, 1),
        mem.countScalar(ssa.Op, m.functions.items[loop_id].insts.items(.op), .stack_alloc),
    );
    // rec_always inlined always_scratch (only self-call remains, 1 stack_alloc hoisted).
    try t.expectEqual(@as(usize, 1), mem.countScalar(ssa.Op, m.functions.items[rec_always_id].insts.items(.op), .call));
    try t.expectEqual(
        @as(usize, 1),
        mem.countScalar(ssa.Op, m.functions.items[rec_always_id].insts.items(.op), .stack_alloc),
    );
}

test "inliner caps large multi-block exit callees in recursive callers while preserving small and interior calls" {
    const t = testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var m: Module = .{};

    // 0: large multi-block callee (no stack_alloc, > tiny_helper_insts cost)
    var big_cfg_b = try ssa.SsaBuilder.init(a, "big_exit_helper", &.{.u64}, .u64);
    defer big_cfg_b.deinit();
    const b_entry = try big_cfg_b.createBlock();
    const b_lo = try big_cfg_b.createBlock();
    const b_hi = try big_cfg_b.createBlock();
    big_cfg_b.switchToBlock(b_entry);
    const bx = try big_cfg_b.param(0);
    var acc = bx;
    for (0..32) |_| acc = try big_cfg_b.mul(acc, try big_cfg_b.add(acc, bx));
    try big_cfg_b.branch(try big_cfg_b.cmp(.cmp_ult, acc, bx), b_lo, b_hi);
    big_cfg_b.switchToBlock(b_lo);
    try big_cfg_b.ret(acc);
    big_cfg_b.switchToBlock(b_hi);
    try big_cfg_b.ret(bx);
    const big_cfg_id = try m.addFunction(a, try big_cfg_b.finish());

    // 1: small multi-block callee (no stack_alloc, <= tiny_helper_insts cost)
    var small_cfg_b = try ssa.SsaBuilder.init(a, "small_exit_helper", &.{.u64}, .u64);
    defer small_cfg_b.deinit();
    const s_entry = try small_cfg_b.createBlock();
    const s_zero = try small_cfg_b.createBlock();
    const s_nz = try small_cfg_b.createBlock();
    small_cfg_b.switchToBlock(s_entry);
    const sx = try small_cfg_b.param(0);
    try small_cfg_b.branch(try small_cfg_b.cmp(.cmp_eq, sx, try small_cfg_b.constU64(0)), s_zero, s_nz);
    small_cfg_b.switchToBlock(s_zero);
    try small_cfg_b.ret(try small_cfg_b.constU64(1));
    small_cfg_b.switchToBlock(s_nz);
    try small_cfg_b.ret(try small_cfg_b.add(sx, sx));
    const small_cfg_id = try m.addFunction(a, try small_cfg_b.finish());

    // 2: self-recursive caller with:
    //    - exit-path call to big_exit_helper via shared return block (must be refused .cost)
    //    - exit-path call to small_exit_helper (must inline)
    //    - interior (non-exit) call to big_exit_helper before recursion (must inline)
    var rec_b = try ssa.SsaBuilder.init(a, "rec_paths", &.{.u64}, .u64);
    defer rec_b.deinit();
    const entry = try rec_b.createBlock();
    const base_big = try rec_b.createBlock();
    const check_small = try rec_b.createBlock();
    const base_small = try rec_b.createBlock();
    const step = try rec_b.createBlock();
    const exit_ret = try rec_b.createBlock();
    rec_b.switchToBlock(entry);
    const x = try rec_b.param(0);
    try rec_b.branch(try rec_b.cmp(.cmp_ult, x, try rec_b.constU64(8)), base_big, check_small);
    rec_b.switchToBlock(base_big);
    const res_big = try rec_b.call(big_cfg_id, .u64, &.{x});
    try rec_b.writeVar(0, base_big, res_big);
    try rec_b.jump(exit_ret);
    rec_b.switchToBlock(check_small);
    try rec_b.branch(try rec_b.cmp(.cmp_ult, x, try rec_b.constU64(16)), base_small, step);
    rec_b.switchToBlock(base_small);
    const res_small = try rec_b.call(small_cfg_id, .u64, &.{x});
    try rec_b.writeVar(0, base_small, res_small);
    try rec_b.jump(exit_ret);
    rec_b.switchToBlock(step);
    const mid = try rec_b.call(big_cfg_id, .u64, &.{try rec_b.sub(x, try rec_b.constU64(1))});
    const rec_res = try rec_b.call(2, .u64, &.{try rec_b.add(mid, try rec_b.constU64(1))});
    try rec_b.writeVar(0, step, rec_res);
    try rec_b.jump(exit_ret);
    rec_b.switchToBlock(exit_ret);
    try rec_b.ret(try rec_b.readVar(0, exit_ret));
    const rec_id = try m.addFunction(a, try rec_b.finish());

    // Two sites inline: small_exit_helper on exit path and big_exit_helper on interior path.
    // The exit-path call to big_exit_helper stays out-of-line alongside the recursive self-call.
    try t.expectEqual(@as(u32, 2), try inlineSmallFunctions(a, &m, choices.limits.leaf));
    try ssa.validateModule(a, &m);
    const got = &m.functions.items[rec_id];
    var kept: [2]u32 = undefined;
    var kept_n: usize = 0;
    for (got.insts.items(.op), got.insts.items(.aux)) |op, target| {
        if (op == .call) {
            kept[kept_n] = target;
            kept_n += 1;
        }
    }
    try t.expectEqual(@as(usize, 2), kept_n);
    try t.expectEqualSlices(u32, &.{ big_cfg_id, rec_id }, &kept);
}

test "inliner inlineSingle serial and parallel produce identical SSA across multiple chunks" {
    const t = testing;
    var base_arena = heap.ArenaAllocator.init(t.allocator);
    defer base_arena.deinit();
    const ba = base_arena.allocator();

    var m: Module = .{};
    // 0: single-op #[inline] leaf
    var op_b = try ssa.SsaBuilder.init(ba, "op_leaf", &.{.u64}, .u64);
    defer op_b.deinit();
    op_b.switchToBlock(try op_b.createBlock());
    try op_b.ret(try op_b.add(try op_b.param(0), try op_b.constU64(7)));
    var op_f = try op_b.finish();
    op_f.attrs.inlining = .hint;
    const op_id = try m.addFunction(ba, op_f);

    // 1: multi-op scalar #[inline] leaf (handled by nativeExpressions)
    var sc_b = try ssa.SsaBuilder.init(ba, "scalar_leaf", &.{.u64}, .u64);
    defer sc_b.deinit();
    sc_b.switchToBlock(try sc_b.createBlock());
    const sp = try sc_b.param(0);
    const s1 = try sc_b.mul(sp, try sc_b.constU64(3));
    const s2 = try sc_b.add(s1, try sc_b.constU64(11));
    try sc_b.ret(try sc_b.bitXor(s2, sp));
    var sc_f = try sc_b.finish();
    sc_f.attrs.inlining = .hint;
    const sc_id = try m.addFunction(ba, sc_f);

    // 2: #[inline(always)] forwarder to scalar_leaf
    var fw_b = try ssa.SsaBuilder.init(ba, "fwd_leaf", &.{.u64}, .u64);
    defer fw_b.deinit();
    fw_b.switchToBlock(try fw_b.createBlock());
    try fw_b.ret(try fw_b.call(sc_id, .u64, &.{try fw_b.param(0)}));
    var fw_f = try fw_b.finish();
    fw_f.attrs.inlining = .always;
    const fw_id = try m.addFunction(ba, fw_f);

    // 3: non-eligible callee
    var slow_b = try ssa.SsaBuilder.init(ba, "slow_fn", &.{.u64}, .u64);
    defer slow_b.deinit();
    slow_b.switchToBlock(try slow_b.createBlock());
    try slow_b.ret(try slow_b.add(try slow_b.param(0), try slow_b.constU64(99)));
    var slow_f = try slow_b.finish();
    slow_f.attrs.inlining = .never;
    const slow_id = try m.addFunction(ba, slow_f);

    // Fill > 1 chunk of mixed callers (calling op_id, fw_id, sc_id, slow_id).
    const callers_n = native_chunk_fns + 97;
    for (0..callers_n) |i| {
        var cb = try ssa.SsaBuilder.init(ba, "caller", &.{.u64}, .u64);
        defer cb.deinit();
        cb.switchToBlock(try cb.createBlock());
        const p = try cb.param(0);
        const a1 = try cb.call(op_id, .u64, &.{p});
        const a2 = try cb.call(if (i % 2 == 0) fw_id else sc_id, .u64, &.{a1});
        const a3 = try cb.call(slow_id, .u64, &.{a2});
        try cb.ret(try cb.add(a3, try cb.constU64(i)));
        _ = try m.addFunction(ba, try cb.finish());
    }

    var serial_arena = heap.ArenaAllocator.init(t.allocator);
    defer serial_arena.deinit();
    const serial_view = try inlineSingleWithTeam(serial_arena.allocator(), &m, null);
    try ssa.validateModule(serial_arena.allocator(), &serial_view);

    for ([_]usize{ 1, 4 }) |workers| {
        const team = try pool.WorkPool.init(t.allocator, t.io, workers);
        defer team.deinit();
        var par_arena = heap.ArenaAllocator.init(t.allocator);
        defer par_arena.deinit();
        const par_view = try inlineSingleWithTeam(par_arena.allocator(), &m, team);
        try ssa.validateModule(par_arena.allocator(), &par_view);
        try t.expectEqual(serial_view.functions.items.len, par_view.functions.items.len);
        for (serial_view.functions.items, par_view.functions.items) |*sf, *pf| {
            try t.expectEqual(ssa.digest.of(sf), ssa.digest.of(pf));
            try t.expectEqualSlices(ssa.Op, sf.insts.items(.op), pf.insts.items(.op));
            try t.expectEqualSlices(ssa.IrType, sf.insts.items(.ty), pf.insts.items(.ty));
            try t.expectEqualSlices(ssa.ValueId, sf.insts.items(.lhs), pf.insts.items(.lhs));
            try t.expectEqualSlices(ssa.ValueId, sf.insts.items(.rhs), pf.insts.items(.rhs));
            try t.expectEqualSlices(u32, sf.insts.items(.aux), pf.insts.items(.aux));
            try t.expectEqualSlices(ssa.BlockInfo, sf.blocks.items, pf.blocks.items);
            try t.expectEqualSlices(ssa.ValueId, sf.call_args.items, pf.call_args.items);
            try t.expectEqualSlices(ssa.PhiIncoming, sf.phi_incomings.items, pf.phi_incomings.items);
        }
    }
}

fn buildLinearAutoFn(a: Allocator, name: []const u8, ops_count: usize) !ssa.Function {
    var b = try ssa.SsaBuilder.init(a, name, &.{.u64}, .u64);
    defer b.deinit();
    b.switchToBlock(try b.createBlock());
    var x = try b.param(0);
    const k = try b.constU64(3);
    for (0..ops_count) |_| {
        x = try b.mul(x, k);
        x = try b.bitXor(x, k);
    }
    try b.ret(x);
    return b.finish();
}

fn buildGraphAutoFn(a: Allocator, name: []const u8, half_ops: usize) !ssa.Function {
    var b = try ssa.SsaBuilder.init(a, name, &.{.u64}, .u64);
    defer b.deinit();
    const entry = try b.createBlock();
    const left = try b.createBlock();
    const right = try b.createBlock();
    b.switchToBlock(entry);
    const x0 = try b.param(0);
    const k = try b.constU64(5);
    const cond = try b.cmp(.cmp_ne, x0, try b.constU64(0));
    try b.branch(cond, left, right);
    b.switchToBlock(left);
    var lx = x0;
    for (0..half_ops) |_| {
        lx = try b.mul(lx, k);
        lx = try b.add(lx, x0);
    }
    try b.ret(lx);
    b.switchToBlock(right);
    var rx = x0;
    for (0..half_ops) |_| {
        rx = try b.bitXor(rx, k);
        rx = try b.add(rx, x0);
    }
    try b.ret(rx);
    return b.finish();
}

test "inliner PGO inlines hot loop call sites above default leaf and graph limits while unprofiled stays out" {
    const t = testing;
    const a = t.allocator;

    // 1. Hot leaf (~244 insts > choices.limits.leaf = 155, uses = 2) inside a hot loop with callee < caller.
    for ([_]bool{ false, true }) |with_pgo| {
        var m: Module = .{};
        defer m.deinit(a);
        var leaf = try buildLinearAutoFn(a, "hot_leaf", 120);
        try t.expect(leaf.insts.len > choices.limits.leaf);
        if (with_pgo) leaf.profile_count = 2000;
        const leaf_id = try m.addFunction(a, leaf);

        // Two callers so `uses == 2` (no sole-use bonus).
        var loop_b = try ssa.SsaBuilder.init(a, "hot_loop_caller", &.{.u64}, .u64);
        defer loop_b.deinit();
        const entry = try loop_b.createBlock();
        const head = try loop_b.createBlock();
        const body = try loop_b.createBlock();
        const exit = try loop_b.createBlock();
        loop_b.switchToBlock(entry);
        const n = try loop_b.param(0);
        try loop_b.jump(head);
        loop_b.switchToBlock(head);
        try loop_b.branch(n, body, exit);
        loop_b.switchToBlock(body);
        const step = try loop_b.call(leaf_id, .u64, &.{n});
        try loop_b.branch(step, head, exit);
        loop_b.switchToBlock(exit);
        try loop_b.ret(n);
        var loop_caller = try loop_b.finish();
        if (with_pgo) loop_caller.profile_count = 5000;
        const loop_id = try m.addFunction(a, loop_caller);

        var other_b = try ssa.SsaBuilder.init(a, "other_caller", &.{.u64}, .u64);
        defer other_b.deinit();
        other_b.switchToBlock(try other_b.createBlock());
        try other_b.ret(try other_b.call(leaf_id, .u64, &.{try other_b.param(0)}));
        _ = try m.addFunction(a, try other_b.finish());

        const inlined = try inlineSmallFunctions(a, &m, choices.limits.leaf);
        try ssa.validateModule(a, &m);
        const remaining = mem.countScalar(ssa.Op, m.functions.items[loop_id].insts.items(.op), .call);
        if (with_pgo) {
            try t.expect(inlined >= 1);
            try t.expectEqual(@as(usize, 0), remaining);
        } else {
            try t.expectEqual(@as(u32, 0), inlined);
            try t.expectEqual(@as(usize, 1), remaining);
        }
    }

    // 2. Hot multi-block .auto graph (~820 insts > choices.limits.graph = 768, <= pgo_hot_body_limit = 1024).
    for ([_]bool{ false, true }) |with_pgo| {
        var m: Module = .{};
        defer m.deinit(a);
        var graph_fn = try buildGraphAutoFn(a, "hot_graph", 200);
        try t.expect(graph_fn.insts.len > choices.limits.graph);
        try t.expect(graph_fn.insts.len <= pgo_hot_body_limit);
        if (with_pgo) graph_fn.profile_count = 4000;
        const graph_id = try m.addFunction(a, graph_fn);

        var loop_b = try ssa.SsaBuilder.init(a, "graph_loop_caller", &.{.u64}, .u64);
        defer loop_b.deinit();
        const entry = try loop_b.createBlock();
        const head = try loop_b.createBlock();
        const body = try loop_b.createBlock();
        const exit = try loop_b.createBlock();
        loop_b.switchToBlock(entry);
        const n = try loop_b.param(0);
        try loop_b.jump(head);
        loop_b.switchToBlock(head);
        try loop_b.branch(n, body, exit);
        loop_b.switchToBlock(body);
        const step = try loop_b.call(graph_id, .u64, &.{n});
        try loop_b.branch(step, head, exit);
        loop_b.switchToBlock(exit);
        try loop_b.ret(n);
        var loop_caller = try loop_b.finish();
        if (with_pgo) loop_caller.profile_count = 5000;
        const loop_id = try m.addFunction(a, loop_caller);

        var other_b = try ssa.SsaBuilder.init(a, "other_graph_caller", &.{.u64}, .u64);
        defer other_b.deinit();
        other_b.switchToBlock(try other_b.createBlock());
        try other_b.ret(try other_b.call(graph_id, .u64, &.{try other_b.param(0)}));
        _ = try m.addFunction(a, try other_b.finish());

        const inlined = try inlineSmallFunctions(a, &m, choices.limits.leaf);
        try ssa.validateModule(a, &m);
        const remaining = mem.countScalar(ssa.Op, m.functions.items[loop_id].insts.items(.op), .call);
        if (with_pgo) {
            try t.expect(inlined >= 1);
            try t.expectEqual(@as(usize, 0), remaining);
        } else {
            try t.expectEqual(@as(u32, 0), inlined);
            try t.expectEqual(@as(usize, 1), remaining);
        }
    }
}

test "inliner PGO keeps cold arm and zero-count call sites out-of-line even for hot shared helpers" {
    const t = testing;
    const a = t.allocator;
    var m: Module = .{};
    defer m.deinit(a);

    // 0: hot shared helper (~44 insts, profile_count = 5000) called in BOTH hot arm and cold arm.
    var shared = try buildLinearAutoFn(a, "shared_hot", 20);
    shared.profile_count = 5000;
    const shared_id = try m.addFunction(a, shared);

    // 1: emitted zero-sample cold handler (profile_cold = true, non-tiny).
    var cold_sink = try buildLinearAutoFn(a, "cold_sink", 20);
    cold_sink.attrs.cold = true;
    cold_sink.profile_cold = true;
    const cold_sink_id = try m.addFunction(a, cold_sink);

    // 2: unmeasured previously-inlined non-cold helper (profile_count = 0, !attrs.cold) in a normal arm.
    const unmeasured = try buildLinearAutoFn(a, "unmeasured_mid", 20);
    const unmeasured_id = try m.addFunction(a, unmeasured);

    // 3: hot caller: hot_arm calls shared + unmeasured; cold_arm calls shared then cold_sink.
    var cb = try ssa.SsaBuilder.init(a, "mixed_arms", &.{.u64}, .u64);
    defer cb.deinit();
    const entry = try cb.createBlock();
    const hot_arm = try cb.createBlock();
    const cold_prep = try cb.createBlock();
    const cold_arm = try cb.createBlock();
    const join = try cb.createBlock();
    cb.switchToBlock(entry);
    const x = try cb.param(0);
    try cb.branch(x, hot_arm, cold_prep);
    cb.switchToBlock(hot_arm);
    const h1 = try cb.call(shared_id, .u64, &.{x});
    const h2 = try cb.call(unmeasured_id, .u64, &.{h1});
    try cb.writeVar(0, hot_arm, h2);
    try cb.jump(join);
    cb.switchToBlock(cold_prep);
    const c1 = try cb.call(shared_id, .u64, &.{x});
    try cb.jump(cold_arm);
    cb.switchToBlock(cold_arm);
    const c2 = try cb.call(cold_sink_id, .u64, &.{c1});
    try cb.writeVar(0, cold_arm, c2);
    try cb.jump(join);
    cb.switchToBlock(join);
    try cb.ret(try cb.readVar(0, join));
    var caller = try cb.finish();
    caller.profile_count = 5000;
    const caller_id = try m.addFunction(a, caller);

    // Keep extra uses so none of the callees get sole-use 0-growth bypass.
    var pin_b = try ssa.SsaBuilder.init(a, "pin_uses", &.{.u64}, .u64);
    defer pin_b.deinit();
    pin_b.switchToBlock(try pin_b.createBlock());
    const px = try pin_b.param(0);
    const p1 = try pin_b.call(shared_id, .u64, &.{px});
    const p2 = try pin_b.call(unmeasured_id, .u64, &.{p1});
    try pin_b.ret(try pin_b.call(cold_sink_id, .u64, &.{p2}));
    var pin_fn = try pin_b.finish();
    pin_fn.attrs.cold = true;
    pin_fn.profile_cold = true;
    _ = try m.addFunction(a, pin_fn);

    _ = try inlineSmallFunctions(a, &m, choices.limits.leaf);
    try ssa.validateModule(a, &m);

    const got = &m.functions.items[caller_id];
    var kept_shared: usize = 0;
    var kept_cold_sink: usize = 0;
    var kept_unmeasured: usize = 0;
    for (got.insts.items(.op), got.insts.items(.aux)) |op, target| {
        if (op != .call) continue;
        if (target == shared_id) kept_shared += 1;
        if (target == cold_sink_id) kept_cold_sink += 1;
        if (target == unmeasured_id) kept_unmeasured += 1;
    }
    // `shared_hot` inlined in hot_arm (0 remaining there) but stayed out-of-line in cold_prep (1 remaining).
    try t.expectEqual(@as(usize, 1), kept_shared);
    // `cold_sink` stayed out-of-line; unmeasured non-cold helper in hot_arm inlined cleanly.
    try t.expectEqual(@as(usize, 1), kept_cold_sink);
    try t.expectEqual(@as(usize, 0), kept_unmeasured);

    // Also verify profile-skewed cool arm (`site_freq < once / 8`) throttles .auto inlining.
    const any_call_site = mem.findScalar(ssa.Op, got.insts.items(.op), .call).?;
    const cool_d = why_inlined(.{
        .caller = got,
        .site = any_call_site,
        .callee = &m.functions.items[unmeasured_id],
        .uses = 2,
        .limit = choices.limits.leaf,
        .available = choices.limits.caller,
        .program = choices.limits.caller,
        .room = normal_caller_limit,
        .raw = m.functions.items[unmeasured_id].insts.len,
        .any_profile = true,
        .site_freq = pgo_cool_site_freq - 1,
        .site_cold = false,
    });
    try t.expectEqual(@as(?call_graph.Refusal, .cost), cool_d.refused);
}

test "inliner PGO prioritizes hot loop call sites over earlier warm sites under tight caller budget" {
    const t = testing;
    const a = t.allocator;

    for ([_]bool{ false, true }) |with_pgo| {
        var m: Module = .{};
        defer m.deinit(a);

        // 0: earlier warm callee (~64 insts)
        var warm_fn = try buildLinearAutoFn(a, "warm_fn", 30);
        if (with_pgo) warm_fn.profile_count = 50;
        const warm_id = try m.addFunction(a, warm_fn);

        // 1: later hot loop callee (~64 insts)
        var hot_fn = try buildLinearAutoFn(a, "hot_fn", 30);
        if (with_pgo) hot_fn.profile_count = 5000;
        const hot_id = try m.addFunction(a, hot_fn);

        // 2: caller calls warm_fn in entry BEFORE calling hot_fn inside a loop.
        var cb = try ssa.SsaBuilder.init(a, "budget_caller", &.{.u64}, .u64);
        defer cb.deinit();
        const entry = try cb.createBlock();
        const head = try cb.createBlock();
        const body = try cb.createBlock();
        const exit = try cb.createBlock();
        cb.switchToBlock(entry);
        const x = try cb.param(0);
        const w = try cb.call(warm_id, .u64, &.{x});
        try cb.jump(head);
        cb.switchToBlock(head);
        try cb.branch(w, body, exit);
        cb.switchToBlock(body);
        const h = try cb.call(hot_id, .u64, &.{w});
        try cb.branch(h, head, exit);
        cb.switchToBlock(exit);
        try cb.ret(w);
        var caller = try cb.finish();
        if (with_pgo) caller.profile_count = 5000;
        const caller_id = try m.addFunction(a, caller);

        // Extra cold caller so both callees have uses == 2.
        var pin_b = try ssa.SsaBuilder.init(a, "pin", &.{.u64}, .u64);
        defer pin_b.deinit();
        pin_b.switchToBlock(try pin_b.createBlock());
        const px = try pin_b.param(0);
        try pin_b.ret(try pin_b.call(hot_id, .u64, &.{try pin_b.call(warm_id, .u64, &.{px})}));
        var pin_fn = try pin_b.finish();
        pin_fn.attrs.cold = true;
        _ = try m.addFunction(a, pin_fn);

        // Tight caller budget: enough for exactly ONE ~60-cost callee, not both.
        var work = try call_graph.Work.init(a, m.functions.items.len);
        defer {
            work.leaves.deinit(a);
            a.free(work.active);
            a.free(work.remaining);
            a.free(work.graphs);
            for (work.edges) |*e| e.deinit(a);
            a.free(work.edges);
            a.free(work.edges_ready);
        }
        work.remaining[caller_id] = 80;
        const inlined = try inlineActive(a, &m, choices.limits.leaf, null, false, null, &work);
        try ssa.validateModule(a, &m);
        try t.expectEqual(@as(u32, 1), inlined);

        const got = &m.functions.items[caller_id];
        var kept_warm: usize = 0;
        var kept_hot: usize = 0;
        for (got.insts.items(.op), got.insts.items(.aux)) |op, target| {
            if (op != .call) continue;
            if (target == warm_id) kept_warm += 1;
            if (target == hot_id) kept_hot += 1;
        }
        if (with_pgo) {
            try t.expectEqual(@as(usize, 0), kept_hot);
            try t.expectEqual(@as(usize, 1), kept_warm);
        } else {
            try t.expectEqual(@as(usize, 1), kept_hot);
            try t.expectEqual(@as(usize, 0), kept_warm);
        }
    }
}

test "inliner PGO output is deterministic across serial and parallel execution" {
    const t = testing;
    const buildMod = struct {
        fn make(a: Allocator) !Module {
            var m: Module = .{};
            var hot_a = try buildLinearAutoFn(a, "hot_a", 100);
            hot_a.profile_count = 4000;
            const hot_a_id = try m.addFunction(a, hot_a);

            var hot_b = try buildLinearAutoFn(a, "hot_b", 20);
            hot_b.profile_count = 6000;
            const hot_b_id = try m.addFunction(a, hot_b);

            var cold_c = try buildLinearAutoFn(a, "cold_c", 20);
            cold_c.attrs.cold = true;
            cold_c.profile_cold = true;
            const cold_c_id = try m.addFunction(a, cold_c);

            for (0..16) |k| {
                var cb = try ssa.SsaBuilder.init(a, "worker", &.{.u64}, .u64);
                defer cb.deinit();
                const entry = try cb.createBlock();
                const loop = try cb.createBlock();
                const cold_arm = try cb.createBlock();
                const exit = try cb.createBlock();
                cb.switchToBlock(entry);
                const x = try cb.param(0);
                try cb.branch(x, loop, cold_arm);
                cb.switchToBlock(loop);
                const a1 = try cb.call(hot_a_id, .u64, &.{x});
                const b1 = try cb.call(hot_b_id, .u64, &.{a1});
                try cb.branch(b1, loop, exit);
                cb.switchToBlock(cold_arm);
                _ = try cb.call(cold_c_id, .u64, &.{x});
                try cb.jump(exit);
                cb.switchToBlock(exit);
                try cb.ret(try cb.add(x, try cb.constU64(k)));
                var f = try cb.finish();
                f.profile_count = 5000 - @as(u64, @intCast(k)) * 100;
                _ = try m.addFunction(a, f);
            }
            return m;
        }
    }.make;

    const team = try pool.WorkPool.init(t.allocator, t.io, 4);
    defer team.deinit();
    for ([_]bool{ true, false }) |specialize| {
        var serial_arena = heap.ArenaAllocator.init(t.allocator);
        defer serial_arena.deinit();
        var serial_m = try buildMod(serial_arena.allocator());
        _ = try inlineActive(serial_arena.allocator(), &serial_m, choices.limits.leaf, null, specialize, null, null);
        try ssa.validateModule(serial_arena.allocator(), &serial_m);

        var par_arena = heap.ArenaAllocator.init(t.allocator);
        defer par_arena.deinit();
        var par_m = try buildMod(par_arena.allocator());
        _ = try inlineActive(par_arena.allocator(), &par_m, choices.limits.leaf, null, specialize, team, null);
        try ssa.validateModule(par_arena.allocator(), &par_m);

        try t.expectEqual(serial_m.functions.items.len, par_m.functions.items.len);
        for (serial_m.functions.items, par_m.functions.items) |*sf, *pf| {
            try t.expectEqual(ssa.digest.of(sf), ssa.digest.of(pf));
        }
    }
}

test "inliner nativeExpressions compacts tiny marked scalar, branch, and pair leaves deterministically" {
    const t = testing;
    const buildMod = struct {
        fn make(a: Allocator) !Module {
            var m: Module = .{};

            // 0: stack-wrapped #[inline] scalar leaf (`param -> stack_alloc -> store64 -> load64 -> jump -> ret`).
            var wrap_b = try ssa.SsaBuilder.init(a, "wrap_id", &.{.u64}, .u64);
            defer wrap_b.deinit();
            const w0 = try wrap_b.createBlock();
            const w1 = try wrap_b.createBlock();
            wrap_b.switchToBlock(w0);
            const wp = try wrap_b.param(0);
            const wslot = try wrap_b.stackAlloc(8, 8);
            try wrap_b.store64(wslot, wp, 0);
            const wld = try wrap_b.load64(wslot, 0);
            try wrap_b.jump(w1);
            wrap_b.switchToBlock(w1);
            try wrap_b.ret(wld);
            var wrap_fn = try wrap_b.finish();
            wrap_fn.attrs.inlining = .hint;
            const wrap_id = try m.addFunction(a, wrap_fn);

            // 1: constant-branch multi-block #[inline(always)] leaf (`0 ^ 1 == 1 -> branch -> ret 1`).
            var br_b = try ssa.SsaBuilder.init(a, "const_flag", &.{}, .u64);
            defer br_b.deinit();
            const b0 = try br_b.createBlock();
            const b1 = try br_b.createBlock();
            const b2 = try br_b.createBlock();
            const b3 = try br_b.createBlock();
            br_b.switchToBlock(b0);
            const flag_slot = try br_b.stackAlloc(8, 8);
            const c0 = try br_b.constU64(0);
            const c1 = try br_b.constU64(1);
            try br_b.store64(flag_slot, c0, 0);
            const x = try br_b.bitXor(c0, c1);
            try br_b.jump(b3);
            br_b.switchToBlock(b1);
            const one = try br_b.constU64(1);
            try br_b.store64(flag_slot, one, 0);
            try br_b.jump(b2);
            br_b.switchToBlock(b2);
            const res = try br_b.load64(flag_slot, 0);
            try br_b.ret(res);
            br_b.switchToBlock(b3);
            const eq = try br_b.cmp(.cmp_eq, x, c1);
            try br_b.branch(eq, b1, b2);
            var br_fn = try br_b.finish();
            br_fn.attrs.inlining = .always;
            const br_id = try m.addFunction(a, br_fn);

            // 2: #[inline] pair64 leaf with a local temporary stack_alloc before storing into the pair slot.
            var pair_b = try ssa.SsaBuilder.init(a, "make_pair", &.{ .u64, .u64 }, .pair64);
            defer pair_b.deinit();
            const p0 = try pair_b.createBlock();
            pair_b.switchToBlock(p0);
            const pa = try pair_b.param(0);
            const pb = try pair_b.param(1);
            const tmp = try pair_b.stackAlloc(8, 8);
            try pair_b.store64(tmp, pa, 0);
            const pa2 = try pair_b.load64(tmp, 0);
            const out_slot = try pair_b.stackAlloc(16, 8);
            try pair_b.store64(out_slot, pa2, 0);
            try pair_b.store64(out_slot, pb, 8);
            try pair_b.ret(out_slot);
            var pair_fn = try pair_b.finish();
            pair_fn.attrs.inlining = .hint;
            const pair_id = try m.addFunction(a, pair_fn);

            // 3+: enough callers to trigger parallel team execution (>= team_min).
            for (0..32) |_| {
                var cb = try ssa.SsaBuilder.init(a, "caller", &.{.u64}, .u64);
                defer cb.deinit();
                const entry = try cb.createBlock();
                cb.switchToBlock(entry);
                const arg = try cb.param(0);
                const v0 = try cb.call(wrap_id, .u64, &.{arg});
                const v1 = try cb.call(br_id, .u64, &.{});
                const pslot = try cb.stackAlloc(16, 8);
                _ = try cb.call(pair_id, .pair64, &.{ pslot, v0, v1 });
                const lo = try cb.load64(pslot, 0);
                const hi = try cb.load64(pslot, 8);
                try cb.ret(try cb.add(lo, hi));
                _ = try m.addFunction(a, try cb.finish());
            }
            return m;
        }
    }.make;

    const team = try pool.WorkPool.init(t.allocator, t.io, 4);
    defer team.deinit();

    var serial_arena = heap.ArenaAllocator.init(t.allocator);
    defer serial_arena.deinit();
    const s_in = try buildMod(serial_arena.allocator());
    var s_out = try inlineSingleWithTeam(serial_arena.allocator(), &s_in, null);
    try ssa.validateModule(serial_arena.allocator(), &s_out);

    var par_arena = heap.ArenaAllocator.init(t.allocator);
    defer par_arena.deinit();
    const p_in = try buildMod(par_arena.allocator());
    var p_out = try inlineSingleWithTeam(par_arena.allocator(), &p_in, team);
    try ssa.validateModule(par_arena.allocator(), &p_out);

    try t.expectEqual(s_out.functions.items.len, p_out.functions.items.len);
    for (s_out.functions.items[3..], p_out.functions.items[3..]) |*sf, *pf| {
        try t.expectEqual(@as(?usize, null), mem.findScalar(ssa.Op, sf.insts.items(.op), .call));
        try t.expectEqual(ssa.digest.of(sf), ssa.digest.of(pf));
    }

    // Regression: forwarding `store64(slot, ptr) -> load64(u64, slot) -> u64_to_f64` must preserve integer type
    // via `.reinterpret` so SSA validation passes, and `Known` copies must survive tiny-leaf compaction.
    var reg_arena = heap.ArenaAllocator.init(t.allocator);
    defer reg_arena.deinit();
    const ra = reg_arena.allocator();
    var rm: Module = .{};

    var pf_b = try ssa.SsaBuilder.init(ra, "ptr_to_f64", &.{.ptr}, .f64);
    defer pf_b.deinit();
    pf_b.switchToBlock(try pf_b.createBlock());
    const pp = try pf_b.param(0);
    const psl = try pf_b.stackAlloc(8, 8);
    try pf_b.store64(psl, pp, 0);
    const bits = try pf_b.load64(psl, 0);
    try pf_b.ret(try pf_b.convertFloat(bits, .f64, false));
    var pf_fn = try pf_b.finish();
    pf_fn.attrs.inlining = .hint;
    const pf_id = try rm.addFunction(ra, pf_fn);

    var kn_b = try ssa.SsaBuilder.init(ra, "known_nz", &.{.u64}, .u64);
    defer kn_b.deinit();
    kn_b.switchToBlock(try kn_b.createBlock());
    const kp = try kn_b.param(0);
    const ksl = try kn_b.stackAlloc(8, 8);
    try kn_b.store64(ksl, kp, 0);
    const kld = try kn_b.load64(ksl, 0);
    const kcopy = try kn_b.know(kld, .{ .nonzero = true });
    try kn_b.ret(kcopy);
    var kn_fn = try kn_b.finish();
    kn_fn.attrs.inlining = .hint;
    const kn_id = try rm.addFunction(ra, kn_fn);

    // Multi-block mixed `.ptr` and `.u64` stores across a constant branch -> `mem2reg` `.u64` phi -> `cfg.simplify`
    // copy -> `scalar.copy` must preserve `.reinterpret` before `u64_to_f64`.
    var mb_b = try ssa.SsaBuilder.init(ra, "branch_ptr_to_f64", &.{ .ptr, .u64 }, .f64);
    defer mb_b.deinit();
    const m0 = try mb_b.createBlock();
    const m1 = try mb_b.createBlock();
    const m2 = try mb_b.createBlock();
    const m3 = try mb_b.createBlock();
    mb_b.switchToBlock(m0);
    const mp = try mb_b.param(0);
    const mu = try mb_b.param(1);
    const msl = try mb_b.stackAlloc(8, 8);
    const cond = try mb_b.cmp(.cmp_eq, try mb_b.constU64(1), try mb_b.constU64(1));
    try mb_b.branch(cond, m1, m2);
    mb_b.switchToBlock(m1);
    try mb_b.store64(msl, mp, 0);
    try mb_b.jump(m3);
    mb_b.switchToBlock(m2);
    try mb_b.store64(msl, mu, 0);
    try mb_b.jump(m3);
    mb_b.switchToBlock(m3);
    const mbits = try mb_b.load64(msl, 0);
    try mb_b.ret(try mb_b.convertFloat(mbits, .f64, false));
    var mb_fn = try mb_b.finish();
    mb_fn.attrs.inlining = .hint;
    const mb_id = try rm.addFunction(ra, mb_fn);

    // Arithmetic identity (`add(ptr, 0)`) producing `.u64` before `u64_to_f64` must preserve `.reinterpret`.
    var add0_b = try ssa.SsaBuilder.init(ra, "add_ptr_zero_to_f64", &.{.ptr}, .f64);
    defer add0_b.deinit();
    add0_b.switchToBlock(try add0_b.createBlock());
    const ap = try add0_b.param(0);
    const asl = try add0_b.stackAlloc(8, 8);
    try add0_b.store64(asl, try add0_b.constU64(0), 0);
    const azero = try add0_b.load64(asl, 0);
    const asum = try add0_b.add(ap, azero);
    try add0_b.ret(try add0_b.convertFloat(asum, .f64, false));
    var add0_fn = try add0_b.finish();
    add0_fn.attrs.inlining = .hint;
    const add0_id = try rm.addFunction(ra, add0_fn);

    var rc_b = try ssa.SsaBuilder.init(ra, "caller_reg", &.{ .ptr, .u64 }, .f64);
    defer rc_b.deinit();
    rc_b.switchToBlock(try rc_b.createBlock());
    const r0 = try rc_b.param(0);
    const r1 = try rc_b.param(1);
    const fval = try rc_b.call(pf_id, .f64, &.{r0});
    const mval = try rc_b.call(mb_id, .f64, &.{ r0, r1 });
    const aval = try rc_b.call(add0_id, .f64, &.{r0});
    const kval = try rc_b.call(kn_id, .u64, &.{r1});
    try rc_b.ret(try rc_b.fadd(
        try rc_b.fadd(try rc_b.fadd(fval, mval), aval),
        try rc_b.convertFloat(kval, .f64, false),
    ));
    const rc_id = try rm.addFunction(ra, try rc_b.finish());

    var r_out = try inlineSingleWithTeam(ra, &rm, null);
    try ssa.validateModule(ra, &r_out);
    const rc_got = &r_out.functions.items[rc_id];
    try t.expectEqual(@as(?usize, null), mem.findScalar(ssa.Op, rc_got.insts.items(.op), .call));
    var saw_known = false;
    for (0..rc_got.insts.len) |i| {
        const inst = rc_got.insts.get(i);
        if (inst.op == .copy and ssa.Known.decode(inst) != null) saw_known = true;
    }
    try t.expect(saw_known);
}

test "inliner nativeExpressions collapses tuple-unpacking always forwarders and five-layer wrapper chains" {
    const t = testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var m: Module = .{};

    // 0: non-inlined target taking 3 args (`env, a, b -> (a * 3 + b) + env`, non-commutative in a/b).
    var target_b = try ssa.SsaBuilder.init(a, "closure_body", &.{ .u64, .u64, .u64 }, .u64);
    defer target_b.deinit();
    target_b.switchToBlock(try target_b.createBlock());
    const t0 = try target_b.param(0);
    const t1 = try target_b.param(1);
    const t2 = try target_b.param(2);
    const t3 = try target_b.mul(t1, try target_b.constU64(3));
    try target_b.ret(try target_b.add(try target_b.add(t3, t2), t0));
    var target_fn = try target_b.finish();
    target_fn.attrs.inlining = .never;
    const target_id = try m.addFunction(a, target_fn);

    // 1: #[inline(always)] closure-shim forwarder unpacking a 2-field tuple pointer before calling target.
    var shim_b = try ssa.SsaBuilder.init(a, "call_mut_shim", &.{ .ptr, .ptr }, .u64);
    defer shim_b.deinit();
    shim_b.switchToBlock(try shim_b.createBlock());
    const s_env_ptr = try shim_b.param(0);
    const s_args_ptr = try shim_b.param(1);
    const s_env = try shim_b.load64(s_env_ptr, 0);
    const s_a = try shim_b.load64(s_args_ptr, 0);
    const s_b = try shim_b.load64(s_args_ptr, 8);
    try shim_b.ret(try shim_b.call(target_id, .u64, &.{ s_env, s_a, s_b }));
    var shim_fn = try shim_b.finish();
    shim_fn.attrs.inlining = .always;
    const shim_id = try m.addFunction(a, shim_fn);

    // 2..6: 5-layer #[inline] scalar wrapper chain (`l0 -> l1 -> l2 -> l3 -> l4`).
    var prev_id: u32 = undefined;
    for (0..5) |layer| {
        var lb = try ssa.SsaBuilder.init(a, "layer", &.{.u64}, .u64);
        defer lb.deinit();
        lb.switchToBlock(try lb.createBlock());
        const lp = try lb.param(0);
        if (layer == 0) {
            try lb.ret(try lb.add(lp, try lb.constU64(1)));
        } else {
            try lb.ret(try lb.call(prev_id, .u64, &.{lp}));
        }
        var lf = try lb.finish();
        lf.attrs.inlining = .hint;
        prev_id = try m.addFunction(a, lf);
    }
    const top_layer_id = prev_id;

    // 7: caller invokes the 5-layer chain and the tuple-unpacking call shim.
    var cb = try ssa.SsaBuilder.init(a, "caller", &.{ .ptr, .u64, .u64 }, .u64);
    defer cb.deinit();
    cb.switchToBlock(try cb.createBlock());
    const c_env = try cb.param(0);
    const c_x = try cb.param(1);
    const c_y = try cb.param(2);
    const x1 = try cb.call(top_layer_id, .u64, &.{c_x});
    const tuple = try cb.stackAlloc(16, 8);
    try cb.store64(tuple, x1, 0);
    try cb.store64(tuple, c_y, 8);
    const out = try cb.call(shim_id, .u64, &.{ c_env, tuple });
    try cb.ret(out);
    const caller_id = try m.addFunction(a, try cb.finish());

    // 8: caller invoking the 3-load forwarder 50 times must respect `native_scalar_growth_limit` (`50 * 3 > 128`).
    var cap_b = try ssa.SsaBuilder.init(a, "caller_cap", &.{ .ptr, .ptr }, .u64);
    defer cap_b.deinit();
    cap_b.switchToBlock(try cap_b.createBlock());
    const cap_env = try cap_b.param(0);
    const cap_args = try cap_b.param(1);
    var acc = try cap_b.constU64(0);
    for (0..50) |_| {
        const one = try cap_b.call(shim_id, .u64, &.{ cap_env, cap_args });
        acc = try cap_b.add(acc, one);
    }
    try cap_b.ret(acc);
    const cap_id = try m.addFunction(a, try cap_b.finish());

    var res = try inlineSingleWithTeam(a, &m, null);
    try ssa.validateModule(a, &res);

    // The 5-layer chain and the tuple-unpacking shim must all inline, leaving only the direct call to `target_id`.
    const caller = &res.functions.items[caller_id];
    var call_count: usize = 0;
    for (caller.insts.items(.op), caller.insts.items(.aux)) |op, aux| {
        if (op == .call) {
            call_count += 1;
            try t.expectEqual(target_id, aux);
        }
    }
    try t.expectEqual(@as(usize, 1), call_count);

    // Budget cap: 3 extra ops/site -> floor(128 / 3) = 42 inlined to `target_id`, remaining 8 stay calls to `shim_id`.
    const capped = &res.functions.items[cap_id];
    var inlined_sites: usize = 0;
    var kept_shims: usize = 0;
    for (capped.insts.items(.op), capped.insts.items(.aux)) |op, aux| {
        if (op == .call) {
            if (aux == target_id) inlined_sites += 1 else if (aux == shim_id) kept_shims += 1;
        }
    }
    try t.expectEqual(@as(usize, 42), inlined_sites);
    try t.expectEqual(@as(usize, 8), kept_shims);
}

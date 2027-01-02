//! The passes over a module: every function by itself, then what looks across calls, until nothing changes.
const std = @import("std");
const Allocator = std.mem.Allocator;
const ssa = @import("../ssa/mod.zig");
const Function = ssa.Function;
const Module = ssa.Module;
const Trace = @import("../explain.zig").Trace;
const cfg = @import("cfg.zig");
const pipeline = @import("pipeline.zig");
const runs = @import("../passes.zig").runs;
const Before = @import("honest.zig").Before;
const inlineActive = inliner.inlineActive;
const inlineActiveTracked = inliner.inlineActiveTracked;
const cross_round = @import("cross_round.zig");
const heap = std.heap;
const mem = std.mem;
const effects = @import("effects.zig");
const stack_coloring = @import("stack_coloring.zig");
const inliner = @import("inliner.zig");
/// Specialized functions and at most one shared byte comparison.
pub const max_clones = @import("specialize.zig").max_clones + 1;
const choices = @import("choices.zig");
const OptStats = pipeline.OptStats;
pub const CrossRoundStore = cross_round.Store;

/// Whoever keeps optimized functions from one build to the next. What it gives for a function has to be what the
/// passes would make of it, so its key has all that they read: the body, the facts on its callees and `layout`.
pub const Kept = struct {
    pub const Stage = union(enum) { round: usize, final };
    pub const Hit = enum { miss, unchanged, changed };

    context: *anyopaque,
    calls: *const struct {
        /// Before the workers of a round start.
        open: *const fn (
            *anyopaque,
            stage: Stage,
            *const Module,
            ssa.CalleeFacts,
            []const u64,
            layout: bool,
            settled: ?[]const bool,
            team: ?*ssa.jobs.Team,
        ) anyerror!void,
        /// From any worker, once for each function. Returns whether a cached result was applied and whether `f`
        /// changed.
        take: *const fn (*anyopaque, Allocator, Allocator, function: usize, f: *Function, borrowed: bool) anyerror!Hit,
        /// After the last worker, unless one failed. `unchanged[i]` marks functions left identical by this round.
        close: *const fn (*anyopaque, *const Module, unchanged: []const bool) anyerror!void,
    },
    cross_round: ?CrossRoundStore = null,
};

pub const OptimizeOptions = struct {
    /// The columns belong to someone else, so the first change to a function copies them.
    borrowed: bool = false,
    kept: ?Kept = null,
    level: pipeline.OptLevel = .release,
    jobs: u32 = 0,
    hot_cold_layout: bool = true,
    /// The code generator takes vectors as values.
    vectors: bool = true,
};

const Round = struct {
    kept: ?Kept = null,
    stage: Kept.Stage = .{ .round = 0 },
    layout: bool = false,
    borrowed: bool = false,
    /// Nothing looks at a division after this round.
    last: bool = true,
    vectors: bool = true,
    /// An earlier round left these functions as they are, and only their loops have to be looked at.
    settled: ?[]const bool = null,
    effects_cache: ?*effects.Cache = null,
    effects_dirty: ?[]bool = null,
    effects_restrict: ?[]const bool = null,
};

const Goal = enum { dev, build, release, compact };

/// Whether two function bodies have identical instructions, CFG blocks, preds, phis, and call args.
fn sameBody(x: *const Function, y: *const Function) bool {
    if (x.insts.len != y.insts.len) return false;
    inline for (.{ .op, .ty, .lhs, .rhs, .aux }) |field| {
        if (!mem.eql(@TypeOf(x.insts.items(field)[0]), x.insts.items(field), y.insts.items(field))) return false;
    }
    inline for (.{ "blocks", "block_preds", "phi_incomings", "call_args" }) |field| {
        if (!mem.eql(u8, mem.sliceAsBytes(@field(x, field).items), mem.sliceAsBytes(@field(y, field).items))) {
            return false;
        }
    }
    return true;
}

/// Whether two functions have identical metadata and body columns.
fn sameFunction(x: *const Function, y: *const Function) bool {
    return x.param_noalias_mask == y.param_noalias_mask and
        std.meta.eql(x.attrs, y.attrs) and
        x.param_count == y.param_count and
        mem.eql(ssa.IrType, x.param_types[0..x.param_count], y.param_types[0..y.param_count]) and
        x.ret_type == y.ret_type and
        x.convention == y.convention and
        x.system_heap == y.system_heap and
        sameBody(x, y);
}

/// One round over the functions that `modified` marks, each by itself.
fn each(
    comptime goal: Goal,
    allocator: Allocator,
    module: *Module,
    modified: ?[]const bool,
    team: ?*ssa.jobs.Team,
    round: Round,
) !OptStats {
    const Batch = struct {
        module: *Module,
        callees: ssa.CalleeFacts,
        callee_counts: []const u64,
        output: ssa.jobs.Output,
        work_arenas: []heap.ArenaAllocator,
        stats: []OptStats,
        body_changed: []bool,
        unchanged: []bool,
        failed: ssa.jobs.First(anyerror),
        round: Round,

        fn run(self: *@This(), i: usize, lane: usize, scratch: *ssa.jobs.Scratch) void {
            if (self.failed.skips(i)) return;
            self.function(i, lane, scratch) catch |err| self.failed.put(lane, i, err);
        }

        fn function(self: *@This(), i: usize, lane: usize, scratch: *ssa.jobs.Scratch) !void {
            const f = &self.module.functions.items[i];
            const output = self.output.lane(lane);
            const trace = Trace.at(self.module.traces, i);
            if (self.round.kept) |kept| {
                switch (try kept.calls.take(kept.context, output, scratch.allocator(), i, f, self.round.borrowed)) {
                    .miss => {},
                    .unchanged => return,
                    .changed => {
                        self.body_changed[i] = true;
                        return;
                    },
                }
            }
            if (goal == .compact) {
                self.body_changed[i] = true;
                return pipeline.compact(output, f, scratch.allocator(), trace);
            }
            if (f.insts.len == 0 or f.blocks.items.len == 0) return;
            // Isolate intermediate pass rebuilds in a per-lane arena so only the final function
            // body enters the module arena.
            const work = &self.work_arenas[lane];
            defer _ = work.reset(.{ .retain_with_limit = @import("../../fast/arena.zig").scratch_kept });
            const work_a = work.allocator();
            var copy = try f.clone(work_a);
            if (goal == .build) {
                try pipeline.optimizeBuildFunc(work_a, &copy, scratch.allocator(), trace);
                if (!sameBody(f, &copy)) {
                    self.body_changed[i] = true;
                    const fresh = try copy.clone(output);
                    if (!self.round.borrowed) f.deinit(output);
                    f.* = fresh;
                }
                return;
            }
            const level = if (goal == .dev) .dev else .release;
            self.stats[lane].merge(try pipeline.optimize(
                level,
                work_a,
                &copy,
                scratch,
                self.callees,
                .{
                    .layout = self.round.layout,
                    .last = self.round.last,
                    .vectors = self.round.vectors,
                    .settled = if (self.round.settled) |s| s[i] else false,
                    .module = self.module,
                    .callee_counts = self.callee_counts,
                },
                trace,
            ));
            if (sameFunction(f, &copy)) {
                self.unchanged[i] = true;
                if (self.round.borrowed) {
                    f.* = try copy.clone(output);
                }
            } else if (!self.round.borrowed and sameBody(f, &copy)) {
                self.body_changed[i] = true;
                const kept_insts = f.insts;
                const kept_blocks = f.blocks;
                const kept_preds = f.block_preds;
                const kept_phis = f.phi_incomings;
                const kept_args = f.call_args;
                f.* = copy;
                f.insts = kept_insts;
                f.blocks = kept_blocks;
                f.block_preds = kept_preds;
                f.phi_incomings = kept_phis;
                f.call_args = kept_args;
            } else {
                self.body_changed[i] = true;
                const fresh = try copy.clone(output);
                if (!self.round.borrowed) f.deinit(output);
                f.* = fresh;
            }
        }
    };
    const order = try allocator.alloc(usize, module.functions.items.len);
    defer allocator.free(order);
    var n: usize = 0;
    for (module.functions.items, 0..) |*f, i| {
        if (modified) |mask| if (!mask[i]) continue;
        if (f.absent()) continue;
        // A constant or a call of nothing cannot get smaller.
        if (goal == .compact and f.insts.len < 5) continue;
        if (choices.sleeps(i)) continue;
        order[n] = i;
        n += 1;
    }
    if (n == 0) return .{};
    const workers = if (n < ssa.jobs.team_min) null else team;
    const lane_count = ssa.jobs.lanes(workers);
    const stats = try allocator.alloc(OptStats, lane_count);
    defer allocator.free(stats);
    @memset(stats, .{});
    var arena = heap.ArenaAllocator.init(heap.smp_allocator);
    defer arena.deinit();
    const work_arenas = try arena.allocator().alloc(heap.ArenaAllocator, lane_count);
    for (work_arenas) |*w| w.* = .init(heap.smp_allocator);
    defer for (work_arenas) |*w| w.deinit();
    // Before any worker replaces a function.
    const callees: ssa.CalleeFacts = if (goal == .compact or goal == .build)
        &.{}
    else if (round.effects_cache) |ec| blk: {
        const res = try ec.refreshRestricted(module, round.effects_dirty, round.effects_restrict, team);
        if (round.effects_dirty) |ed| @memset(ed[0..@min(ed.len, module.functions.items.len)], false);
        break :blk res;
    } else try effects.infer(arena.allocator(), module);
    var any_profile = false;
    if (goal != .compact and goal != .build) {
        for (module.functions.items) |*f| {
            if (f.profile_count != 0) {
                any_profile = true;
                break;
            }
        }
    }
    const callee_counts: []const u64 = if (any_profile) blk: {
        const counts = try arena.allocator().alloc(u64, module.functions.items.len);
        for (module.functions.items, counts) |*f, *slot| slot.* = f.profile_count;
        break :blk counts;
    } else &.{};
    if (round.kept) |kept| try kept.calls.open(
        kept.context,
        round.stage,
        module,
        callees,
        callee_counts,
        round.layout,
        round.settled,
        team,
    );
    const body_changed = try arena.allocator().alloc(bool, module.functions.items.len);
    @memset(body_changed, false);
    const unchanged = try arena.allocator().alloc(bool, module.functions.items.len);
    @memset(unchanged, false);
    var batch: Batch = .{
        .module = module,
        .callees = callees,
        .callee_counts = callee_counts,
        .output = .{ .child = allocator },
        .work_arenas = work_arenas,
        .stats = stats,
        .body_changed = body_changed,
        .unchanged = unchanged,
        .failed = try .init(arena.allocator(), workers),
        .round = round,
    };
    try ssa.jobs.each(workers, module, order[0..n], &batch, Batch.run);
    try batch.failed.check();
    if (round.effects_dirty) |ed| {
        for (order[0..n]) |i| {
            if (body_changed[i] and i < ed.len) {
                ed[i] = true;
            }
        }
    }
    if (round.kept) |kept| try kept.calls.close(kept.context, module, unchanged);
    var total: OptStats = .{};
    for (stats) |s| total.merge(s);
    return total;
}

/// The last cleanup of a function that `rounds` left pending.
pub fn finish(
    allocator: Allocator,
    module: *const Module,
    func: *Function,
    scratch: *ssa.jobs.Scratch,
    trace: ?*Trace,
) !void {
    _ = try pipeline.optimize(.release, allocator, func, scratch, &.{}, .{ .module = module }, trace);
    scratch.reset();
    if (runs(.stack_coloring)) {
        if (try stack_coloring.runFunc(allocator, func, module, &.{}, scratch.allocator())) {
            if (trace) |t| try t.record(func, "stack_coloring");
        }
        scratch.reset();
    }
}

/// Runs `pipeline.optimizeBuildFunc` across all functions in `module` (used for non-deferred `--opt build` targets
/// such as `wasm32` and `--explain`). The input columns are borrowed.
pub fn optimizeBuildModule(allocator: Allocator, module: *Module, team: ?*ssa.jobs.Team) !void {
    _ = try each(.build, allocator, module, null, team, .{ .borrowed = true });
}

/// Small code: one short round. The columns are borrowed.
pub fn compactModule(allocator: Allocator, module: *Module, kept: ?Kept) !void {
    const lease = try ssa.jobs.lease(module.functions.items.len, 0);
    defer if (lease) |owned| owned.release();
    const team = if (lease) |owned| owned.pool else null;
    _ = try each(.compact, allocator, module, null, team, .{ .kept = kept });
    if (runs(.stack_coloring)) {
        var any_cand = false;
        for (module.functions.items) |*f| {
            if (stack_coloring.hasCandidates(f)) {
                any_cand = true;
                break;
            }
        }
        if (any_cand) {
            var arena = heap.ArenaAllocator.init(heap.smp_allocator);
            defer arena.deinit();
            const callees = try effects.infer(arena.allocator(), module);
            _ = try stack_coloring.runModule(allocator, module, callees, true, team);
        }
    }
}

pub fn optimizeModule(allocator: Allocator, module: *Module) !OptStats {
    return optimizeModuleWithOptions(allocator, module, .{});
}

pub fn optimizeModuleWithOptions(allocator: Allocator, module: *Module, opts: OptimizeOptions) !OptStats {
    if (opts.level == .release) return rounds(allocator, module, opts, null);
    const lease = try ssa.jobs.lease(module.functions.items.len, opts.jobs);
    defer if (lease) |owned| owned.release();
    return each(.dev, allocator, module, null, if (lease) |owned| owned.pool else null, .{
        .layout = opts.hot_cold_layout,
        .borrowed = opts.borrowed,
    });
}

/// `pending` gets a mark for each function that still wants `finish`, and is the caller's to free.
pub fn rounds(allocator: Allocator, module: *Module, opts: OptimizeOptions, pending: ?*[]bool) !OptStats {
    const lease = try ssa.jobs.lease(module.functions.items.len, opts.jobs);
    defer if (lease) |owned| owned.release();
    var total: OptStats = .{};
    const changes = try allocator.alloc(bool, module.functions.items.len + max_clones + 1);
    errdefer if (pending != null) allocator.free(changes);
    defer if (pending == null) allocator.free(changes);
    if (pending) |p| p.* = changes;
    @memset(changes, true);
    var arena = heap.ArenaAllocator.init(heap.smp_allocator);
    defer arena.deinit();
    const scratch = arena.allocator();
    const team = if (lease) |owned| owned.pool else null;
    const Work = @import("call_graph.zig").Work;
    var work: ?Work = null;
    var effects_cache = effects.Cache.init();
    defer effects_cache.deinit();
    const effects_dirty = try scratch.alloc(bool, changes.len);
    @memset(effects_dirty, true);
    const xr_store: ?CrossRoundStore = if (pending == null and opts.kept != null) opts.kept.?.cross_round else null;
    var replay_outcome: cross_round.ReplayOutcome = .fallback;
    if (xr_store) |store| {
        replay_outcome = try cross_round.tryReplay(
            allocator,
            module,
            opts,
            store,
            team,
            changes,
            &effects_cache,
            effects_dirty,
            each,
        );
        if (replay_outcome == .complete) return total;
        if (replay_outcome == .fallback) {
            @memset(changes, true);
            @memset(effects_dirty, true);
            effects_cache.initialized = false;
        }
    }

    var recorder_storage: cross_round.Recorder = undefined;
    var recorder: ?*cross_round.Recorder = null;
    defer if (recorder) |rec| rec.deinit();
    const record_xr = xr_store != null and
        replay_outcome == .fallback and
        module.entries != null and
        module.sections.items.len == 0 and
        module.traces == null and
        choices.left == null;
    if (record_xr) {
        try recorder_storage.initInPlace(module, opts.hot_cold_layout, opts.vectors, team);
        recorder = &recorder_storage;
    }

    if (replay_outcome == .fallback) {
        var round: usize = 0;
        while (true) : (round += 1) {
            const funcs = module.functions.items;
            const modified = changes[0..funcs.len];
            if (pending != null) {
                // Once all calls are gone, the emitter can own the final cleanup.
                for (funcs) |*f| {
                    const ops = f.insts.items(.op);
                    if (mem.findScalar(ssa.Op, ops, .call) != null or
                        mem.findScalar(ssa.Op, ops, .call_indirect) != null)
                    {
                        break;
                    }
                } else break;
            }
            total.merge(try each(.release, allocator, module, modified, team, .{
                .kept = opts.kept,
                .stage = .{ .round = round },
                .layout = opts.hot_cold_layout,
                .borrowed = round == 0 and opts.borrowed,
                .last = false,
                .vectors = opts.vectors,
                .effects_cache = &effects_cache,
                .effects_dirty = effects_dirty,
            }));
            if (recorder) |rec| try rec.noteRoundEffects(round, &effects_cache);
            const peval_mod = try scratch.alloc(bool, funcs.len);
            @memcpy(peval_mod, modified);
            const peval_hook: ?*@import("peval.zig").RodataHook = if (recorder) |rec| blk: {
                rec.peval_hook.round = @intCast(@min(round, std.math.maxInt(u16)));
                break :blk &rec.peval_hook;
            } else null;
            const peval_hits = if (runs(.evaluation))
                try @import("peval.zig").runModuleTracked(allocator, module, peval_mod, team, peval_hook)
            else
                0;
            if (peval_hits != 0) {
                if (recorder) |rec| try rec.notePevalModified(peval_mod);
                for (modified, peval_mod, 0..) |*m, p, i| {
                    m.* = m.* or p;
                    if (p) effects_dirty[i] = true;
                }
            }
            if (work) |*w| {
                try w.refresh(scratch, funcs, modified);
            } else {
                work = try Work.init(scratch, changes.len);
            }
            const before = funcs.len;
            const inline_hook: ?*inliner.InlineHook = if (recorder) |rec| blk: {
                rec.inline_hook.round = @intCast(@min(round, std.math.maxInt(u16)));
                break :blk &rec.inline_hook;
            } else null;
            const inlined = if (runs(.inlining))
                try inlineActiveTracked(
                    allocator,
                    module,
                    choices.limits.leaf,
                    modified,
                    round == 0,
                    team,
                    &work.?,
                    inline_hook,
                )
            else
                0;
            for (modified, 0..) |m, i| {
                if (m) {
                    effects_dirty[i] = true;
                }
            }
            if (peval_hits != 0) {
                for (modified[0..peval_mod.len], peval_mod) |*m, p| m.* = m.* or p;
            }
            try Trace.capture(module, "specialize");
            // Only the first pass can introduce specialized copies. Subsequent
            // rewrites consume caller fuel, remove pads or resolve indirect edges.
            if (peval_hits == 0 and inlined == 0 and module.functions.items.len == before) {
                if (recorder) |rec| rec.num_rounds = @intCast(@min(round + 1, std.math.maxInt(u16)));
                break;
            }
            @memset(changes[before..module.functions.items.len], true);
            @memset(effects_dirty[before..module.functions.items.len], true);
        }
        // Inlining leaves most callees unreachable; drop them before post-inlining passes and final cleanup.
        if (opts.borrowed) {
            try ssa.Devirt.clearTagsCow(allocator, module, null);
        } else {
            ssa.Devirt.clearTags(module);
        }
        try @import("reach.zig").run(allocator, module, .functions);
    }
    std.debug.assert(module.functions.items.len <= changes.len);
    if (replay_outcome != .post_abi_only) {
        for (module.functions.items, 0..) |*f, i| {
            if (f.absent()) {
                changes[i] = false;
                if (effects_cache.initialized and i < effects_cache.facts.items.len) {
                    const prev = effects_cache.facts.items[i];
                    if (effects_cache.callees.items[i].len != 0 or
                        prev.pure or prev.readonly or prev.writes_only_arg0 or prev.nounwind or prev.removable or
                        prev.lent != 0 or prev.unwritten != 0)
                    {
                        effects_dirty[i] = true;
                    }
                }
            }
        }
        if (recorder) |rec| {
            try rec.captureMid(module, team);
            const mid_facts = try effects_cache.refresh(module, effects_dirty, team);
            @memset(effects_dirty[0..@min(effects_dirty.len, module.functions.items.len)], false);
            try rec.capturePostMidEffects(mid_facts);
        }
        if (runs(.tail_cycles)) {
            try @import("tail_cycle.zig").run(allocator, scratch, module, changes);
            if (recorder) |rec| try rec.noteTailCycle(changes[0..module.functions.items.len]);
            for (changes[0..module.functions.items.len], 0..) |c, i| {
                if (c) {
                    effects_dirty[i] = true;
                }
            }
        }
        try Trace.capture(module, "tail-cycle");
        if (opts.vectors and runs(.transfers)) {
            const before_cmp = module.functions.items.len;
            const cmp_info = if (recorder) |rec| &rec.cmp_info else null;
            try @import("transfers.zig").comparisonsTracked(allocator, module, changes, cmp_info);
            for (changes[0..module.functions.items.len], 0..) |c, i| {
                if (c) {
                    effects_dirty[i] = true;
                }
            }
            if (module.functions.items.len > before_cmp) {
                @memset(effects_dirty[before_cmp..module.functions.items.len], true);
            }
        }
        try Trace.capture(module, "comparisons");
        if (runs(.internal_abi)) {
            const abi_hook = if (recorder) |rec| &rec.abi_hook else null;
            _ = try @import("internal_abi.zig").runWithTracked(
                allocator,
                scratch,
                module,
                changes[0..module.functions.items.len],
                &effects_cache,
                effects_dirty,
                team,
                abi_hook,
            );
        }
        try Trace.capture(module, "internal-abi");
    }
    // Charge stack space to the final caller, after all inlining. Proofs of the front end have said all they can by
    // now. What stands for a division comes last, when no pass wants to read the division any more.
    const n_final = module.functions.items.len;
    const settled = try scratch.alloc(bool, n_final);
    @memset(settled, false);
    const short_copy_cand = try scratch.alloc(bool, n_final);
    @memset(short_copy_cand, false);
    const live_ids = try scratch.alloc(usize, n_final);
    var live_n: usize = 0;
    for (module.functions.items, 0..) |*f, i| {
        if (!f.absent()) {
            live_ids[live_n] = i;
            live_n += 1;
        }
    }
    const post_workers = if (live_n < ssa.jobs.team_min) null else team;
    const PostBatch = struct {
        module: *Module,
        output: ssa.jobs.Output,
        changes: []bool,
        effects_dirty: []bool,
        settled: []bool,
        short_copy_cand: []bool,
        vectors: bool,
        failed: ssa.jobs.First(anyerror),

        fn run(self: *@This(), i: usize, lane: usize, core: *ssa.jobs.Scratch) void {
            if (self.failed.skips(i)) return;
            self.one(i, lane, core.allocator()) catch |err| self.failed.put(lane, i, err);
        }

        fn one(self: *@This(), i: usize, lane: usize, tmp: Allocator) !void {
            const out_a = self.output.lane(lane);
            const f = &self.module.functions.items[i];
            const forgot = pipeline.forget(f, .words);
            const claimed: Before = .of(f);
            const trusted = runs(.proofs) and try cfg.trust(out_a, f);
            try claimed.check(f, "proofs", trusted);
            // A caller that has the bytes as values wants to see them read one by one, so not before everything is
            // inlined.
            const apart: Before = .of(f);
            const gathered = runs(.gather) and try @import("gather.zig").run(out_a, f, tmp);
            try apart.check(f, "gather", gathered);
            if (runs(.short_copies) and @import("short_copies.zig").hasCandidate(self.module, i)) {
                self.short_copy_cand[i] = true;
            }
            if (forgot or trusted or gathered) self.effects_dirty[i] = true;
            const divides = mem.findAny(
                ssa.Op,
                f.insts.items(.op),
                &.{ .udiv, .sdiv, .urem, .fdiv, .fmul, .fadd, .mul },
            ) != null;
            if (forgot or trusted or gathered or divides or pipeline.hasBorrows(f)) self.changes[i] = true;
            const has_wide = self.vectors and
                (@import("loop_lanes.zig").candidate(f) or
                    @import("loop_unroll.zig").candidate(f) or
                    @import("slp.zig").candidate(f));
            const has_diamond = runs(.diamonds) and @import("fast_math.zig").hasCheapDiamond(f);
            if (!self.changes[i] and !self.short_copy_cand[i] and (has_wide or has_diamond)) {
                self.changes[i] = true;
                self.settled[i] = true;
            }
        }
    };
    var post_batch: PostBatch = .{
        .module = module,
        .output = .{ .child = allocator },
        .changes = changes,
        .effects_dirty = effects_dirty,
        .settled = settled,
        .short_copy_cand = short_copy_cand,
        .vectors = opts.vectors,
        .failed = try .init(scratch, post_workers),
    };
    try ssa.jobs.each(post_workers, module, live_ids[0..live_n], &post_batch, PostBatch.run);
    try post_batch.failed.check();
    // Apply short_copies serially in deterministic function order (it may append to module.rodata/extern_syms).
    var copies: @import("short_copies.zig") = .{};
    for (live_ids[0..live_n]) |i| {
        if (!short_copy_cand[i]) continue;
        const f = &module.functions.items[i];
        var local = heap.ArenaAllocator.init(heap.smp_allocator);
        defer local.deinit();
        const called: Before = .of(f);
        const had_masks = copies.masks != null;
        const written = try copies.run(allocator, module, i, local.allocator());
        try called.check(f, "short_copies", written);
        if (!had_masks and copies.masks != null) {
            if (recorder) |rec| {
                rec.short_copies_masks_rel_off = copies.masks.? - rec.old_tables_start;
                rec.short_copies_witness = @intCast(i);
            }
        }
        if (written) {
            effects_dirty[i] = true;
            changes[i] = true;
            settled[i] = false;
        } else if (opts.vectors and
            !changes[i] and
            (@import("loop_lanes.zig").candidate(f) or
                @import("loop_unroll.zig").candidate(f) or
                @import("slp.zig").candidate(f)))
        {
            changes[i] = true;
            settled[i] = true;
        }
    }
    if (recorder) |rec| {
        const pre_facts = try effects_cache.refresh(module, effects_dirty, team);
        @memset(effects_dirty[0..@min(effects_dirty.len, module.functions.items.len)], false);
        try rec.capturePreFinalEffects(pre_facts);
    }
    const again = mem.findScalar(bool, changes[0..module.functions.items.len], true) != null;
    if (pending == null and again) {
        total.merge(try each(.release, allocator, module, changes[0..module.functions.items.len], team, .{
            .kept = opts.kept,
            .stage = .final,
            .settled = settled,
            .layout = opts.hot_cold_layout,
            .vectors = opts.vectors,
            .effects_cache = &effects_cache,
            .effects_dirty = effects_dirty,
        }));
    }
    if (pending == null and runs(.stack_coloring)) {
        const callees = try effects_cache.refresh(module, effects_dirty, team);
        if (recorder) |rec| try rec.capturePostFinalEffects(callees);
        _ = try stack_coloring.runModule(allocator, module, callees, opts.borrowed, team);
    } else if (recorder) |rec| {
        const callees = try effects_cache.refresh(module, effects_dirty, team);
        try rec.capturePostFinalEffects(callees);
    }
    if (recorder) |rec| {
        try rec.publish(module, xr_store.?, team);
    }
    return total;
}

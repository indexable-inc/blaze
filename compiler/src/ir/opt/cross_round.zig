//! Exact cross-round delta reuse for `--opt speed` module optimization.
//!
//! Records a compact checksummed snapshot from a full `rounds()` execution:
//! - Canonical pre-`rounds` per-function fingerprints (independent of raw FnId / data offsets)
//! - Exact cyclic SCC DFS entry nodes for `effects` and `CallOrder`
//! - Compact per-round caller-use witnesses (`uses == 1` vs `uses >= 2`)
//! - Global budget headroom, `specialize` clones, `peval` rodata tables, `comparisons`, `short_copies`,
//!   and `internal_abi` blocking witnesses
//! - Encoded post-`reach_mid` and post-`stack_coloring` bodies for surviving live functions only
//!
//! On subsequent builds with localized edits, matches the downward-closed unchanged subgraph (`Clean`),
//! runs Phase 1 (`rounds 0..K`) only on `Cone(Dirty)` with exact external use counts, verifies global
//! budget/specialize/`Clean_inside` parity, restores `Clean_outside`, and runs Phase 2 only on
//! `Surv_dirty` when all `internal_abi`/`comparisons`/`short_copies` invariants are proved. Any
//! unsatisfied invariant rolls back cleanly to full `rounds()`, guaranteeing 100% bit-identical output.
const std = @import("std");
const ssa = @import("../ssa/mod.zig");
const squeeze = @import("../../fast/squeeze.zig");
const Bitset = @import("../../fast/bitset.zig").Bitset;
const effects = @import("effects.zig");
const inliner = @import("inliner.zig");
const peval = @import("peval.zig");
const specialize = @import("specialize.zig");
const transfers = @import("transfers.zig");
const internal_abi = @import("internal_abi.zig");
const short_copies = @import("short_copies.zig");
const tail_cycle = @import("tail_cycle.zig");
const stack_coloring = @import("stack_coloring.zig");
const reach = @import("reach.zig");
const choices = @import("choices.zig");
const digest = ssa.digest;

const Allocator = std.mem.Allocator;
const ArrayListUnmanaged = std.ArrayListUnmanaged;
const Hash = std.crypto.hash.Blake3;
const Module = ssa.Module;
const Function = ssa.Function;
const NONE = ssa.NONE;
const assert = std.debug.assert;
const heap = std.heap;
const math = std.math;
const mem = std.mem;
const meta = std.meta;
const sort = std.sort;
const passes = @import("../passes.zig");
const AutoHashMapUnmanaged = std.AutoHashMapUnmanaged;
const driver = @import("driver.zig");
const loop_lanes = @import("loop_lanes.zig");
const loop_unroll = @import("loop_unroll.zig");
const slp = @import("slp.zig");
const hash = std.hash;

const snapshot_magic = [4]u8{ 'B', 'X', 'R', '1' };
const snapshot_version: u32 = 14;
const max_fixed_nodes: usize = 256;
const max_fixed_depth: u8 = 8;
const max_use_fixpoint_iters: usize = 16;
const max_dirty_percent: usize = 25;
const max_cone_percent: usize = 35;

comptime {
    assert(max_fixed_nodes > 0);
    assert(max_fixed_depth > 0);
    assert(max_use_fixpoint_iters > 0);
    assert(max_dirty_percent <= 50);
}

pub const Store = struct {
    context: *anyopaque,
    calls: *const struct {
        load: *const fn (*anyopaque, Allocator, *const Module, ?*ssa.jobs.Team) anyerror!?[]const u8,
        save: *const fn (*anyopaque, *const Module, []const u8, ?*ssa.jobs.Team) anyerror!void,
        report: *const fn (*anyopaque, restored: usize, recomputed: usize) void,
    },
};

pub const PreFn = struct {
    absent: bool = true,
    local_hash: [32]u8 = @splat(0),
    name_hash: u64 = 0,
    /// Exact digest of callee-visible signature/attributes/profile/root-pin metadata for barrier matching.
    sig_hash: u64 = 0,
    ref_fns_start: u32 = 0,
    ref_fns_len: u32 = 0,
    effects_scc_entry: u32 = NONE,
    order_scc_entry: u32 = NONE,
    /// Post-prepass round-0 instruction count (used for exact program inline budget).
    r0_insts: u32 = 0,
    /// Pre-prepass round-0 instruction count (used for `metas` / `devirt` / `calleeProfileMask`).
    r0_meta_insts: u32 = 0,
    /// Bitmask of Build-1 rounds (`0..31`) in which `work.active[id]` was true.
    active_rounds: u32 = 0,
    r0_effects: ssa.Attributes = .{},
    root_pinned: bool = false,
    init_silent: bool = false,
    /// True when `peval`'s interpreter ever entered this function in Build 1.
    peval_attempted: bool = false,
    needs_cone: bool = false,
    /// True when a `Clean_inside` caller calling this function still needs it in `Cone(Dirty)`
    /// even without inlining (cyclic SCC, changing `effects`, or changing `silentBody`).
    edge_must_follow: bool = false,
    /// True when `peval` modified this function in Build 1.
    peval_hit: bool = false,
};

pub const PevalTable = struct {
    round: u16,
    fn_id: u32,
    rel_off: u32,
    bytes: []const u8,
};

pub const OffsetWitness = struct {
    old_off: u32,
    delta: u32 = 0,
    fns: [4]u32 = @splat(NONE),
    idxs: [4]u32 = @splat(0),
};

pub const ExternEntry = struct {
    old_sym: u32,
    name: []const u8,
};

pub const SurvFn = struct {
    fn_id: u32,
    /// Encoded post-`reach_mid` body; empty when identical to `final_bytes`.
    mid_bytes: []const u8,
    final_bytes: []const u8,
    post_mid_effects: ssa.Attributes,
    pre_final_effects: ssa.Attributes,
    post_final_effects: ssa.Attributes,
    abi_rec: internal_abi.AbiHook.FnRecord,
    mid_rodata_overlap: u64,
    mid_global_overlap: u64,
    final_rodata_overlap: u64,
    final_global_overlap: u64,
    tail_cycle_hit: bool = false,
};

pub const Snapshot = struct {
    n_pre: u32 = 0,
    n_post: u32 = 0,
    hot_cold_layout: bool = true,
    vectors: bool = true,
    has_profile: bool = false,
    word: u8 = 8,
    has_personality: bool = false,
    personality_id: u32 = NONE,
    budget_refused: bool = false,
    round0_budget: u64 = 0,
    total_growth_spent: u64 = 0,
    max_site_growth: u64 = 0,
    first_sensitive_round: u16 = math.maxInt(u16),
    tight_start_fn: u32 = NONE,
    last_clean_growth_round: u16 = 0,
    sensitive_overflow: bool = false,
    min_safe_headroom: u64 = math.maxInt(u64),
    round_min_headroom: [16]u64 = @splat(math.maxInt(u64)),
    min_safe_shortfall: u64 = math.maxInt(u64),
    num_rounds: u16 = 0,
    old_tables_start: u32 = 0,
    clone_count: u8 = 0,
    clones: [specialize.max_clones]inliner.InlineHook.CloneRecord = undefined,
    redirects: []const inliner.InlineHook.RedirectRecord = &.{},
    blocked_specs_overflow: bool = false,
    blocked_specs: []const inliner.InlineHook.BlockedSpec = &.{},
    r0_call_overrides: []const inliner.InlineHook.CallOverride = &.{},
    r0_call_pool: []const u32 = &.{},
    peval_tables: []const PevalTable = &.{},
    cmp_info: transfers.ComparisonInfo = .{},
    short_copies_masks_rel_off: u32 = NONE,
    short_copies_witness: u32 = NONE,
    pre_fns: []const PreFn = &.{},
    pre_ref_fns: []const u32 = &.{},
    edge_deltas: []const inliner.InlineHook.EdgeDelta = &.{},
    inlined_edges: []const inliner.InlineHook.InlinedEdge = &.{},
    scc_entries: []const inliner.InlineHook.SccEntry = &.{},
    effects_scc_entries: []const inliner.InlineHook.SccEntry = &.{},
    sensitive_fns: []const u32 = &.{},
    round_growth: []const inliner.InlineHook.RoundGrowth = &.{},
    rodata_witnesses: []const OffsetWitness = &.{},
    global_witnesses: []const OffsetWitness = &.{},
    thread_witnesses: []const OffsetWitness = &.{},
    extern_entries: []const ExternEntry = &.{},
    surviving: []const SurvFn = &.{},
    abi_witness_pool: []const u32 = &.{},
};

/// Recording state attached to a full cold `rounds()` execution.
pub const Recorder = struct {
    arena: heap.ArenaAllocator,
    n_pre: u32,
    hot_cold_layout: bool,
    vectors: bool,
    has_profile: bool,
    old_tables_start: u32,
    pre_index: PreIndex,
    inline_hook: inliner.InlineHook,
    peval_hook: peval.RodataHook,
    cmp_info: transfers.ComparisonInfo = .{},
    abi_hook: internal_abi.AbiHook,
    short_copies_masks_rel_off: u32 = NONE,
    short_copies_witness: u32 = NONE,
    /// Snapshotted post-`reach_mid` bodies (before `tail_cycle` / `comparisons` / `internal_abi`).
    mid_bodies: []?[]const u8 = &.{},
    mid_refs: [][]const RawRef = &.{},
    mid_rodata_overlaps: []u64 = &.{},
    mid_global_overlaps: []u64 = &.{},
    post_mid_effects: []ssa.Attributes = &.{},
    pre_final_effects: []ssa.Attributes = &.{},
    post_final_effects: []ssa.Attributes = &.{},
    first_round_effects: []ssa.Attributes = &.{},
    effects_changed_in_rounds: []bool = &.{},
    effects_scc_entries: ArrayListUnmanaged(inliner.InlineHook.SccEntry) = .empty,
    pre_silent: []bool = &.{},
    peval_modified: []bool = &.{},
    tail_cycle_modified: []bool = &.{},
    num_rounds: u16 = 0,

    pub fn initInPlace(
        self: *Recorder,
        module: *const Module,
        hot_cold_layout: bool,
        vectors: bool,
        team: ?*ssa.jobs.Team,
    ) !void {
        self.arena = heap.ArenaAllocator.init(heap.smp_allocator);
        errdefer self.arena.deinit();
        const a = self.arena.allocator();
        const pre_index = try buildPreIndex(a, module, team);
        self.n_pre = @intCast(module.functions.items.len);
        self.hot_cold_layout = hot_cold_layout;
        self.vectors = vectors;
        self.has_profile = pre_index.has_profile;
        self.old_tables_start = @intCast(mem.alignForward(usize, module.rodata.items.len, 8));
        self.pre_index = pre_index;
        self.inline_hook = .{
            .mode = .record,
            .a = a,
            .pre_call_off = pre_index.pre_call_off,
            .pre_call_data = pre_index.pre_call_data,
        };
        const peval_attempted = try a.alloc(u8, self.n_pre);
        @memset(peval_attempted, 0);
        self.peval_hook = .{ .mode = .record, .a = a, .attempted_fns = peval_attempted };
        self.cmp_info = .{};
        self.abi_hook = .{ .mode = .record, .a = a };
        self.short_copies_masks_rel_off = NONE;
        self.short_copies_witness = NONE;
        self.mid_bodies = &.{};
        self.mid_refs = &.{};
        self.mid_rodata_overlaps = &.{};
        self.mid_global_overlaps = &.{};
        self.post_mid_effects = &.{};
        self.pre_final_effects = &.{};
        self.post_final_effects = &.{};
        self.first_round_effects = &.{};
        self.effects_changed_in_rounds = &.{};
        self.effects_scc_entries = .empty;
        self.pre_silent = try a.alloc(bool, self.n_pre);
        for (module.functions.items, self.pre_silent) |*f, *dst| {
            dst.* = !f.absent() and f.machine == null and inliner.silentBody(module, f);
        }
        self.peval_modified = &.{};
        self.tail_cycle_modified = &.{};
        self.num_rounds = 0;
    }

    pub fn deinit(self: *Recorder) void {
        self.arena.deinit();
        self.* = undefined;
    }

    /// Captures surviving post-`reach_mid` bodies right before `tail_cycle` / `comparisons` / `internal_abi`.
    pub fn captureMid(self: *Recorder, module: *const Module, team: ?*ssa.jobs.Team) !void {
        const a = self.arena.allocator();
        const n = module.functions.items.len;
        self.mid_bodies = try a.alloc(?[]const u8, n);
        @memset(self.mid_bodies, null);
        self.mid_refs = try a.alloc([]const RawRef, n);
        @memset(self.mid_refs, &.{});
        self.mid_rodata_overlaps = try a.alloc(u64, n);
        @memset(self.mid_rodata_overlaps, 0);
        self.mid_global_overlaps = try a.alloc(u64, n);
        @memset(self.mid_global_overlaps, 0);
        const pieces = try collectGlobalPieces(a, module);
        var scratch_arena = heap.ArenaAllocator.init(heap.smp_allocator);
        defer scratch_arena.deinit();
        const sa = scratch_arena.allocator();
        var active: ArrayListUnmanaged(usize) = .empty;
        for (module.functions.items, 0..) |*f, i| {
            if (f.absent() or f.machine != null) continue;
            try active.append(sa, i);
        }
        if (active.items.len == 0) return;
        const workers = if (active.items.len < ssa.jobs.team_min) null else team;
        const Batch = struct {
            module: *const Module,
            pieces: []const GlobalPiece,
            output: ssa.jobs.Output,
            mid_bodies: []?[]const u8,
            mid_refs: [][]const RawRef,
            mid_rodata_overlaps: []u64,
            mid_global_overlaps: []u64,
            failed: ssa.jobs.First(anyerror),

            fn run(b: *@This(), id: usize, lane: usize, core: *ssa.jobs.Scratch) void {
                if (b.failed.skips(id)) return;
                b.one(id, lane, core.allocator()) catch |err| b.failed.put(lane, id, err);
            }

            fn one(b: *@This(), id: usize, lane: usize, tmp: Allocator) !void {
                const f = &b.module.functions.items[id];
                const out_a = b.output.lane(lane);
                var w: squeeze.Writer = .{ .by = {}, .a = tmp };
                try encodeFunctionRaw(&w, f);
                b.mid_bodies[id] = try out_a.dupe(u8, w.bytes.items);
                b.mid_refs[id] = try collectRawRefs(out_a, tmp, f);
                b.mid_rodata_overlaps[id] = try rodataOverlapHash(tmp, f);
                b.mid_global_overlaps[id] = try globalOverlapHash(tmp, b.module, b.pieces, f);
            }
        };
        var batch: Batch = .{
            .module = module,
            .pieces = pieces,
            .output = .{ .child = a },
            .mid_bodies = self.mid_bodies,
            .mid_refs = self.mid_refs,
            .mid_rodata_overlaps = self.mid_rodata_overlaps,
            .mid_global_overlaps = self.mid_global_overlaps,
            .failed = try .init(sa, workers),
        };
        try ssa.jobs.each(workers, module, active.items, &batch, Batch.run);
        try batch.failed.check();
    }

    /// Tracks which original functions were modified by `peval` in any round.
    pub fn notePevalModified(self: *Recorder, mod: []const bool) !void {
        const a = self.arena.allocator();
        if (self.peval_modified.len == 0) {
            self.peval_modified = try a.alloc(bool, self.n_pre);
            @memset(self.peval_modified, false);
        }
        const n = @min(mod.len, self.peval_modified.len);
        for (0..n) |i| {
            if (mod[i]) self.peval_modified[i] = true;
        }
    }

    /// Tracks whether any function's `effects` changed across `rounds 0..K` and records cyclic SCC entry nodes.
    pub fn noteRoundEffects(self: *Recorder, round: usize, cache: *const effects.Cache) !void {
        const a = self.arena.allocator();
        const facts = cache.facts.items;
        const lim = @min(facts.len, self.n_pre);
        if (self.first_round_effects.len == 0) {
            self.first_round_effects = try a.dupe(ssa.Attributes, facts[0..lim]);
            self.effects_changed_in_rounds = try a.alloc(bool, self.n_pre);
            @memset(self.effects_changed_in_rounds, false);
        } else {
            const n = @min(lim, self.first_round_effects.len);
            for (0..n) |i| {
                if (!meta.eql(facts[i], self.first_round_effects[i])) self.effects_changed_in_rounds[i] = true;
            }
        }
        const round_u16: u16 = @intCast(@min(round, math.maxInt(u16)));
        const cyc_lim = @min(cache.in_cycle.items.len, @min(cache.scc_entry.items.len, cache.scc_root.items.len));
        for (0..cyc_lim) |u| {
            if (cache.in_cycle.items[u] and cache.scc_entry.items[u] == u) {
                const root = cache.scc_root.items[u];
                try self.effects_scc_entries.append(a, .{
                    .round = round_u16,
                    .entry = @intCast(u),
                    .root = if (root < cyc_lim) root else @intCast(u),
                });
            }
        }
    }

    pub fn noteTailCycle(self: *Recorder, mod: []const bool) !void {
        const a = self.arena.allocator();
        self.tail_cycle_modified = try a.dupe(bool, mod);
    }

    /// Captures exact `effects` at each Phase 2 boundary (`post_mid`, `pre_final`, `post_final`).
    pub fn capturePostMidEffects(self: *Recorder, facts: ssa.CalleeFacts) !void {
        self.post_mid_effects = try self.arena.allocator().dupe(ssa.Attributes, facts);
        const n = @min(@min(facts.len, self.first_round_effects.len), self.effects_changed_in_rounds.len);
        for (0..n) |i| {
            if (!meta.eql(facts[i], self.first_round_effects[i])) self.effects_changed_in_rounds[i] = true;
        }
    }

    pub fn capturePreFinalEffects(self: *Recorder, facts: ssa.CalleeFacts) !void {
        self.pre_final_effects = try self.arena.allocator().dupe(ssa.Attributes, facts);
    }

    pub fn capturePostFinalEffects(self: *Recorder, facts: ssa.CalleeFacts) !void {
        self.post_final_effects = try self.arena.allocator().dupe(ssa.Attributes, facts);
    }

    /// Encodes and publishes the completed snapshot via `store`.
    pub fn publish(self: *Recorder, module: *const Module, store: Store, team: ?*ssa.jobs.Team) !void {
        const a = self.arena.allocator();
        const n_post = module.functions.items.len;
        const pieces = try collectGlobalPieces(a, module);

        var surv: ArrayListUnmanaged(SurvFn) = .empty;
        var used_rodata: AutoHashMapUnmanaged(u32, void) = .empty;
        var used_globals: AutoHashMapUnmanaged(u32, void) = .empty;
        var used_threads: AutoHashMapUnmanaged(u32, void) = .empty;
        var used_externs: AutoHashMapUnmanaged(u32, void) = .empty;

        var scratch_arena = heap.ArenaAllocator.init(heap.smp_allocator);
        defer scratch_arena.deinit();
        const sa = scratch_arena.allocator();

        const final_bodies = try sa.alloc([]const u8, n_post);
        @memset(final_bodies, "");
        const final_ro_overlaps = try sa.alloc(u64, n_post);
        @memset(final_ro_overlaps, 0);
        const final_gl_overlaps = try sa.alloc(u64, n_post);
        @memset(final_gl_overlaps, 0);
        var active: ArrayListUnmanaged(usize) = .empty;
        for (module.functions.items, 0..) |*f, i| {
            if (f.absent() or f.machine != null) continue;
            try active.append(sa, i);
        }
        if (active.items.len != 0) {
            const workers = if (active.items.len < ssa.jobs.team_min) null else team;
            const Batch = struct {
                module: *const Module,
                pieces: []const GlobalPiece,
                output: ssa.jobs.Output,
                final_bodies: [][]const u8,
                final_ro_overlaps: []u64,
                final_gl_overlaps: []u64,
                failed: ssa.jobs.First(anyerror),

                fn run(b: *@This(), id: usize, lane: usize, core: *ssa.jobs.Scratch) void {
                    if (b.failed.skips(id)) return;
                    b.one(id, lane, core.allocator()) catch |err| b.failed.put(lane, id, err);
                }

                fn one(b: *@This(), id: usize, lane: usize, tmp_a: Allocator) !void {
                    const f = &b.module.functions.items[id];
                    const out_a = b.output.lane(lane);
                    var w: squeeze.Writer = .{ .by = {}, .a = tmp_a };
                    try encodeFunctionRaw(&w, f);
                    b.final_bodies[id] = try out_a.dupe(u8, w.bytes.items);
                    b.final_ro_overlaps[id] = try rodataOverlapHash(tmp_a, f);
                    b.final_gl_overlaps[id] = try globalOverlapHash(tmp_a, b.module, b.pieces, f);
                }
            };
            var batch: Batch = .{
                .module = module,
                .pieces = pieces,
                .output = .{ .child = a },
                .final_bodies = final_bodies,
                .final_ro_overlaps = final_ro_overlaps,
                .final_gl_overlaps = final_gl_overlaps,
                .failed = try .init(sa, workers),
            };
            try ssa.jobs.each(workers, module, active.items, &batch, Batch.run);
            try batch.failed.check();
        }

        const peval_end: u32 = if (self.peval_hook.recorded.items.len != 0) blk: {
            const last = self.peval_hook.recorded.items[self.peval_hook.recorded.items.len - 1];
            break :blk @intCast(last.offset + last.bytes.len);
        } else self.old_tables_start;
        const masks_off: u32 = if (self.short_copies_masks_rel_off != NONE)
            self.old_tables_start + self.short_copies_masks_rel_off
        else
            NONE;

        for (module.functions.items, 0..) |*f, i| {
            if (f.absent()) continue;
            if (f.machine != null) {
                const eff_mid: ssa.Attributes = if (i < self.post_mid_effects.len) self.post_mid_effects[i] else .{};
                const eff_pre: ssa.Attributes = if (i < self.pre_final_effects.len)
                    self.pre_final_effects[i]
                else
                    eff_mid;
                const eff_post: ssa.Attributes = if (i < self.post_final_effects.len)
                    self.post_final_effects[i]
                else
                    eff_pre;
                try surv.append(a, .{
                    .fn_id = @intCast(i),
                    .mid_bytes = "",
                    .final_bytes = "",
                    .post_mid_effects = eff_mid,
                    .pre_final_effects = eff_pre,
                    .post_final_effects = eff_post,
                    .abi_rec = .{ .pin_witness = internal_abi.AbiHook.root_pin },
                    .mid_rodata_overlap = 0,
                    .mid_global_overlap = 0,
                    .final_rodata_overlap = 0,
                    .final_global_overlap = 0,
                });
                continue;
            }
            const final_bytes = final_bodies[i];
            const mid_raw: []const u8 = if (i < self.mid_bodies.len) (self.mid_bodies[i] orelse "") else "";
            const mid_bytes: []const u8 = if (mid_raw.len != 0 and !mem.eql(u8, mid_raw, final_bytes))
                mid_raw
            else
                "";

            try collectSurvivingRefs(
                a,
                f,
                self.old_tables_start,
                peval_end,
                masks_off,
                &used_rodata,
                &used_globals,
                &used_threads,
                &used_externs,
            );
            if (mid_bytes.len != 0 and i < self.mid_refs.len) {
                try mergeRawRefs(
                    a,
                    self.mid_refs[i],
                    self.old_tables_start,
                    peval_end,
                    masks_off,
                    &used_rodata,
                    &used_globals,
                    &used_threads,
                    &used_externs,
                );
            }

            const abi_rec: internal_abi.AbiHook.FnRecord = if (i < self.abi_hook.records.len)
                self.abi_hook.records[i]
            else
                .{};
            const eff_mid: ssa.Attributes = if (i < self.post_mid_effects.len) self.post_mid_effects[i] else .{};
            const eff_pre: ssa.Attributes = if (i < self.pre_final_effects.len) self.pre_final_effects[i] else eff_mid;
            const eff_post: ssa.Attributes = if (i < self.post_final_effects.len)
                self.post_final_effects[i]
            else
                eff_pre;
            const final_ro_ov = final_ro_overlaps[i];
            const final_gl_ov = final_gl_overlaps[i];
            try surv.append(a, .{
                .fn_id = @intCast(i),
                .mid_bytes = mid_bytes,
                .final_bytes = final_bytes,
                .post_mid_effects = eff_mid,
                .pre_final_effects = eff_pre,
                .post_final_effects = eff_post,
                .abi_rec = abi_rec,
                .mid_rodata_overlap = if (i < self.mid_rodata_overlaps.len)
                    self.mid_rodata_overlaps[i]
                else
                    final_ro_ov,
                .mid_global_overlap = if (i < self.mid_global_overlaps.len)
                    self.mid_global_overlaps[i]
                else
                    final_gl_ov,
                .final_rodata_overlap = final_ro_ov,
                .final_global_overlap = final_gl_ov,
                .tail_cycle_hit = i < self.tail_cycle_modified.len and self.tail_cycle_modified[i],
            });
        }

        const rodata_witnesses = try buildOffsetWitnesses(a, &used_rodata, self.pre_index.rodata_owners, true);
        const global_witnesses = try buildOffsetWitnesses(a, &used_globals, self.pre_index.global_owners, true);
        const thread_witnesses = try buildOffsetWitnesses(a, &used_threads, self.pre_index.thread_owners, false);
        const extern_entries = try buildExternEntries(a, &used_externs, module);

        const peval_tables = try a.alloc(PevalTable, self.peval_hook.recorded.items.len);
        for (self.peval_hook.recorded.items, peval_tables) |rec, *dst| {
            assert(rec.offset >= self.old_tables_start);
            dst.* = .{
                .round = rec.round,
                .fn_id = rec.fn_id,
                .rel_off = rec.offset - self.old_tables_start,
                .bytes = rec.bytes,
            };
        }

        const r0_insts = self.inline_hook.round0_insts;
        const r0_meta_insts = self.inline_hook.round0_meta_insts;
        const active_rounds = self.inline_hook.active_rounds;
        const ever_inl = self.inline_hook.ever_inlinable;
        const ever_rec = self.inline_hook.ever_recursive;
        const spec_cand = self.inline_hook.spec_candidate;
        const sil_chg = self.inline_hook.silent_changed;
        const init_sil = self.inline_hook.init_silent;
        const prof_chg = self.inline_hook.profile_mask_changed;
        const eff_chg = self.effects_changed_in_rounds;
        for (self.pre_index.pre_fns, 0..) |*pf, i| {
            pf.r0_insts = if (i < r0_insts.len) r0_insts[i] else 0;
            pf.r0_meta_insts = if (i < r0_meta_insts.len) r0_meta_insts[i] else pf.r0_insts;
            pf.active_rounds = if (i < active_rounds.len) active_rounds[i] else 0;
            pf.r0_effects = if (i < self.first_round_effects.len) self.first_round_effects[i] else .{};
            pf.init_silent = i < self.pre_silent.len and self.pre_silent[i];
            pf.peval_attempted = i < self.peval_hook.attempted_fns.len and self.peval_hook.attempted_fns[i] != 0;
            const survived_mid = i < module.functions.items.len and !module.functions.items[i].absent();
            const sil_diff = (i < sil_chg.len and sil_chg[i]) or
                (i < self.pre_silent.len and i < init_sil.len and self.pre_silent[i] != init_sil[i]);
            const must_follow = !survived_mid or
                pf.effects_scc_entry != NONE or
                pf.order_scc_entry != NONE or
                (i < ever_rec.len and ever_rec[i]) or
                sil_diff or
                (i < prof_chg.len and prof_chg[i]) or
                (i < eff_chg.len and eff_chg[i]) or
                pf.peval_attempted;
            pf.edge_must_follow = must_follow;
            pf.peval_hit = i < self.peval_modified.len and self.peval_modified[i];
            pf.needs_cone = must_follow or
                (i < ever_inl.len and ever_inl[i]) or
                (i < spec_cand.len and spec_cand[i]);
        }
        sort.pdq(inliner.InlineHook.InlinedEdge, self.inline_hook.inlined_edges.items, {}, struct {
            fn less(_: void, x: inliner.InlineHook.InlinedEdge, y: inliner.InlineHook.InlinedEdge) bool {
                return if (x.caller != y.caller) x.caller < y.caller else x.callee < y.callee;
            }
        }.less);

        const is_sens = try a.alloc(bool, n_post);
        @memset(is_sens, false);
        for (self.inline_hook.sensitive_fns.items) |sid| {
            if (sid < is_sens.len) is_sens[sid] = true;
        }
        var last_clean_growth_round: u16 = 0;
        var has_clean_growth = false;
        for (self.inline_hook.round_growth.items) |rg| {
            if (rg.fn_id < is_sens.len and !is_sens[rg.fn_id]) {
                if (!has_clean_growth or rg.round > last_clean_growth_round) {
                    last_clean_growth_round = rg.round;
                    has_clean_growth = true;
                }
            }
        }

        var snap: Snapshot = .{
            .n_pre = self.n_pre,
            .n_post = @intCast(n_post),
            .hot_cold_layout = self.hot_cold_layout,
            .vectors = self.vectors,
            .has_profile = self.has_profile,
            .word = module.word,
            .has_personality = module.personality != null,
            .personality_id = module.personality orelse NONE,
            .budget_refused = self.inline_hook.budget_refused,
            .round0_budget = self.inline_hook.round0_budget,
            .total_growth_spent = self.inline_hook.total_growth_spent,
            .max_site_growth = self.inline_hook.max_site_growth,
            .first_sensitive_round = self.inline_hook.first_sensitive_round,
            .tight_start_fn = self.inline_hook.tight_start_fn,
            .last_clean_growth_round = last_clean_growth_round,
            .sensitive_overflow = self.inline_hook.sensitive_overflow,
            .min_safe_headroom = self.inline_hook.min_safe_headroom,
            .round_min_headroom = self.inline_hook.round_min_headroom,
            .min_safe_shortfall = self.inline_hook.min_safe_shortfall,
            .num_rounds = self.num_rounds,
            .old_tables_start = self.old_tables_start,
            .clone_count = self.inline_hook.clone_count,
            .clones = self.inline_hook.clones,
            .redirects = self.inline_hook.redirects.items,
            .blocked_specs_overflow = self.inline_hook.blocked_specs_overflow,
            .blocked_specs = self.inline_hook.blocked_specs.items,
            .r0_call_overrides = if (self.inline_hook.clone_count != 0)
                self.inline_hook.r0_call_overrides.items
            else
                &.{},
            .r0_call_pool = if (self.inline_hook.clone_count != 0) self.inline_hook.r0_call_pool.items else &.{},
            .peval_tables = peval_tables,
            .cmp_info = self.cmp_info,
            .short_copies_masks_rel_off = self.short_copies_masks_rel_off,
            .short_copies_witness = self.short_copies_witness,
            .pre_fns = self.pre_index.pre_fns,
            .pre_ref_fns = self.pre_index.ref_fns,
            .edge_deltas = self.inline_hook.edge_deltas.items,
            .inlined_edges = self.inline_hook.inlined_edges.items,
            .scc_entries = self.inline_hook.scc_entries.items,
            .effects_scc_entries = self.effects_scc_entries.items,
            .sensitive_fns = self.inline_hook.sensitive_fns.items,
            .round_growth = self.inline_hook.round_growth.items,
            .rodata_witnesses = rodata_witnesses,
            .global_witnesses = global_witnesses,
            .thread_witnesses = thread_witnesses,
            .extern_entries = extern_entries,
            .surviving = surv.items,
            .abi_witness_pool = self.abi_hook.witness_pool.items,
        };

        var out: squeeze.Writer = .{ .by = {}, .a = a };
        try encodeSnapshot(&out, &snap);
        logTimes(
            "saved v2 bytes={} surv={} budget_refused={} r0_budget={} spent={} fsr={} lcgr={} sens={} sens_ov={} min_hr={} clones={} bspec={} ov={}",
            .{
                out.bytes.items.len,
                surv.items.len,
                snap.budget_refused,
                snap.round0_budget,
                snap.total_growth_spent,
                snap.first_sensitive_round,
                snap.last_clean_growth_round,
                snap.sensitive_fns.len,
                snap.sensitive_overflow,
                snap.min_safe_headroom,
                snap.clone_count,
                snap.blocked_specs.len,
                snap.r0_call_overrides.len,
            },
        );
        try store.calls.save(store.context, module, out.bytes.items, team);
    }
};

const RawRef = struct {
    kind: enum(u8) { rodata, global, thread, extern_ },
    lhs: u32,
};

fn collectRawRefs(out_a: Allocator, tmp_a: Allocator, f: *const Function) Allocator.Error![]const RawRef {
    var refs: ArrayListUnmanaged(RawRef) = .empty;
    const ops = f.insts.items(.op);
    const lhss = f.insts.items(.lhs);
    for (ops, lhss) |op, lhs| {
        const kind: @FieldType(RawRef, "kind") = switch (op) {
            .str_ptr => .rodata,
            .global_addr => .global,
            .thread_addr => .thread,
            .extern_addr => .extern_,
            else => continue,
        };
        try refs.append(tmp_a, .{ .kind = kind, .lhs = lhs });
    }
    return if (refs.items.len == 0) &.{} else try out_a.dupe(RawRef, refs.items);
}

fn mergeRawRefs(
    a: Allocator,
    refs: []const RawRef,
    tables_start: u32,
    peval_end: u32,
    masks_off: u32,
    used_rodata: *AutoHashMapUnmanaged(u32, void),
    used_globals: *AutoHashMapUnmanaged(u32, void),
    used_threads: *AutoHashMapUnmanaged(u32, void),
    used_externs: *AutoHashMapUnmanaged(u32, void),
) !void {
    for (refs) |r| {
        switch (r.kind) {
            .rodata => {
                if (r.lhs >= tables_start and r.lhs < peval_end) continue;
                if (masks_off != NONE and r.lhs == masks_off) continue;
                try used_rodata.put(a, r.lhs, {});
            },
            .global => try used_globals.put(a, r.lhs, {}),
            .thread => try used_threads.put(a, r.lhs, {}),
            .extern_ => try used_externs.put(a, r.lhs, {}),
        }
    }
}

fn collectSurvivingRefs(
    a: Allocator,
    f: *const Function,
    tables_start: u32,
    peval_end: u32,
    masks_off: u32,
    used_rodata: *AutoHashMapUnmanaged(u32, void),
    used_globals: *AutoHashMapUnmanaged(u32, void),
    used_threads: *AutoHashMapUnmanaged(u32, void),
    used_externs: *AutoHashMapUnmanaged(u32, void),
) !void {
    const ops = f.insts.items(.op);
    const lhss = f.insts.items(.lhs);
    for (ops, lhss) |op, lhs| {
        switch (op) {
            .str_ptr => {
                if (lhs >= tables_start and lhs < peval_end) continue;
                if (masks_off != NONE and lhs == masks_off) continue;
                try used_rodata.put(a, lhs, {});
            },
            .global_addr => try used_globals.put(a, lhs, {}),
            .thread_addr => try used_threads.put(a, lhs, {}),
            .extern_addr => try used_externs.put(a, lhs, {}),
            else => {},
        }
    }
}

const OwnerPair = struct {
    fns: [4]u32 = @splat(NONE),
    idxs: [4]u32 = @splat(0),

    fn add(self: *OwnerPair, fn_id: u32, local_idx: u32) void {
        for (0..4) |k| {
            if (self.fns[k] == fn_id) return;
            if (self.fns[k] == NONE) {
                self.fns[k] = fn_id;
                self.idxs[k] = local_idx;
                return;
            }
        }
        self.fns[2] = self.fns[3];
        self.idxs[2] = self.idxs[3];
        self.fns[3] = fn_id;
        self.idxs[3] = local_idx;
    }
};

fn buildOffsetWitnesses(
    a: Allocator,
    used: *const AutoHashMapUnmanaged(u32, void),
    owners: AutoHashMapUnmanaged(u32, OwnerPair),
    allow_interior_delta: bool,
) ![]OffsetWitness {
    const BaseEntry = struct { off: u32, ow: OwnerPair };
    var bases: []BaseEntry = &.{};
    if (allow_interior_delta and owners.count() != 0) {
        bases = try a.alloc(BaseEntry, owners.count());
        var bit = owners.iterator();
        var bi: usize = 0;
        while (bit.next()) |e| : (bi += 1) {
            bases[bi] = .{ .off = e.key_ptr.*, .ow = e.value_ptr.* };
        }
        sort.pdq(BaseEntry, bases, {}, struct {
            fn less(_: void, x: BaseEntry, y: BaseEntry) bool {
                return x.off < y.off;
            }
        }.less);
    }

    var list: ArrayListUnmanaged(OffsetWitness) = .empty;
    try list.ensureTotalCapacity(a, used.count());
    var it = used.keyIterator();
    while (it.next()) |key| {
        const off = key.*;
        if (owners.get(off)) |ow| {
            list.appendAssumeCapacity(.{
                .old_off = off,
                .delta = 0,
                .fns = ow.fns,
                .idxs = ow.idxs,
            });
        } else if (allow_interior_delta and bases.len != 0) {
            const idx = sort.upperBound(BaseEntry, bases, off, struct {
                fn cmp(target: u32, item: BaseEntry) math.Order {
                    return math.order(target, item.off);
                }
            }.cmp);
            if (idx != 0) {
                const base = bases[idx - 1];
                list.appendAssumeCapacity(.{
                    .old_off = off,
                    .delta = off - base.off,
                    .fns = base.ow.fns,
                    .idxs = base.ow.idxs,
                });
            } else {
                list.appendAssumeCapacity(.{ .old_off = off });
            }
        } else {
            list.appendAssumeCapacity(.{ .old_off = off });
        }
    }
    sort.pdq(OffsetWitness, list.items, {}, struct {
        fn less(_: void, x: OffsetWitness, y: OffsetWitness) bool {
            return x.old_off < y.old_off;
        }
    }.less);
    return list.items;
}

fn buildExternEntries(
    a: Allocator,
    used: *const AutoHashMapUnmanaged(u32, void),
    module: *const Module,
) ![]ExternEntry {
    var list: ArrayListUnmanaged(ExternEntry) = .empty;
    try list.ensureTotalCapacity(a, used.count());
    var it = used.keyIterator();
    while (it.next()) |key| {
        const sym = key.*;
        if (sym >= module.extern_syms.items.len) continue;
        list.appendAssumeCapacity(.{
            .old_sym = sym,
            .name = try a.dupe(u8, module.extern_syms.items[sym]),
        });
    }
    sort.pdq(ExternEntry, list.items, {}, struct {
        fn less(_: void, x: ExternEntry, y: ExternEntry) bool {
            return x.old_sym < y.old_sym;
        }
    }.less);
    return list.items;
}

// ============================================================================
// Pre-`rounds` Canonical Index (parallel across workers)
// ============================================================================

const IdTable = struct {
    const inline_cap = 32;
    inline_buf: [inline_cap]u32 = undefined,
    len: u32 = 0,
    overflow: ArrayListUnmanaged(u32) = .empty,
    index: AutoHashMapUnmanaged(u32, u32) = .empty,

    fn slice(t: *const IdTable) []const u32 {
        return if (t.overflow.items.len != 0) t.overflow.items else t.inline_buf[0..t.len];
    }

    fn find(t: *const IdTable, raw: u32) ?u32 {
        if (t.index.count() != 0) return t.index.get(raw);
        for (t.slice(), 0..) |v, idx| if (v == raw) return @intCast(idx);
        return null;
    }

    fn intern(t: *IdTable, a: Allocator, raw: u32) Allocator.Error!u32 {
        if (t.find(raw)) |local| return local;
        const local: u32 = @intCast(t.slice().len);
        if (t.overflow.items.len == 0 and t.len < inline_cap) {
            t.inline_buf[t.len] = raw;
            t.len += 1;
            return local;
        }
        if (t.overflow.items.len == 0) {
            try t.overflow.ensureTotalCapacity(a, inline_cap * 2);
            t.overflow.appendSliceAssumeCapacity(t.inline_buf[0..t.len]);
            try t.index.ensureTotalCapacity(a, inline_cap * 2);
            for (t.overflow.items, 0..) |v, idx| t.index.putAssumeCapacity(v, @intCast(idx));
        }
        try t.overflow.append(a, raw);
        try t.index.put(a, raw, local);
        return local;
    }
};

const LocalRefs = struct {
    fns: IdTable = .{},
    rodata: IdTable = .{},
    globals: IdTable = .{},
    externs: IdTable = .{},
    threads: IdTable = .{},
    devirt_sites: IdTable = .{},
};

const GlobalPiece = struct { at: u32, len: u32 };

fn collectGlobalPieces(a: Allocator, m: *const Module) Allocator.Error![]GlobalPiece {
    var list: ArrayListUnmanaged(GlobalPiece) = .empty;
    for (m.pieces.items) |p| {
        if (p.global) try list.append(a, .{ .at = p.at, .len = p.len });
    }
    sort.pdq(GlobalPiece, list.items, {}, struct {
        fn less(_: void, x: GlobalPiece, y: GlobalPiece) bool {
            return if (x.at != y.at) x.at < y.at else x.len < y.len;
        }
    }.less);
    var n: usize = 0;
    for (list.items) |p| {
        if (n != 0) {
            const last = &list.items[n - 1];
            if (p.at < last.at + last.len or p.at == last.at) {
                last.len = @max(last.len, p.at + p.len - last.at);
                continue;
            }
        }
        list.items[n] = p;
        n += 1;
    }
    return list.items[0..n];
}

fn findGlobalPiece(pieces: []const GlobalPiece, at: u32) ?usize {
    const i = sort.upperBound(GlobalPiece, pieces, at, struct {
        fn order(place: u32, p: GlobalPiece) math.Order {
            return math.order(place, p.at);
        }
    }.order);
    if (i == 0) return null;
    const p = pieces[i - 1];
    return if (at - p.at < p.len) i - 1 else null;
}

const Fixed = meta.Elem(@FieldType(@FieldType(Module, "fixed"), "items"));

fn findFixed(m: *const Module, offset: u32) ?Fixed {
    const n = sort.partitionPoint(Fixed, m.fixed.items, offset, struct {
        fn before(at: u32, p: Fixed) bool {
            return p.at + p.len <= at;
        }
    }.before);
    if (n == m.fixed.items.len) return null;
    const part = m.fixed.items[n];
    return if (part.at <= offset) part else null;
}

fn fixedPointers(m: *const Module, offset: u32, len: u32) []const ssa.DataPointer {
    const list = m.data_pointers.items;
    const before = struct {
        fn before(at: u32, p: ssa.DataPointer) bool {
            return p.at + 8 <= at;
        }
    }.before;
    const first = sort.partitionPoint(ssa.DataPointer, list, offset, before);
    const last = sort.partitionPoint(ssa.DataPointer, list, offset +| len +| 7, before);
    return list[first..last];
}

fn hashRodataWithVtables(
    h: *Hash,
    scratch: Allocator,
    m: *const Module,
    offset: u32,
    len: u32,
    refs: *LocalRefs,
) Allocator.Error!void {
    const all = m.rodata.items;
    if (offset > all.len) {
        digest.add(h, false);
        return;
    }
    digest.add(h, true);
    const avail: u32 = @intCast(@min(@as(usize, len), all.len - offset));
    const entries = m.vtable_entries.items;
    const first = sort.partitionPoint(ssa.VtableEntry, entries, offset, struct {
        fn before(at: u32, e: ssa.VtableEntry) bool {
            return e.rodata_offset + 4 <= at;
        }
    }.before);
    var count: u32 = 0;
    for (entries[first..]) |e| {
        if (e.rodata_offset >= offset + avail) break;
        const live = e.callee < m.functions.items.len and !m.functions.items[e.callee].absent();
        const local_callee: u32 = if (live) try refs.fns.intern(scratch, e.callee) else NONE;
        digest.add(h, .{ e.rodata_offset -| offset, e.rodata_offset < offset, live, local_callee });
        count += 1;
    }
    digest.add(h, count);
    digest.add(h, all[offset..][0..avail]);
}

fn hashFixedGlobalWorklist(
    h: *Hash,
    scratch: Allocator,
    m: *const Module,
    root_off: u32,
    refs: *LocalRefs,
) Allocator.Error!bool {
    const WorkItem = struct { off: u32, depth: u8 };
    var queue: [max_fixed_nodes]WorkItem = undefined;
    var visited: [max_fixed_nodes]u32 = undefined;
    var q_head: usize = 0;
    var q_tail: usize = 1;
    var visited_len: usize = 1;
    queue[0] = .{ .off = root_off, .depth = 0 };
    visited[0] = root_off;

    while (q_head < q_tail) : (q_head += 1) {
        const item = queue[q_head];
        const off = item.off;
        const part = findFixed(m, off) orelse {
            digest.add(h, false);
            continue;
        };
        digest.add(h, true);
        const len = part.at + part.len - off;
        digest.add(h, m.globals.items[off..][0..len]);
        const pointers = fixedPointers(m, off, len);
        digest.add(h, pointers.len);
        for (pointers) |p| {
            const materializes = p.tables.len == 0;
            digest.add(h, .{ p.at -% off, p.len, materializes, meta.activeTag(p.target) });
            if (!materializes) continue;
            switch (p.target) {
                .rodata => |at| {
                    const can_place = p.len != 0 or p.object == at;
                    digest.add(h, can_place);
                    if (!can_place) continue;
                    digest.add(h, try refs.rodata.intern(scratch, at));
                    try hashRodataWithVtables(h, scratch, m, at, p.len, refs);
                },
                .global => |at| {
                    const can_place = p.len != 0 or p.object == at;
                    digest.add(h, can_place);
                    if (!can_place) continue;
                    digest.add(h, try refs.globals.intern(scratch, at));
                    var seen = false;
                    for (visited[0..visited_len]) |v| {
                        if (v == at) {
                            seen = true;
                            break;
                        }
                    }
                    digest.add(h, seen);
                    if (seen) continue;
                    if (item.depth + 1 >= max_fixed_depth or q_tail >= max_fixed_nodes) return false;
                    visited[visited_len] = at;
                    visited_len += 1;
                    queue[q_tail] = .{ .off = at, .depth = item.depth + 1 };
                    q_tail += 1;
                },
                .function => |fn_id| {
                    const live = fn_id < m.functions.items.len and !m.functions.items[fn_id].absent();
                    const local_fn: u32 = if (live) try refs.fns.intern(scratch, fn_id) else NONE;
                    digest.add(h, .{ live, local_fn });
                },
                .external => {},
            }
        }
    }
    return true;
}

const inst_fields = std.enums.values(meta.FieldEnum(ssa.Inst));
const fn_lists = .{ "blocks", "block_preds", "phi_incomings", "call_args" };

fn hashCanonicalBody(h: *Hash, scratch: Allocator, f: *const Function, refs: *LocalRefs) Allocator.Error!void {
    const ops = f.insts.items(.op);
    const lhss = f.insts.items(.lhs);
    const auxs = f.insts.items(.aux);
    for (ops, lhss, auxs) |op, lhs, aux| {
        switch (op) {
            .call, .fn_ptr => _ = try refs.fns.intern(scratch, aux),
            .load32 => if (aux != NONE) {
                _ = try refs.devirt_sites.intern(scratch, aux);
            },
            .str_ptr => _ = try refs.rodata.intern(scratch, lhs),
            .global_addr => _ = try refs.globals.intern(scratch, lhs),
            .extern_addr => _ = try refs.externs.intern(scratch, lhs),
            .thread_addr => _ = try refs.threads.intern(scratch, lhs),
            else => {},
        }
    }
    inline for (comptime meta.fieldNames(Function)) |name| {
        if (comptime mem.eql(u8, name, "name")) continue;
        if (comptime mem.eql(u8, name, "insts")) {
            const columns = f.insts.slice();
            digest.add(h, f.insts.len);
            inline for (inst_fields) |field| {
                if (comptime field == .lhs) {
                    const lhs_col = columns.items(.lhs);
                    var start: usize = 0;
                    for (ops, lhs_col, 0..) |op, val, idx| {
                        const table: ?*const IdTable = switch (op) {
                            .str_ptr => &refs.rodata,
                            .global_addr => &refs.globals,
                            .extern_addr => &refs.externs,
                            .thread_addr => &refs.threads,
                            else => null,
                        };
                        if (table) |t| {
                            h.update(mem.sliceAsBytes(lhs_col[start..idx]));
                            digest.add(h, t.find(val).?);
                            start = idx + 1;
                        }
                    }
                    h.update(mem.sliceAsBytes(lhs_col[start..]));
                } else if (comptime field == .aux) {
                    const aux_col = columns.items(.aux);
                    var start: usize = 0;
                    for (ops, aux_col, 0..) |op, val, idx| {
                        const local: ?u32 = switch (op) {
                            .call, .fn_ptr => refs.fns.find(val).?,
                            .load32 => if (val != NONE) refs.devirt_sites.find(val).? else null,
                            else => null,
                        };
                        if (local) |id| {
                            h.update(mem.sliceAsBytes(aux_col[start..idx]));
                            digest.add(h, id);
                            start = idx + 1;
                        }
                    }
                    h.update(mem.sliceAsBytes(aux_col[start..]));
                } else {
                    const T = @FieldType(ssa.Inst, @tagName(field));
                    digest.add(h, @as([]const T, columns.items(field)));
                }
            }
        } else digest.add(h, @field(f, name));
    }
}

fn rodataOverlapHash(scratch: Allocator, f: *const Function) Allocator.Error!u64 {
    var rodata: IdTable = .{};
    const ops = f.insts.items(.op);
    const lhss = f.insts.items(.lhs);
    const rhss = f.insts.items(.rhs);
    for (ops, lhss) |op, lhs| {
        if (op == .str_ptr) {
            _ = try rodata.intern(scratch, lhs);
        }
    }
    const count = rodata.slice().len;
    if (count < 2) return 0;
    const Span = struct { off: u32, end: u64, local: u32 };
    const spans = try scratch.alloc(Span, count);
    for (rodata.slice(), 0..) |off, local| spans[local] = .{ .off = off, .end = off, .local = @intCast(local) };
    for (ops, lhss, rhss) |op, lhs, rhs| {
        if (op != .str_ptr) continue;
        const local = rodata.find(lhs).?;
        spans[local].end = @max(spans[local].end, @as(u64, lhs) + rhs);
    }
    sort.pdq(Span, spans, {}, struct {
        fn less(_: void, x: Span, y: Span) bool {
            return if (x.off != y.off) x.off < y.off else x.local < y.local;
        }
    }.less);
    var h = hash.Wyhash.init(0);
    var overlaps: u32 = 0;
    for (spans, 0..) |x, idx| {
        for (spans[idx + 1 ..]) |y| {
            if (y.off >= x.end) break;
            digest.add(&h, .{ x.local, y.local, y.off - x.off });
            overlaps += 1;
        }
    }
    digest.add(&h, overlaps);
    return h.final();
}

fn globalOverlapHash(
    scratch: Allocator,
    m: *const Module,
    pieces: []const GlobalPiece,
    f: *const Function,
) Allocator.Error!u64 {
    var globals: IdTable = .{};
    for (f.insts.items(.op), f.insts.items(.lhs)) |op, lhs| {
        if (op == .global_addr) {
            _ = try globals.intern(scratch, lhs);
        }
    }
    const list = globals.slice();
    if (list.len < 2) return 0;
    const Entry = struct { off: u32, local: u32 };
    const entries = try scratch.alloc(Entry, list.len);
    for (list, 0..) |off, local| entries[local] = .{ .off = off, .local = @intCast(local) };
    sort.pdq(Entry, entries, {}, struct {
        fn less(_: void, x: Entry, y: Entry) bool {
            return x.off < y.off;
        }
    }.less);
    var h = hash.Wyhash.init(0);
    var overlaps: u32 = 0;
    for (entries, 0..) |x, idx| {
        const piece_a = if (pieces.len != 0) findGlobalPiece(pieces, x.off) else null;
        const fixed_a = findFixed(m, x.off);
        for (entries[idx + 1 ..]) |y| {
            const delta = y.off - x.off;
            const same = if (pieces.len != 0)
                (piece_a != null and piece_a == findGlobalPiece(pieces, y.off))
            else if (fixed_a) |fa|
                (y.off < fa.at + fa.len)
            else
                (delta <= 4096);
            if (!same) break;
            digest.add(&h, .{ x.local, y.local, delta });
            overlaps += 1;
        }
    }
    digest.add(&h, overlaps);
    return h.final();
}

const PreIndex = struct {
    pre_fns: []PreFn,
    ref_fns: []u32,
    fn_rodata_refs: [][]u32,
    fn_global_refs: [][]u32,
    fn_thread_refs: [][]u32,
    pre_call_off: []u32,
    pre_call_data: []u32,
    rodata_owners: AutoHashMapUnmanaged(u32, OwnerPair),
    global_owners: AutoHashMapUnmanaged(u32, OwnerPair),
    thread_owners: AutoHashMapUnmanaged(u32, OwnerPair),
    has_profile: bool,
    has_fixed_overflow: bool,
    uncacheable: []bool,
};

fn computeRootPins(a: Allocator, m: *const Module) ![]u8 {
    const n = m.functions.items.len;
    const flags = try a.alloc(u8, n);
    @memset(flags, 0);
    if (m.entries) |entries| {
        for (entries) |id| {
            if (id < n) {
                flags[id] |= 1 << 0;
            }
        }
    }
    for (m.exports) |exp| {
        if (exp.function < n) {
            flags[exp.function] |= 1 << 1;
        }
    }
    if (m.personality) |id| {
        if (id < n) {
            flags[id] |= 1 << 2;
        }
    }
    for (m.vtable_entries.items) |e| {
        if (e.callee < n) {
            flags[e.callee] |= 1 << 3;
        }
    }
    for (m.data_pointers.items) |p| {
        if (p.target == .function and p.target.function < n) {
            flags[p.target.function] |= 1 << 4;
        }
    }
    for (m.definitions.items) |d| {
        if (d.at == .code and d.at.code.function < n) {
            flags[d.at.code.function] |= 1 << 5;
        }
    }
    return flags;
}

fn buildPreIndex(a: Allocator, m: *const Module, team: ?*ssa.jobs.Team) !PreIndex {
    const funcs = m.functions.items;
    const n = funcs.len;
    const pre_fns = try a.alloc(PreFn, n);
    @memset(pre_fns, .{});
    const uncacheable = try a.alloc(bool, n);
    @memset(uncacheable, false);
    const fixed_overflow = try a.alloc(bool, n);
    @memset(fixed_overflow, false);
    const fn_refs_fns = try a.alloc([]u32, n);
    @memset(fn_refs_fns, &.{});
    const fn_rodata_refs = try a.alloc([]u32, n);
    @memset(fn_rodata_refs, &.{});
    const fn_global_refs = try a.alloc([]u32, n);
    @memset(fn_global_refs, &.{});
    const fn_thread_refs = try a.alloc([]u32, n);
    @memset(fn_thread_refs, &.{});

    var has_profile = false;
    var active: ArrayListUnmanaged(usize) = .empty;
    try active.ensureTotalCapacity(a, n);
    for (funcs, 0..) |*f, i| {
        if (f.profile_count != 0) has_profile = true;
        if (f.absent()) continue;
        active.appendAssumeCapacity(i);
    }

    const pieces = try collectGlobalPieces(a, m);
    const root_flags = try computeRootPins(a, m);

    const workers = if (active.items.len < ssa.jobs.team_min) null else team;
    var scratch_arena = heap.ArenaAllocator.init(heap.smp_allocator);
    defer scratch_arena.deinit();

    const Batch = struct {
        module: *const Module,
        pieces: []const GlobalPiece,
        root_flags: []const u8,
        output: ssa.jobs.Output,
        pre_fns: []PreFn,
        uncacheable: []bool,
        fixed_overflow: []bool,
        fn_refs_fns: [][]u32,
        fn_rodata_refs: [][]u32,
        fn_global_refs: [][]u32,
        fn_thread_refs: [][]u32,
        failed: ssa.jobs.First(anyerror),

        fn run(self: *@This(), id: usize, lane: usize, core: *ssa.jobs.Scratch) void {
            if (self.failed.skips(id)) return;
            self.one(id, lane, core.allocator()) catch |err| self.failed.put(lane, id, err);
        }

        fn one(self: *@This(), id: usize, lane: usize, scratch: Allocator) !void {
            const out_a = self.output.lane(lane);
            const m_ptr = self.module;
            const f = &m_ptr.functions.items[id];
            self.pre_fns[id].absent = false;
            self.pre_fns[id].name_hash = hash.Wyhash.hash(0, f.name);
            var sh = hash.Wyhash.init(0);
            digest.add(&sh, .{
                f.machine != null,
                f.param_count,
                f.ret_type,
                f.convention,
                f.attrs.cold,
                f.attrs.noreturn_,
                f.attrs.inlining,
                f.profile_count,
                f.profile_cold,
                self.root_flags[id],
            });
            digest.add(&sh, f.param_types[0..f.param_count]);
            self.pre_fns[id].sig_hash = sh.final();
            self.pre_fns[id].root_pinned = self.root_flags[id] != 0;
            if (f.machine) |mach| {
                var refs: LocalRefs = .{};
                var h = Hash.init(.{});
                digest.add(&h, @as(u8, 1));
                digest.add(&h, .{
                    f.param_noalias_mask,
                    f.attrs,
                    f.param_count,
                    f.ret_type,
                    f.convention,
                    f.system_heap,
                    f.profile_count,
                    f.profile_cold,
                    self.root_flags[id],
                });
                digest.add(&h, f.param_types[0..f.param_count]);
                digest.add(&h, .{
                    mach.alignment,
                    mach.frame,
                    mach.text,
                    mach.vendor,
                    mach.touches,
                    mach.one,
                    mach.cfi.len,
                    mach.refs.len,
                    mach.fields.len,
                });
                digest.add(&h, mach.code);
                for (mach.cfi) |c| {
                    digest.add(&h, .{ c.start, c.end, c.simple });
                    digest.add(&h, c.cfa);
                }
                for (mach.refs) |ref| {
                    digest.add(&h, .{ ref.at, ref.register, ref.part, meta.activeTag(ref.kind) });
                    switch (ref.kind) {
                        .call, .function => |fid| digest.add(&h, try refs.fns.intern(scratch, fid)),
                        .rodata => |off| digest.add(&h, try refs.rodata.intern(scratch, off)),
                        .global => |off| digest.add(&h, try refs.globals.intern(scratch, off)),
                        .external => |sym| {
                            if (sym >= m_ptr.extern_syms.items.len) {
                                self.uncacheable[id] = true;
                                return;
                            }
                            digest.add(&h, try refs.externs.intern(scratch, sym));
                            digest.add(&h, m_ptr.extern_syms.items[sym]);
                        },
                        .thread => |th| {
                            digest.add(&h, try refs.threads.intern(scratch, th.number));
                            digest.add(&h, th.offset);
                        },
                    }
                }
                for (mach.fields) |field| {
                    digest.add(&h, .{ field.data, field.kind, field.addend, meta.activeTag(field.target) });
                    if (field.data) {
                        digest.add(&h, try refs.globals.intern(scratch, field.at));
                    } else {
                        digest.add(&h, field.at);
                    }
                    switch (field.target) {
                        .code => |off| digest.add(&h, off),
                        .global => |off| digest.add(&h, try refs.globals.intern(scratch, off)),
                        .absolute => |val| digest.add(&h, val),
                        .symbol => |sym| {
                            if (sym >= m_ptr.extern_syms.items.len) {
                                self.uncacheable[id] = true;
                                return;
                            }
                            digest.add(&h, try refs.externs.intern(scratch, sym));
                            digest.add(&h, m_ptr.extern_syms.items[sym]);
                        },
                        .thread => |th| {
                            digest.add(&h, try refs.threads.intern(scratch, th.number));
                            digest.add(&h, th.offset);
                        },
                        .tls_index => {},
                    }
                }
                h.final(&self.pre_fns[id].local_hash);
                const fns_slice = refs.fns.slice();
                if (fns_slice.len != 0) self.fn_refs_fns[id] = try out_a.dupe(u32, fns_slice);
                return;
            }
            if (f.insts.len == 0) {
                self.uncacheable[id] = true;
                return;
            }
            var refs: LocalRefs = .{};
            var h = Hash.init(.{});
            digest.add(&h, @as(u8, 0));
            try hashCanonicalBody(&h, scratch, f, &refs);
            digest.add(&h, self.root_flags[id]);

            for (refs.externs.slice()) |sym_id| {
                if (sym_id >= m_ptr.extern_syms.items.len) {
                    self.uncacheable[id] = true;
                    return;
                }
                digest.add(&h, m_ptr.extern_syms.items[sym_id]);
            }
            const ops = f.insts.items(.op);
            const lhss = f.insts.items(.lhs);
            const rhss = f.insts.items(.rhs);
            for (ops, lhss, rhss) |op, lhs, rhs| {
                if (op == .str_ptr) try hashRodataWithVtables(&h, scratch, m_ptr, lhs, rhs, &refs);
            }
            digest.add(&h, try rodataOverlapHash(scratch, f));

            const initial_globals = refs.globals.slice().len;
            for (0..initial_globals) |g_idx| {
                const off = refs.globals.slice()[g_idx];
                if (!try hashFixedGlobalWorklist(&h, scratch, m_ptr, off, &refs)) {
                    self.uncacheable[id] = true;
                    self.fixed_overflow[id] = true;
                    return;
                }
            }
            digest.add(&h, try globalOverlapHash(scratch, m_ptr, self.pieces, f));

            const takes_world = m_ptr.devirt.visibility.fn_takes_world.len == 0 or
                (id < m_ptr.devirt.visibility.fn_takes_world.len and m_ptr.devirt.visibility.fn_takes_world[id]);
            digest.add(&h, takes_world);
            const site_ids = refs.devirt_sites.slice();
            if (takes_world and site_ids.len != 0) {
                const caller_crate: u32 = if (id < m_ptr.devirt.visibility.fn_crate.len)
                    m_ptr.devirt.visibility.fn_crate[id]
                else
                    NONE;
                for (site_ids) |site_id| {
                    if (site_id >= m_ptr.devirt.sites.len) {
                        self.uncacheable[id] = true;
                        return;
                    }
                    const site = m_ptr.devirt.sites[site_id];
                    digest.add(&h, .{
                        site.digest,
                        site.closed,
                        site.open,
                        site.concrete_count,
                        site.slot_offset,
                        site.targets_len,
                    });
                    const targets = m_ptr.devirt.targets[site.targets_start..][0..site.targets_len];
                    for (targets) |t| {
                        const vis = if (m_ptr.devirt.visibility.crate_count != 0 and caller_crate != NONE)
                            m_ptr.devirt.targetVisible(caller_crate, t)
                        else
                            true;
                        const live = t.callee < m_ptr.functions.items.len and !m_ptr.functions.items[t.callee].absent();
                        const local_fn: u32 = if (live) try refs.fns.intern(scratch, t.callee) else NONE;
                        const local_ro = try refs.rodata.intern(scratch, t.span_offset);
                        digest.add(&h, .{
                            t.type_digest,
                            t.refused,
                            t.span_len,
                            t.vtable_offset -% t.span_offset,
                            vis,
                            live,
                            local_fn,
                            local_ro,
                        });
                    }
                }
            }

            h.final(&self.pre_fns[id].local_hash);
            const fns_slice = refs.fns.slice();
            if (fns_slice.len != 0) self.fn_refs_fns[id] = try out_a.dupe(u32, fns_slice);
            const ro_slice = refs.rodata.slice();
            if (ro_slice.len != 0) self.fn_rodata_refs[id] = try out_a.dupe(u32, ro_slice);
            const gl_slice = refs.globals.slice();
            if (gl_slice.len != 0) self.fn_global_refs[id] = try out_a.dupe(u32, gl_slice);
            const th_slice = refs.threads.slice();
            if (th_slice.len != 0) self.fn_thread_refs[id] = try out_a.dupe(u32, th_slice);
        }
    };

    var batch: Batch = .{
        .module = m,
        .pieces = pieces,
        .root_flags = root_flags,
        .output = .{ .child = a },
        .pre_fns = pre_fns,
        .uncacheable = uncacheable,
        .fixed_overflow = fixed_overflow,
        .fn_refs_fns = fn_refs_fns,
        .fn_rodata_refs = fn_rodata_refs,
        .fn_global_refs = fn_global_refs,
        .fn_thread_refs = fn_thread_refs,
        .failed = try .init(scratch_arena.allocator(), workers),
    };
    try ssa.jobs.each(workers, m, active.items, &batch, Batch.run);
    try batch.failed.check();

    // Flatten ref_fns pool and record owner witnesses for rodata/global/thread offsets.
    var total_refs: usize = 0;
    for (fn_refs_fns) |s| total_refs += s.len;
    const ref_fns = try a.alloc(u32, total_refs);
    var cursor: usize = 0;
    var rodata_owners: AutoHashMapUnmanaged(u32, OwnerPair) = .empty;
    var global_owners: AutoHashMapUnmanaged(u32, OwnerPair) = .empty;
    var thread_owners: AutoHashMapUnmanaged(u32, OwnerPair) = .empty;
    for (0..n) |i| {
        const s = fn_refs_fns[i];
        pre_fns[i].ref_fns_start = @intCast(cursor);
        pre_fns[i].ref_fns_len = @intCast(s.len);
        @memcpy(ref_fns[cursor..][0..s.len], s);
        cursor += s.len;
        if (uncacheable[i] or pre_fns[i].absent or m.functions.items[i].machine != null) continue;
        for (fn_rodata_refs[i], 0..) |off, idx| {
            const gop = try rodata_owners.getOrPut(a, off);
            if (!gop.found_existing) gop.value_ptr.* = .{};
            gop.value_ptr.add(@intCast(i), @intCast(idx));
        }
        for (fn_global_refs[i], 0..) |off, idx| {
            const gop = try global_owners.getOrPut(a, off);
            if (!gop.found_existing) gop.value_ptr.* = .{};
            gop.value_ptr.add(@intCast(i), @intCast(idx));
        }
        for (fn_thread_refs[i], 0..) |off, idx| {
            const gop = try thread_owners.getOrPut(a, off);
            if (!gop.found_existing) gop.value_ptr.* = .{};
            gop.value_ptr.add(@intCast(i), @intCast(idx));
        }
    }

    // Compute exact cyclic SCC DFS entry nodes for round-0 `effects` and `CallOrder`,
    // and capture the deduplicated pre-`rounds` direct-call CSR for round-0 override diffing.
    const pre_calls = try computeCyclicSccEntries(a, scratch_arena.allocator(), m, pre_fns, has_profile);

    var any_fixed_overflow = false;
    for (fixed_overflow) |ov| {
        if (ov) {
            any_fixed_overflow = true;
            break;
        }
    }

    return .{
        .pre_fns = pre_fns,
        .ref_fns = ref_fns,
        .fn_rodata_refs = fn_rodata_refs,
        .fn_global_refs = fn_global_refs,
        .fn_thread_refs = fn_thread_refs,
        .pre_call_off = pre_calls.offsets,
        .pre_call_data = pre_calls.edges,
        .rodata_owners = rodata_owners,
        .global_owners = global_owners,
        .thread_owners = thread_owners,
        .has_profile = has_profile,
        .has_fixed_overflow = any_fixed_overflow,
        .uncacheable = uncacheable,
    };
}

/// Computes exact cyclic SCC DFS entry nodes on direct `.call` edges for both `0..n-1` (`effects`)
/// and hottest-first (`CallOrder` when PGO is active). Acyclic nodes get `NONE`.
fn computeCyclicSccEntries(
    out_a: Allocator,
    scratch: Allocator,
    m: *const Module,
    pre_fns: []PreFn,
    has_profile: bool,
) !struct { offsets: []u32, edges: []u32 } {
    const funcs = m.functions.items;
    const n = funcs.len;
    if (n == 0) return .{ .offsets = &.{}, .edges = &.{} };

    // Build compact deduplicated direct-call CSR.
    const counts = try scratch.alloc(u32, n);
    @memset(counts, 0);
    var edges_buf: ArrayListUnmanaged(u32) = .empty;
    const offsets = try out_a.alloc(u32, n + 1);
    const seen_mark = try scratch.alloc(u32, n);
    @memset(seen_mark, 0);
    var epoch: u32 = 0;
    for (funcs, 0..) |*f, i| {
        offsets[i] = @intCast(edges_buf.items.len);
        if (f.absent() or f.machine != null or f.insts.len == 0) continue;
        epoch +%= 1;
        if (epoch == 0) {
            @memset(seen_mark, 0);
            epoch = 1;
        }
        const ops = f.insts.items(.op);
        const auxs = f.insts.items(.aux);
        var pos: usize = 0;
        while (mem.findScalarPos(ssa.Op, ops, pos, .call)) |ci| {
            pos = ci + 1;
            const id = auxs[ci];
            if (id >= n or seen_mark[id] == epoch) continue;
            seen_mark[id] = epoch;
            try edges_buf.append(out_a, id);
        }
    }
    offsets[n] = @intCast(edges_buf.items.len);

    // 1. Iterative Tarjan SCC.
    const index_of = try scratch.alloc(u32, n);
    const lowlink = try scratch.alloc(u32, n);
    const on_stack = try scratch.alloc(bool, n);
    const scc_of = try scratch.alloc(u32, n);
    @memset(index_of, NONE);
    @memset(on_stack, false);
    @memset(scc_of, NONE);

    const Frame = struct { id: u32, next: u32 };
    const call_stack = try scratch.alloc(Frame, n);
    const tarjan = try scratch.alloc(u32, n);
    var ts_len: usize = 0;
    var next_idx: u32 = 0;
    var scc_offsets: ArrayListUnmanaged(u32) = .empty;
    var scc_members: ArrayListUnmanaged(u32) = .empty;
    var scc_cyclic: ArrayListUnmanaged(bool) = .empty;
    try scc_members.ensureTotalCapacity(scratch, n);
    try scc_offsets.append(scratch, 0);

    for (0..n) |root| {
        if (index_of[root] != NONE) continue;
        index_of[root] = next_idx;
        lowlink[root] = next_idx;
        next_idx += 1;
        tarjan[ts_len] = @intCast(root);
        ts_len += 1;
        on_stack[root] = true;
        call_stack[0] = .{ .id = @intCast(root), .next = offsets[root] };
        var depth: usize = 1;
        while (depth != 0) {
            const top = &call_stack[depth - 1];
            const u = top.id;
            if (top.next < offsets[u + 1]) {
                const v = edges_buf.items[top.next];
                top.next += 1;
                if (index_of[v] == NONE) {
                    index_of[v] = next_idx;
                    lowlink[v] = next_idx;
                    next_idx += 1;
                    tarjan[ts_len] = v;
                    ts_len += 1;
                    on_stack[v] = true;
                    call_stack[depth] = .{ .id = v, .next = offsets[v] };
                    depth += 1;
                } else if (on_stack[v]) {
                    lowlink[u] = @min(lowlink[u], index_of[v]);
                }
                continue;
            }
            if (lowlink[u] == index_of[u]) {
                const cid: u32 = @intCast(scc_cyclic.items.len);
                const start: u32 = @intCast(scc_members.items.len);
                while (true) {
                    ts_len -= 1;
                    const w = tarjan[ts_len];
                    on_stack[w] = false;
                    scc_of[w] = cid;
                    scc_members.appendAssumeCapacity(w);
                    if (w == u) break;
                }
                const end: u32 = @intCast(scc_members.items.len);
                var is_cyc = (end - start) > 1;
                if (!is_cyc) {
                    for (edges_buf.items[offsets[u]..offsets[u + 1]]) |v| {
                        if (v == u) {
                            is_cyc = true;
                            break;
                        }
                    }
                }
                try scc_offsets.append(scratch, end);
                try scc_cyclic.append(scratch, is_cyc);
            }
            depth -= 1;
            if (depth != 0) {
                const parent = call_stack[depth - 1].id;
                lowlink[parent] = @min(lowlink[parent], lowlink[u]);
            }
        }
    }

    // 2. DFS discovery rank in `0..n-1` order -> `effects_scc_entry` (and `order_scc_entry` when !has_profile).
    const roots = try scratch.alloc(u32, n);
    for (roots, 0..) |*r, i| r.* = @intCast(i);
    const eff_rank = try computeDfsRanks(scratch, n, roots, offsets, edges_buf.items);
    assignSccEntries(pre_fns, scc_offsets.items, scc_members.items, scc_cyclic.items, eff_rank, true);
    if (!has_profile) {
        for (pre_fns) |*pf| pf.order_scc_entry = pf.effects_scc_entry;
    } else {
        mem.sortUnstable(u32, roots, funcs, struct {
            fn hotter(fs: []const Function, lhs: u32, rhs: u32) bool {
                const l = fs[lhs].profile_count;
                const r = fs[rhs].profile_count;
                return if (l == r) lhs < rhs else l > r;
            }
        }.hotter);
        const ord_rank = try computeDfsRanks(scratch, n, roots, offsets, edges_buf.items);
        assignSccEntries(pre_fns, scc_offsets.items, scc_members.items, scc_cyclic.items, ord_rank, false);
    }
    return .{ .offsets = offsets, .edges = edges_buf.items };
}

fn computeDfsRanks(scratch: Allocator, n: usize, roots: []const u32, offsets: []const u32, edges: []const u32) ![]u32 {
    const rank = try scratch.alloc(u32, n);
    @memset(rank, NONE);
    const Frame = struct { id: u32, next: u32 };
    const stack = try scratch.alloc(Frame, n);
    var next_rank: u32 = 0;
    for (roots) |root| {
        if (rank[root] != NONE) continue;
        rank[root] = next_rank;
        next_rank += 1;
        stack[0] = .{ .id = root, .next = offsets[root] };
        var depth: usize = 1;
        while (depth != 0) {
            const top = &stack[depth - 1];
            const end = offsets[top.id + 1];
            while (top.next < end) {
                const v = edges[top.next];
                top.next += 1;
                if (rank[v] != NONE) continue;
                rank[v] = next_rank;
                next_rank += 1;
                stack[depth] = .{ .id = v, .next = offsets[v] };
                depth += 1;
                break;
            } else {
                depth -= 1;
            }
        }
    }
    return rank;
}

fn assignSccEntries(
    pre_fns: []PreFn,
    scc_offsets: []const u32,
    scc_members: []const u32,
    scc_cyclic: []const bool,
    rank: []const u32,
    is_effects: bool,
) void {
    for (scc_cyclic, 0..) |is_cyc, cid| {
        if (!is_cyc) continue;
        const members = scc_members[scc_offsets[cid]..scc_offsets[cid + 1]];
        var best_node = members[0];
        var best_rank = rank[best_node];
        for (members[1..]) |u| {
            if (rank[u] < best_rank) {
                best_rank = rank[u];
                best_node = u;
            }
        }
        for (members) |u| {
            if (is_effects) pre_fns[u].effects_scc_entry = best_node else pre_fns[u].order_scc_entry = best_node;
        }
    }
}

// ============================================================================
// Wire Serialization (`squeeze`)
// ============================================================================

fn encodeFunctionRaw(w: *squeeze.Writer, f: *const Function) Allocator.Error!void {
    try w.one(u32, &f.param_noalias_mask);
    try w.one(ssa.Attributes, &f.attrs);
    try w.one(u8, &f.param_count);
    try w.all(f.param_types[0..f.param_count]);
    try w.one(ssa.IrType, &f.ret_type);
    try w.one(ssa.convention.Choice, &f.convention);
    try w.one(ssa.SystemHeap, &f.system_heap);
    try w.one(u64, &f.profile_count);
    try w.one(bool, &f.profile_cold);
    const n: u32 = @intCast(f.insts.len);
    try w.one(u32, &n);
    inline for (inst_fields) |field| try w.all(f.insts.items(field));
    inline for (fn_lists) |name| {
        const items = @field(f, name).items;
        const len: u32 = @intCast(items.len);
        try w.one(u32, &len);
        try w.all(items);
    }
}

fn decodeFunctionRaw(r: *squeeze.Reader, a: Allocator, f: *Function) !void {
    f.param_noalias_mask = try r.one(a, u32);
    f.attrs = try r.one(a, ssa.Attributes);
    f.param_count = try r.one(a, u8);
    if (f.param_count > ssa.MAX_PARAMS) return error.OutOfStep;
    @memset(&f.param_types, .void);
    try r.all(ssa.IrType, f.param_types[0..f.param_count]);
    f.ret_type = try r.one(a, ssa.IrType);
    f.convention = try r.one(a, ssa.convention.Choice);
    f.system_heap = try r.one(a, ssa.SystemHeap);
    f.profile_count = try r.one(a, u64);
    f.profile_cold = try r.one(a, bool);
    const n = try r.one(a, u32);
    f.insts = .{};
    try f.insts.resize(a, n);
    inline for (inst_fields) |field| try r.all(@FieldType(ssa.Inst, @tagName(field)), f.insts.items(field));
    inline for (fn_lists) |name| {
        const list = &@field(f, name);
        list.* = .empty;
        try list.resize(a, try r.one(a, u32));
        try r.all(meta.Elem(@TypeOf(list.items)), list.items);
    }
    if (r.bytes.len != 0) return error.OutOfStep;
}

fn writeSlice(w: *squeeze.Writer, comptime T: type, items: []const T) Allocator.Error!void {
    const len: u32 = @intCast(items.len);
    try w.one(u32, &len);
    for (items) |*item| try w.one(T, item);
}

fn readSlice(r: *squeeze.Reader, a: Allocator, comptime T: type) ![]T {
    const len = try r.one(a, u32);
    const out = try a.alloc(T, len);
    for (out) |*item| item.* = try r.one(a, T);
    return out;
}

fn writeRawBytes(w: *squeeze.Writer, data: []const u8) Allocator.Error!void {
    const len: u32 = @intCast(data.len);
    try w.one(u32, &len);
    try w.bytes.appendSlice(w.a, data);
}

fn readRawBytes(r: *squeeze.Reader, a: Allocator) ![]const u8 {
    const len = try r.one(a, u32);
    if (len > r.bytes.len) return error.OutOfStep;
    const out = r.bytes[0..len];
    r.bytes = r.bytes[len..];
    return out;
}

fn encodeSnapshot(w: *squeeze.Writer, s: *const Snapshot) Allocator.Error!void {
    try w.all(&snapshot_magic);
    var ver = snapshot_version;
    try w.one(u32, &ver);
    try w.one(u32, &s.n_pre);
    try w.one(u32, &s.n_post);
    try w.one(bool, &s.hot_cold_layout);
    try w.one(bool, &s.vectors);
    try w.one(bool, &s.has_profile);
    try w.one(u8, &s.word);
    try w.one(bool, &s.has_personality);
    try w.one(u32, &s.personality_id);
    try w.one(bool, &s.budget_refused);
    try w.one(u64, &s.round0_budget);
    try w.one(u64, &s.total_growth_spent);
    try w.one(u64, &s.max_site_growth);
    try w.one(u16, &s.first_sensitive_round);
    try w.one(u32, &s.tight_start_fn);
    try w.one(u16, &s.last_clean_growth_round);
    try w.one(bool, &s.sensitive_overflow);
    try w.one(u64, &s.min_safe_headroom);
    try w.all(&s.round_min_headroom);
    try w.one(u64, &s.min_safe_shortfall);
    try w.one(u16, &s.num_rounds);
    try w.one(u32, &s.old_tables_start);
    try w.one(u8, &s.clone_count);
    for (s.clones[0..s.clone_count]) |*cl| try w.one(inliner.InlineHook.CloneRecord, cl);
    try writeSlice(w, inliner.InlineHook.RedirectRecord, s.redirects);
    try w.one(bool, &s.blocked_specs_overflow);
    try writeSlice(w, inliner.InlineHook.BlockedSpec, s.blocked_specs);
    try writeSlice(w, inliner.InlineHook.CallOverride, s.r0_call_overrides);
    const r0p_len: u32 = @intCast(s.r0_call_pool.len);
    try w.one(u32, &r0p_len);
    try w.all(s.r0_call_pool);
    const pt_len: u32 = @intCast(s.peval_tables.len);
    try w.one(u32, &pt_len);
    for (s.peval_tables) |pt| {
        try w.one(u16, &pt.round);
        try w.one(u32, &pt.fn_id);
        try w.one(u32, &pt.rel_off);
        try writeRawBytes(w, pt.bytes);
    }
    try w.one(transfers.ComparisonInfo, &s.cmp_info);
    try w.one(u32, &s.short_copies_masks_rel_off);
    try w.one(u32, &s.short_copies_witness);
    try writeSlice(w, PreFn, s.pre_fns);
    const rlen: u32 = @intCast(s.pre_ref_fns.len);
    try w.one(u32, &rlen);
    try w.all(s.pre_ref_fns);
    try writeSlice(w, inliner.InlineHook.EdgeDelta, s.edge_deltas);
    try writeSlice(w, inliner.InlineHook.InlinedEdge, s.inlined_edges);
    try writeSlice(w, inliner.InlineHook.SccEntry, s.scc_entries);
    try writeSlice(w, inliner.InlineHook.SccEntry, s.effects_scc_entries);
    const sflen: u32 = @intCast(s.sensitive_fns.len);
    try w.one(u32, &sflen);
    try w.all(s.sensitive_fns);
    try writeSlice(w, inliner.InlineHook.RoundGrowth, s.round_growth);
    try writeSlice(w, OffsetWitness, s.rodata_witnesses);
    try writeSlice(w, OffsetWitness, s.global_witnesses);
    try writeSlice(w, OffsetWitness, s.thread_witnesses);
    const elen: u32 = @intCast(s.extern_entries.len);
    try w.one(u32, &elen);
    for (s.extern_entries) |e| {
        try w.one(u32, &e.old_sym);
        try writeRawBytes(w, e.name);
    }
    const slen: u32 = @intCast(s.surviving.len);
    try w.one(u32, &slen);
    for (s.surviving) |sv| {
        try w.one(u32, &sv.fn_id);
        try writeRawBytes(w, sv.mid_bytes);
        try writeRawBytes(w, sv.final_bytes);
        try w.one(ssa.Attributes, &sv.post_mid_effects);
        try w.one(ssa.Attributes, &sv.pre_final_effects);
        try w.one(ssa.Attributes, &sv.post_final_effects);
        try w.one(internal_abi.AbiHook.FnRecord, &sv.abi_rec);
        try w.one(u64, &sv.mid_rodata_overlap);
        try w.one(u64, &sv.mid_global_overlap);
        try w.one(u64, &sv.final_rodata_overlap);
        try w.one(u64, &sv.final_global_overlap);
        try w.one(bool, &sv.tail_cycle_hit);
    }
    const plen: u32 = @intCast(s.abi_witness_pool.len);
    try w.one(u32, &plen);
    try w.all(s.abi_witness_pool);
}

fn decodeSnapshot(a: Allocator, bytes: []const u8) !Snapshot {
    var r: squeeze.Reader = .{ .by = {}, .bytes = bytes };
    var magic: [4]u8 = undefined;
    try r.all(u8, &magic);
    if (!mem.eql(u8, &magic, &snapshot_magic)) return error.OutOfStep;
    const ver = try r.one(a, u32);
    if (ver != snapshot_version) return error.OutOfStep;
    var s: Snapshot = .{};
    s.n_pre = try r.one(a, u32);
    s.n_post = try r.one(a, u32);
    s.hot_cold_layout = try r.one(a, bool);
    s.vectors = try r.one(a, bool);
    s.has_profile = try r.one(a, bool);
    s.word = try r.one(a, u8);
    s.has_personality = try r.one(a, bool);
    s.personality_id = try r.one(a, u32);
    s.budget_refused = try r.one(a, bool);
    s.round0_budget = try r.one(a, u64);
    s.total_growth_spent = try r.one(a, u64);
    s.max_site_growth = try r.one(a, u64);
    s.first_sensitive_round = try r.one(a, u16);
    s.tight_start_fn = try r.one(a, u32);
    s.last_clean_growth_round = try r.one(a, u16);
    s.sensitive_overflow = try r.one(a, bool);
    s.min_safe_headroom = try r.one(a, u64);
    try r.all(u64, &s.round_min_headroom);
    s.min_safe_shortfall = try r.one(a, u64);
    s.num_rounds = try r.one(a, u16);
    s.old_tables_start = try r.one(a, u32);
    s.clone_count = try r.one(a, u8);
    if (s.clone_count > specialize.max_clones) return error.OutOfStep;
    for (s.clones[0..s.clone_count]) |*cl| cl.* = try r.one(a, inliner.InlineHook.CloneRecord);
    s.redirects = try readSlice(&r, a, inliner.InlineHook.RedirectRecord);
    s.blocked_specs_overflow = try r.one(a, bool);
    s.blocked_specs = try readSlice(&r, a, inliner.InlineHook.BlockedSpec);
    s.r0_call_overrides = try readSlice(&r, a, inliner.InlineHook.CallOverride);
    const r0p_len = try r.one(a, u32);
    const r0p_buf = try a.alloc(u32, r0p_len);
    try r.all(u32, r0p_buf);
    s.r0_call_pool = r0p_buf;
    const pt_len = try r.one(a, u32);
    const pt_buf = try a.alloc(PevalTable, pt_len);
    for (pt_buf) |*pt| {
        pt.round = try r.one(a, u16);
        pt.fn_id = try r.one(a, u32);
        pt.rel_off = try r.one(a, u32);
        pt.bytes = try readRawBytes(&r, a);
    }
    s.peval_tables = pt_buf;
    s.cmp_info = try r.one(a, transfers.ComparisonInfo);
    s.short_copies_masks_rel_off = try r.one(a, u32);
    s.short_copies_witness = try r.one(a, u32);
    s.pre_fns = try readSlice(&r, a, PreFn);
    if (s.pre_fns.len != s.n_pre) return error.OutOfStep;
    const rlen = try r.one(a, u32);
    const rbuf = try a.alloc(u32, rlen);
    try r.all(u32, rbuf);
    s.pre_ref_fns = rbuf;
    s.edge_deltas = try readSlice(&r, a, inliner.InlineHook.EdgeDelta);
    s.inlined_edges = try readSlice(&r, a, inliner.InlineHook.InlinedEdge);
    s.scc_entries = try readSlice(&r, a, inliner.InlineHook.SccEntry);
    s.effects_scc_entries = try readSlice(&r, a, inliner.InlineHook.SccEntry);
    const sflen = try r.one(a, u32);
    const sfbuf = try a.alloc(u32, sflen);
    try r.all(u32, sfbuf);
    s.sensitive_fns = sfbuf;
    s.round_growth = try readSlice(&r, a, inliner.InlineHook.RoundGrowth);
    s.rodata_witnesses = try readSlice(&r, a, OffsetWitness);
    s.global_witnesses = try readSlice(&r, a, OffsetWitness);
    s.thread_witnesses = try readSlice(&r, a, OffsetWitness);
    const elen = try r.one(a, u32);
    const ebuf = try a.alloc(ExternEntry, elen);
    for (ebuf) |*e| {
        e.old_sym = try r.one(a, u32);
        e.name = try readRawBytes(&r, a);
    }
    s.extern_entries = ebuf;
    const slen = try r.one(a, u32);
    const sbuf = try a.alloc(SurvFn, slen);
    for (sbuf) |*sv| {
        sv.fn_id = try r.one(a, u32);
        sv.mid_bytes = try readRawBytes(&r, a);
        sv.final_bytes = try readRawBytes(&r, a);
        sv.post_mid_effects = try r.one(a, ssa.Attributes);
        sv.pre_final_effects = try r.one(a, ssa.Attributes);
        sv.post_final_effects = try r.one(a, ssa.Attributes);
        sv.abi_rec = try r.one(a, internal_abi.AbiHook.FnRecord);
        sv.mid_rodata_overlap = try r.one(a, u64);
        sv.mid_global_overlap = try r.one(a, u64);
        sv.final_rodata_overlap = try r.one(a, u64);
        sv.final_global_overlap = try r.one(a, u64);
        sv.tail_cycle_hit = try r.one(a, bool);
    }
    s.surviving = sbuf;
    const plen = try r.one(a, u32);
    const pbuf = try a.alloc(u32, plen);
    try r.all(u32, pbuf);
    s.abi_witness_pool = pbuf;
    if (r.bytes.len != 0) return error.OutOfStep;

    // Validate all recorded indices, edge transitions, and offset arithmetic so malformed snapshots fall back cleanly.
    const n_with_clones: u64 = @as(u64, s.n_pre) + s.clone_count;
    if (s.n_post < n_with_clones) return error.OutOfStep;
    if (s.has_personality and s.personality_id >= s.n_pre) return error.OutOfStep;
    if (s.cmp_info.witness_len > s.cmp_info.witnesses.len) return error.OutOfStep;
    if (s.cmp_info.helper_id != NONE and s.cmp_info.helper_id >= s.n_post) return error.OutOfStep;
    if (s.short_copies_masks_rel_off != NONE) {
        _ = math.add(u32, s.old_tables_start, s.short_copies_masks_rel_off) catch return error.OutOfStep;
    }
    for (s.clones[0..s.clone_count]) |cl| {
        if (cl.creator >= s.n_pre or cl.key.target >= s.n_pre) return error.OutOfStep;
    }
    for (s.redirects) |redir| {
        if (redir.caller >= s.n_pre or redir.clone_idx >= s.clone_count) return error.OutOfStep;
    }
    for (s.blocked_specs) |bs| {
        if (bs.caller >= s.n_pre or bs.target >= s.n_pre or bs.blocker_clone_idx >= s.clone_count) {
            return error.OutOfStep;
        }
    }
    var prev_ov_fn: u32 = 0;
    for (s.r0_call_overrides, 0..) |ov, idx| {
        if (ov.fn_id >= s.n_pre) return error.OutOfStep;
        if (idx != 0 and ov.fn_id <= prev_ov_fn) return error.OutOfStep;
        prev_ov_fn = ov.fn_id;
        if (@as(u64, ov.start) + ov.len > s.r0_call_pool.len) return error.OutOfStep;
    }
    for (s.r0_call_pool) |callee| {
        if (callee >= s.n_pre) return error.OutOfStep;
    }
    for (s.peval_tables) |pt| {
        if (pt.fn_id >= s.n_pre) return error.OutOfStep;
        _ = math.add(u32, s.old_tables_start, pt.rel_off) catch return error.OutOfStep;
    }
    for (s.pre_fns) |pf| {
        if (@as(u64, pf.ref_fns_start) + pf.ref_fns_len > s.pre_ref_fns.len) return error.OutOfStep;
        if (pf.effects_scc_entry != NONE and pf.effects_scc_entry >= s.n_pre) return error.OutOfStep;
        if (pf.order_scc_entry != NONE and pf.order_scc_entry >= s.n_pre) return error.OutOfStep;
    }
    var prev_delta_round: u16 = 0;
    var prev_edge_state: AutoHashMapUnmanaged(u64, u8) = .empty;
    for (s.edge_deltas, 0..) |d, idx| {
        if (idx != 0 and d.round < prev_delta_round) return error.OutOfStep;
        prev_delta_round = d.round;
        if (d.caller >= n_with_clones or d.callee >= n_with_clones) return error.OutOfStep;
        if (d.old_cnt > 2 or d.new_cnt > 2) return error.OutOfStep;
        if (d.old_cnt == d.new_cnt and d.old_direct == d.new_direct) return error.OutOfStep;
        if ((d.old_cnt == 0 and d.old_direct) or (d.new_cnt == 0 and d.new_direct)) return error.OutOfStep;
        const edge_key: u64 = (@as(u64, d.caller) << 32) | d.callee;
        const old_state: u8 = d.old_cnt | (@as(u8, @intFromBool(d.old_direct)) << 2);
        const new_state: u8 = d.new_cnt | (@as(u8, @intFromBool(d.new_direct)) << 2);
        const cur_state: u8 = prev_edge_state.get(edge_key) orelse 0;
        if (old_state != cur_state) return error.OutOfStep;
        if (new_state != 0) {
            try prev_edge_state.put(a, edge_key, new_state);
        } else {
            _ = prev_edge_state.remove(edge_key);
        }
    }
    for (s.inlined_edges) |e| {
        if (e.caller >= n_with_clones or e.callee >= n_with_clones) return error.OutOfStep;
    }
    for ([_][]const inliner.InlineHook.SccEntry{ s.scc_entries, s.effects_scc_entries }) |scc_list| {
        var prev_scc_round: u16 = 0;
        var seen_scc: AutoHashMapUnmanaged(u64, void) = .empty;
        for (scc_list, 0..) |se, idx| {
            if (se.round >= s.num_rounds) return error.OutOfStep;
            if (idx != 0 and se.round < prev_scc_round) return error.OutOfStep;
            prev_scc_round = se.round;
            const id_lim = if (se.round == 0) s.n_pre else n_with_clones;
            if (se.entry >= id_lim or se.root >= id_lim) return error.OutOfStep;
            const skey: u64 = (@as(u64, se.round) << 32) | se.entry;
            const gop = try seen_scc.getOrPut(a, skey);
            if (gop.found_existing) return error.OutOfStep;
        }
    }
    for (s.surviving) |sv| {
        if (sv.fn_id >= s.n_post) return error.OutOfStep;
        if (@as(u64, sv.abi_rec.witnesses_start) + sv.abi_rec.witnesses_len > s.abi_witness_pool.len) {
            return error.OutOfStep;
        }
    }
    return s;
}

// ============================================================================
// Incremental Replay Engine (Tier 1 + Tier 2)
// ============================================================================

pub const ReplayOutcome = union(enum) {
    /// Fallback cleanly to full `rounds()` (module left completely untouched).
    fallback,
    /// Tier 1 (Phase 1) succeeded; Tier 2 fell back so `driver.zig` runs normal Phase 2.
    phase1_only,
    /// Tier 1 + `tail_cycle`/`comparisons`/`internal_abi` ran; `driver.zig` finishes `PostBatch`..`stack_coloring`.
    post_abi_only,
    /// Both Tier 1 and Tier 2 succeeded; `rounds()` is completely finished.
    complete,
};

const RebindMaps = struct {
    fn_map: []const u32,
    rodata_map: AutoHashMapUnmanaged(u32, u32),
    global_map: AutoHashMapUnmanaged(u32, u32),
    thread_map: AutoHashMapUnmanaged(u32, u32),
    extern_map: AutoHashMapUnmanaged(u32, u32),

    fn restoreFunc(
        self: *const RebindMaps,
        a: Allocator,
        scratch: Allocator,
        module: *const Module,
        pieces: []const GlobalPiece,
        bytes: []const u8,
        name: []const u8,
        want_rodata_ov: u64,
        want_global_ov: u64,
    ) !?Function {
        var f: Function = .{ .name = name };
        var r: squeeze.Reader = .{ .by = {}, .bytes = bytes };
        decodeFunctionRaw(&r, a, &f) catch return null;
        const ops = f.insts.items(.op);
        const lhss = f.insts.items(.lhs);
        const auxs = f.insts.items(.aux);
        for (ops, lhss, auxs) |op, *lhs, *aux| {
            switch (op) {
                .call, .fn_ptr => {
                    if (aux.* >= self.fn_map.len) return null;
                    const mapped = self.fn_map[aux.*];
                    if (mapped == NONE) return null;
                    aux.* = mapped;
                },
                .load32 => if (aux.* != NONE) return null,
                .str_ptr => lhs.* = self.rodata_map.get(lhs.*) orelse return null,
                .global_addr => lhs.* = self.global_map.get(lhs.*) orelse return null,
                .extern_addr => lhs.* = self.extern_map.get(lhs.*) orelse return null,
                .thread_addr => lhs.* = self.thread_map.get(lhs.*) orelse return null,
                else => {},
            }
        }
        if ((try rodataOverlapHash(scratch, &f)) != want_rodata_ov) return null;
        if ((try globalOverlapHash(scratch, module, pieces, &f)) != want_global_ov) return null;
        return f;
    }
};

const ModuleRollback = struct {
    functions: []Function,
    rodata_len: usize,
    rodata_align: u32,
    vtable_entries: ArrayListUnmanaged(ssa.VtableEntry),
    data_pointers: ArrayListUnmanaged(ssa.DataPointer),
    extern_syms_len: usize,

    fn capture(a: Allocator, m: *const Module) !ModuleRollback {
        return .{
            .functions = try a.dupe(Function, m.functions.items),
            .rodata_len = m.rodata.items.len,
            .rodata_align = m.rodata_alignment,
            .vtable_entries = m.vtable_entries,
            .data_pointers = m.data_pointers,
            .extern_syms_len = m.extern_syms.items.len,
        };
    }

    fn apply(self: ModuleRollback, m: *Module) void {
        m.functions.items.len = self.functions.len;
        @memcpy(m.functions.items, self.functions);
        m.rodata.items.len = self.rodata_len;
        m.rodata_alignment = self.rodata_align;
        m.vtable_entries = self.vtable_entries;
        m.data_pointers = self.data_pointers;
        if (m.extern_syms.items.len > self.extern_syms_len) {
            for (m.extern_syms.items[self.extern_syms_len..]) |name| _ = m.extern_sym_map.remove(name);
            m.extern_syms.items.len = self.extern_syms_len;
        }
    }
};

const HashBucket = struct { first: u32 = NONE };

const MatchState = struct {
    match_2_to_1: []u32,
    match_1_to_2: []u32,
    barrier_2_to_1: []u32,
    barrier_1_to_2: []u32,
    /// `0` = not a barrier, `1` = `fn_ptr`-only barrier, `2` = full opaque callee barrier.
    barrier_kind: []u8,
    /// True for `Clean` nodes that transitively reach an active barrier (must be pulled into `Cone(Dirty)` if called by `Dirty`).
    barrier_ancestors: []bool,
    is_dirty: []bool,
    in_cone: []bool,
    dirty_count: usize = 0,
    cone_count: usize = 0,
    live_count: usize = 0,
    barrier_count: usize = 0,
    /// Minimum `id2` of any `Clean` ancestor of an active barrier (`NONE` when no active barriers).
    min_barrier_anc: u32 = NONE,
};

fn hasPreCall(pre2: *const PreIndex, caller2: u32, callee2: u32) bool {
    if (caller2 + 1 >= pre2.pre_call_off.len) return false;
    for (pre2.pre_call_data[pre2.pre_call_off[caller2]..pre2.pre_call_off[caller2 + 1]]) |c| {
        if (c == callee2) return true;
    }
    return false;
}

fn refsCompatible(
    s1: *const Snapshot,
    pre2: *const PreIndex,
    match_2_to_1: []const u32,
    match_1_to_2: []const u32,
    id2: u32,
    id1: u32,
) ?u32 {
    const n1 = s1.n_pre;
    const n2: u32 = @intCast(pre2.pre_fns.len);
    const pf2 = pre2.pre_fns[id2];
    const pf1 = s1.pre_fns[id1];
    if (pf2.ref_fns_len != pf1.ref_fns_len) return null;
    const refs2 = pre2.ref_fns[pf2.ref_fns_start..][0..pf2.ref_fns_len];
    const refs1 = s1.pre_ref_fns[pf1.ref_fns_start..][0..pf1.ref_fns_len];
    var agreed: u32 = 0;
    for (refs2, refs1) |v2, v1| {
        if (v2 >= n2 or v1 >= n1) return null;
        const abs2 = pre2.pre_fns[v2].absent;
        const abs1 = s1.pre_fns[v1].absent;
        if (abs2 != abs1) return null;
        if (abs2) {
            agreed += 1;
            continue;
        }
        const m2 = match_2_to_1[v2];
        const m1 = match_1_to_2[v1];
        if (m2 != NONE) {
            if (m2 != v1) return null;
            agreed += 1;
        } else if (m1 != NONE) {
            return null;
        }
    }
    return agreed;
}

fn absDiffU32(a: u32, b: u32) u32 {
    return if (a >= b) a - b else b - a;
}

/// Seeds `match_2_to_1` / `match_1_to_2` using unique `local_hash` anchors and bounded
/// bottom-up (callee-to-caller) call-graph propagation so duplicate canonical hashes (e.g. thin
/// wrappers) stay aligned across `FnId` shifts before the exact isomorphism fixed-point verifies them.
fn seedStructuralMatching(
    scratch: Allocator,
    s1: *const Snapshot,
    pre2: *const PreIndex,
    forced_1: []const bool,
    rev_off: []const u32,
    rev_data: []const u32,
    match_2_to_1: []u32,
    match_1_to_2: []u32,
) !usize {
    const n1 = s1.n_pre;
    const n2: u32 = @intCast(pre2.pre_fns.len);
    const max_upward_deg: usize = 64;
    const max_upward_refs: usize = 64;
    const max_upward_checks_per_caller: u8 = 4;
    const max_bucket_scan: usize = 64;

    const Bucket = struct { head: u32, count: u32 };
    var s1_buckets: AutoHashMapUnmanaged([32]u8, Bucket) = .empty;
    try s1_buckets.ensureTotalCapacity(scratch, n1);
    const next_in_bucket = try scratch.alloc(u32, n1);
    @memset(next_in_bucket, NONE);
    // Insert in reverse index order so every bucket list is iterated in strict ascending `id1` order.
    // Count `forced_1` entries in `bucket.count` (without making them selectable) so a forced duplicate
    // never turns its unforced twin into an unambiguous Stage 1 unique anchor.
    var rev_i: usize = n1;
    while (rev_i > 0) {
        rev_i -= 1;
        const pf = s1.pre_fns[rev_i];
        if (pf.absent) continue;
        const idx: u32 = @intCast(rev_i);
        const gop = s1_buckets.getOrPutAssumeCapacity(pf.local_hash);
        if (forced_1[rev_i]) {
            if (gop.found_existing) {
                gop.value_ptr.count += 1;
            } else {
                gop.value_ptr.* = .{ .head = NONE, .count = 1 };
            }
            continue;
        }
        if (gop.found_existing) {
            next_in_bucket[idx] = gop.value_ptr.head;
            gop.value_ptr.head = idx;
            gop.value_ptr.count += 1;
        } else {
            gop.value_ptr.* = .{ .head = idx, .count = 1 };
        }
    }

    var m2_counts: AutoHashMapUnmanaged([32]u8, u32) = .empty;
    try m2_counts.ensureTotalCapacity(scratch, n2);
    var live_count: usize = 0;
    for (pre2.pre_fns, 0..) |pf2, i| {
        if (pf2.absent) continue;
        live_count += 1;
        if (pre2.uncacheable[i]) continue;
        const gop = m2_counts.getOrPutAssumeCapacity(pf2.local_hash);
        if (gop.found_existing) {
            gop.value_ptr.* += 1;
        } else {
            gop.value_ptr.* = 1;
        }
    }

    // Build reverse ref_fns CSR over `S1` for bounded bottom-up propagation from matched callees.
    const s1_rev_counts = try scratch.alloc(u32, n1);
    @memset(s1_rev_counts, 0);
    for (s1.pre_fns, 0..) |pf1, i| {
        if (pf1.absent or forced_1[i]) continue;
        for (s1.pre_ref_fns[pf1.ref_fns_start..][0..pf1.ref_fns_len]) |v1| {
            if (v1 < n1) s1_rev_counts[v1] += 1;
        }
    }
    const s1_rev_off = try scratch.alloc(u32, n1 + 1);
    var total_s1_rev: u32 = 0;
    for (s1_rev_counts, 0..) |c, i| {
        s1_rev_off[i] = total_s1_rev;
        total_s1_rev += c;
    }
    s1_rev_off[n1] = total_s1_rev;
    const s1_rev_data = try scratch.alloc(u32, total_s1_rev);
    const s1_rev_cur = try scratch.dupe(u32, s1_rev_off[0..n1]);
    for (s1.pre_fns, 0..) |pf1, i| {
        if (pf1.absent or forced_1[i]) continue;
        const id1: u32 = @intCast(i);
        for (s1.pre_ref_fns[pf1.ref_fns_start..][0..pf1.ref_fns_len]) |v1| {
            if (v1 < n1) {
                s1_rev_data[s1_rev_cur[v1]] = id1;
                s1_rev_cur[v1] += 1;
            }
        }
    }

    var prop_q: ArrayListUnmanaged(u32) = .empty;
    try prop_q.ensureTotalCapacity(scratch, n2);
    var prop_head: usize = 0;
    const upward_checks = try scratch.alloc(u8, n2);
    @memset(upward_checks, 0);

    // Stage 1: lock in unambiguous 1-to-1 `local_hash` anchors regardless of FnId shifts.
    for (pre2.pre_fns, 0..) |pf2, i| {
        if (pf2.absent or pre2.uncacheable[i]) continue;
        const b = s1_buckets.get(pf2.local_hash) orelse continue;
        if (b.count != 1 or b.head == NONE or (m2_counts.get(pf2.local_hash) orelse 0) != 1) continue;
        const id2: u32 = @intCast(i);
        const id1 = b.head;
        assert(match_2_to_1[id2] == NONE);
        assert(match_1_to_2[id1] == NONE);
        match_2_to_1[id2] = id1;
        match_1_to_2[id1] = id2;
        prop_q.appendAssumeCapacity(id2);
    }

    const Propagate = struct {
        fn selfForced(snap: *const Snapshot, f1: []const bool, pf2: PreFn, id2: u32) bool {
            return id2 < snap.n_pre and
                !snap.pre_fns[id2].absent and
                f1[id2] and
                snap.pre_fns[id2].name_hash == pf2.name_hash and
                mem.eql(u8, &snap.pre_fns[id2].local_hash, &pf2.local_hash);
        }

        fn drain(
            q: *ArrayListUnmanaged(u32),
            head: *usize,
            snap: *const Snapshot,
            pre: *const PreIndex,
            f1: []const bool,
            r2_off: []const u32,
            r2_data: []const u32,
            r1_off: []const u32,
            r1_data: []const u32,
            up_checks: []u8,
            m2to1: []u32,
            m1to2: []u32,
        ) void {
            while (head.* < q.items.len) {
                const a2 = q.items[head.*];
                head.* += 1;
                const a1 = m2to1[a2];
                if (a1 == NONE) continue;

                // Bottom-up only (callee -> caller): never propagate downward from a caller before
                // its callees are verified, preventing rotated call lists or mutable-global getters
                // from being swapped by an edited caller. Per-caller visit cap keeps work O(V + E).
                const callers2 = r2_data[r2_off[a2]..r2_off[a2 + 1]];
                const callers1 = r1_data[r1_off[a1]..r1_off[a1 + 1]];
                if (callers2.len == 0 or callers1.len == 0 or
                    callers2.len > max_upward_deg or callers1.len > max_upward_deg)
                {
                    continue;
                }
                for (callers2) |c2| {
                    if (m2to1[c2] != NONE or pre.pre_fns[c2].absent or pre.uncacheable[c2]) continue;
                    const cpf2 = pre.pre_fns[c2];
                    if (selfForced(snap, f1, cpf2, c2)) continue;
                    if (cpf2.ref_fns_len > max_upward_refs or up_checks[c2] >= max_upward_checks_per_caller) continue;
                    up_checks[c2] += 1;
                    var best_c1: u32 = NONE;
                    var best_agreed: u32 = 0;
                    var best_same_name = false;
                    var tied = false;
                    for (callers1) |c1| {
                        if (m1to2[c1] != NONE or snap.pre_fns[c1].absent or f1[c1]) continue;
                        if (!mem.eql(u8, &snap.pre_fns[c1].local_hash, &cpf2.local_hash)) continue;
                        const agreed = refsCompatible(snap, pre, m2to1, m1to2, c2, c1) orelse continue;
                        const same_name = snap.pre_fns[c1].name_hash == cpf2.name_hash;
                        if (best_c1 == NONE or
                            agreed > best_agreed or
                            (agreed == best_agreed and same_name and !best_same_name))
                        {
                            best_c1 = c1;
                            best_agreed = agreed;
                            best_same_name = same_name;
                            tied = false;
                        } else if (agreed == best_agreed and same_name == best_same_name and c1 != best_c1) {
                            tied = true;
                        }
                    }
                    if (best_c1 != NONE and !tied) {
                        m2to1[c2] = best_c1;
                        m1to2[best_c1] = c2;
                        q.appendAssumeCapacity(c2);
                    }
                }
            }
        }
    };

    // Stage 2: bottom-up structural propagation from unique anchors.
    Propagate.drain(
        &prop_q,
        &prop_head,
        s1,
        pre2,
        forced_1,
        rev_off,
        rev_data,
        s1_rev_off,
        s1_rev_data,
        upward_checks,
        match_2_to_1,
        match_1_to_2,
    );

    // Stage 3: resolve remaining duplicate-hash functions in ascending `id2` order, unlinking
    // matched bucket entries in O(1) amortized, preserving strict monotone ascending order for
    // disconnected zero-agreement duplicates, and re-propagating bottom-up after each match.
    for (pre2.pre_fns, 0..) |pf2, i| {
        if (pf2.absent or pre2.uncacheable[i]) continue;
        const id2: u32 = @intCast(i);
        if (match_2_to_1[id2] != NONE) continue;
        if (Propagate.selfForced(s1, forced_1, pf2, id2)) continue;
        const bucket = s1_buckets.getPtr(pf2.local_hash) orelse continue;
        var best_id1: u32 = NONE;
        var best_agreed: u32 = 0;
        var best_same_name = false;
        var best_dist: u32 = math.maxInt(u32);

        var link: *u32 = &bucket.head;
        var scanned: usize = 0;
        while (link.* != NONE and scanned < max_bucket_scan) {
            const cur = link.*;
            if (match_1_to_2[cur] != NONE) {
                link.* = next_in_bucket[cur];
                continue;
            }
            scanned += 1;
            if (refsCompatible(s1, pre2, match_2_to_1, match_1_to_2, id2, cur)) |agreed| {
                const same_name = s1.pre_fns[cur].name_hash == pf2.name_hash;
                const dist = absDiffU32(id2, cur);
                // When `agreed == 0` (disconnected duplicate), keep the first compatible ascending `cur`
                // (preferring matching name) so relative `0..n-1` budget order is never reversed.
                const better = best_id1 == NONE or
                    agreed > best_agreed or
                    (agreed == best_agreed and same_name and !best_same_name) or
                    (agreed == best_agreed and agreed > 0 and same_name == best_same_name and dist < best_dist);
                if (better) {
                    best_id1 = cur;
                    best_agreed = agreed;
                    best_same_name = same_name;
                    best_dist = dist;
                    if (agreed == pf2.ref_fns_len and same_name and (agreed == 0 or dist == 0)) break;
                }
            }
            link = &next_in_bucket[cur];
        }
        if (best_id1 != NONE) {
            match_2_to_1[id2] = best_id1;
            match_1_to_2[best_id1] = id2;
            prop_q.appendAssumeCapacity(id2);
            Propagate.drain(
                &prop_q,
                &prop_head,
                s1,
                pre2,
                forced_1,
                rev_off,
                rev_data,
                s1_rev_off,
                s1_rev_data,
                upward_checks,
                match_2_to_1,
                match_1_to_2,
            );
        }
    }

    return live_count;
}

/// True when `Clean_inside` edge pruning is order-independent: global inline budget did not
/// saturate, all blocked specialization callers were recorded without overflow (verified via exact
/// round-0 `post_rank` in `inliner.verifyReplaySpecOrder`), and all rounds fit in `active_rounds`.
fn canPruneCleanEdges(s1: *const Snapshot) bool {
    return !s1.budget_refused and !s1.blocked_specs_overflow and s1.num_rounds <= 32;
}

fn matchAndClose(
    scratch: Allocator,
    module: *const Module,
    s1: *const Snapshot,
    pre2: *const PreIndex,
    forced_dirty_1: []const u32,
    extra_cone_2: []const u32,
) !?MatchState {
    const n1 = s1.n_pre;
    const n2: u32 = @intCast(pre2.pre_fns.len);

    const forced_1 = try scratch.alloc(bool, n1);
    @memset(forced_1, false);
    for (forced_dirty_1) |id1| {
        if (id1 < n1) forced_1[id1] = true;
    }

    // Build reverse ref_fns graph over `M2` for both structural matching and upward dirty propagation.
    const rev_counts = try scratch.alloc(u32, n2);
    @memset(rev_counts, 0);
    for (pre2.pre_fns) |pf2| {
        if (pf2.absent) continue;
        for (pre2.ref_fns[pf2.ref_fns_start..][0..pf2.ref_fns_len]) |v2| {
            if (v2 < n2) rev_counts[v2] += 1;
        }
    }
    const rev_off = try scratch.alloc(u32, n2 + 1);
    var total_rev: u32 = 0;
    for (rev_counts, 0..) |c, i| {
        rev_off[i] = total_rev;
        total_rev += c;
    }
    rev_off[n2] = total_rev;
    const rev_data = try scratch.alloc(u32, total_rev);
    const rev_cur = try scratch.dupe(u32, rev_off[0..n2]);
    for (pre2.pre_fns, 0..) |pf2, i| {
        if (pf2.absent) continue;
        const id2: u32 = @intCast(i);
        for (pre2.ref_fns[pf2.ref_fns_start..][0..pf2.ref_fns_len]) |v2| {
            if (v2 < n2) {
                rev_data[rev_cur[v2]] = id2;
                rev_cur[v2] += 1;
            }
        }
    }

    const match_2_to_1 = try scratch.alloc(u32, n2);
    @memset(match_2_to_1, NONE);
    const match_1_to_2 = try scratch.alloc(u32, n1);
    @memset(match_1_to_2, NONE);
    const barrier_2_to_1 = try scratch.alloc(u32, n2);
    @memset(barrier_2_to_1, NONE);
    const barrier_1_to_2 = try scratch.alloc(u32, n1);
    @memset(barrier_1_to_2, NONE);
    const barrier_kind = try scratch.alloc(u8, n2);
    @memset(barrier_kind, 0);
    const barrier_ancestors = try scratch.alloc(bool, n2);
    @memset(barrier_ancestors, false);

    const live_count = try seedStructuralMatching(
        scratch,
        s1,
        pre2,
        forced_1,
        rev_off,
        rev_data,
        match_2_to_1,
        match_1_to_2,
    );

    const can_barriers = canPruneCleanEdges(s1) and forced_dirty_1.len == 0;
    const barrier_blocked_1 = try scratch.alloc(bool, n1);
    @memset(barrier_blocked_1, !can_barriers);
    var b1_direct_edges: AutoHashMapUnmanaged(u64, void) = .empty;
    if (can_barriers) {
        for (s1.pre_fns, 0..) |pf1, i| {
            barrier_blocked_1[i] = pf1.absent or
                forced_1[i] or
                pf1.peval_attempted or
                pf1.effects_scc_entry != NONE or
                pf1.order_scc_entry != NONE;
        }
        if (s1.has_personality and s1.personality_id < n1) barrier_blocked_1[s1.personality_id] = true;
        for (s1.clones[0..s1.clone_count]) |cl| {
            if (cl.creator < n1) barrier_blocked_1[cl.creator] = true;
            if (cl.key.target < n1) barrier_blocked_1[cl.key.target] = true;
        }
        for (s1.redirects) |redir| {
            if (redir.caller < n1) barrier_blocked_1[redir.caller] = true;
        }
        for (s1.blocked_specs) |bs| {
            if (bs.caller < n1) barrier_blocked_1[bs.caller] = true;
            if (bs.target < n1) barrier_blocked_1[bs.target] = true;
        }
        for (s1.peval_tables) |pt| {
            if (pt.fn_id < n1) barrier_blocked_1[pt.fn_id] = true;
        }
        for (s1.edge_deltas) |d| {
            if (d.new_direct and d.caller < n1 and d.callee < n1) {
                try b1_direct_edges.put(scratch, (@as(u64, d.caller) << 32) | d.callee, {});
            }
        }
    }

    const devirt_target_2 = try scratch.alloc(bool, n2);
    @memset(devirt_target_2, false);
    for (module.devirt.targets) |t| {
        if (t.callee < n2) devirt_target_2[t.callee] = true;
    }

    const Barrier = struct {
        fn classify(
            mod: *const Module,
            snap: *const Snapshot,
            pre: *const PreIndex,
            blocked_1: []const bool,
            devirt_2: []const bool,
            id2: u32,
            id1: u32,
        ) u8 {
            if (id1 >= snap.n_pre or id2 >= pre.pre_fns.len or blocked_1[id1]) return 0;
            const pf2 = pre.pre_fns[id2];
            const pf1 = snap.pre_fns[id1];
            if (pf2.absent or pre.uncacheable[id2]) return 0;
            const f2 = &mod.functions.items[id2];
            if (f2.machine != null or f2.insts.len == 0 or f2.blocks.items.len == 0) return 0;
            if (pf2.effects_scc_entry != NONE or pf2.order_scc_entry != NONE) return 0;
            if (pf2.sig_hash != pf1.sig_hash) return 0;
            if (!pf1.needs_cone and inliner.silentBody(mod, f2) == pf1.init_silent) return 2;
            if (devirt_2[id2]) return 0;
            return 1;
        }
    };

    // Seed barriers for directly edited functions via 1-to-1 caller reference-slot consensus
    // (works even when function names are empty/stripped), falling back to unique non-empty `name_hash`.
    if (can_barriers) {
        const AMBIG: u32 = NONE - 1;
        const cand_2_to_1 = try scratch.alloc(u32, n2);
        @memset(cand_2_to_1, NONE);
        const cand_1_to_2 = try scratch.alloc(u32, n1);
        @memset(cand_1_to_2, NONE);
        for (0..n2) |i| {
            const c1 = match_2_to_1[i];
            if (c1 == NONE) continue;
            const pf2 = pre2.pre_fns[i];
            const pf1 = s1.pre_fns[c1];
            if (pf2.ref_fns_len != pf1.ref_fns_len) continue;
            const refs2 = pre2.ref_fns[pf2.ref_fns_start..][0..pf2.ref_fns_len];
            const refs1 = s1.pre_ref_fns[pf1.ref_fns_start..][0..pf1.ref_fns_len];
            for (refs2, refs1) |v2, v1| {
                if (v2 >= n2 or v1 >= n1) continue;
                if (pre2.pre_fns[v2].absent or s1.pre_fns[v1].absent) continue;
                if (match_2_to_1[v2] != NONE or match_1_to_2[v1] != NONE) continue;
                if (cand_2_to_1[v2] == NONE) {
                    cand_2_to_1[v2] = v1;
                } else if (cand_2_to_1[v2] != v1) {
                    cand_2_to_1[v2] = AMBIG;
                }
                if (cand_1_to_2[v1] == NONE) {
                    cand_1_to_2[v1] = v2;
                } else if (cand_1_to_2[v1] != v2) {
                    cand_1_to_2[v1] = AMBIG;
                }
            }
        }
        for (0..n2) |i| {
            const id2: u32 = @intCast(i);
            const id1 = cand_2_to_1[id2];
            if (id1 >= n1 or cand_1_to_2[id1] != id2) continue;
            const bk = Barrier.classify(module, s1, pre2, barrier_blocked_1, devirt_target_2, id2, id1);
            if (bk != 0) {
                barrier_2_to_1[id2] = id1;
                barrier_1_to_2[id1] = id2;
                barrier_kind[id2] = bk;
            }
        }

        const empty_name_hash = hash.Wyhash.hash(0, "");
        var s1_by_name: AutoHashMapUnmanaged(u64, u32) = .empty;
        try s1_by_name.ensureTotalCapacity(scratch, n1);
        for (s1.pre_fns, 0..) |pf1, i| {
            if (pf1.absent or pf1.name_hash == empty_name_hash) continue;
            const gop = s1_by_name.getOrPutAssumeCapacity(pf1.name_hash);
            if (gop.found_existing) {
                gop.value_ptr.* = NONE;
            } else {
                gop.value_ptr.* = @intCast(i);
            }
        }
        var m2_by_name: AutoHashMapUnmanaged(u64, u32) = .empty;
        try m2_by_name.ensureTotalCapacity(scratch, n2);
        for (pre2.pre_fns, 0..) |pf2, i| {
            if (pf2.absent or pf2.name_hash == empty_name_hash) continue;
            const gop = m2_by_name.getOrPutAssumeCapacity(pf2.name_hash);
            if (gop.found_existing) {
                gop.value_ptr.* = NONE;
            } else {
                gop.value_ptr.* = @intCast(i);
            }
        }
        for (pre2.pre_fns, 0..) |pf2, i| {
            if (pf2.absent or pf2.name_hash == empty_name_hash) continue;
            const id2: u32 = @intCast(i);
            if (match_2_to_1[id2] != NONE or barrier_2_to_1[id2] != NONE) continue;
            if ((m2_by_name.get(pf2.name_hash) orelse NONE) != id2) continue;
            const id1 = s1_by_name.get(pf2.name_hash) orelse NONE;
            if (id1 == NONE or match_1_to_2[id1] != NONE or barrier_1_to_2[id1] != NONE) continue;
            const bk = Barrier.classify(module, s1, pre2, barrier_blocked_1, devirt_target_2, id2, id1);
            if (bk != 0) {
                barrier_2_to_1[id2] = id1;
                barrier_1_to_2[id1] = id2;
                barrier_kind[id2] = bk;
            }
        }
    }

    // Build CSR adjacency of all `(caller -> callee)` edges from `s1.edge_deltas` (covers all
    // devirt/vtable/fn_ptr-promoted direct calls made by `Clean_inside` functions in Build 1).
    const b1_edge_counts = try scratch.alloc(u32, n1);
    @memset(b1_edge_counts, 0);
    for (s1.edge_deltas) |d| {
        if (d.new_cnt != 0 and d.caller < n1 and d.callee < n1) b1_edge_counts[d.caller] += 1;
    }
    const b1_edge_off = try scratch.alloc(u32, n1 + 1);
    var total_b1_edges: u32 = 0;
    for (b1_edge_counts, 0..) |c, i| {
        b1_edge_off[i] = total_b1_edges;
        total_b1_edges += c;
    }
    b1_edge_off[n1] = total_b1_edges;
    const b1_edge_data = try scratch.alloc(u32, total_b1_edges);
    const b1_edge_cur = try scratch.dupe(u32, b1_edge_off[0..n1]);
    for (s1.edge_deltas) |d| {
        if (d.new_cnt != 0 and d.caller < n1 and d.callee < n1) {
            b1_edge_data[b1_edge_cur[d.caller]] = d.callee;
            b1_edge_cur[d.caller] += 1;
        }
    }

    // Build CSR adjacency of `(caller -> callee)` edges actually inlined or budget-refused in Build 1.
    const b1_inl_counts = try scratch.alloc(u32, n1);
    @memset(b1_inl_counts, 0);
    for (s1.inlined_edges) |e| {
        if (e.caller < n1 and e.callee < n1) b1_inl_counts[e.caller] += 1;
    }
    const b1_inl_off = try scratch.alloc(u32, n1 + 1);
    var total_b1_inl: u32 = 0;
    for (b1_inl_counts, 0..) |c, i| {
        b1_inl_off[i] = total_b1_inl;
        total_b1_inl += c;
    }
    b1_inl_off[n1] = total_b1_inl;
    const b1_inl_data = try scratch.alloc(u32, total_b1_inl);
    const b1_inl_cur = try scratch.dupe(u32, b1_inl_off[0..n1]);
    for (s1.inlined_edges) |e| {
        if (e.caller < n1 and e.callee < n1) {
            b1_inl_data[b1_inl_cur[e.caller]] = e.callee;
            b1_inl_cur[e.caller] += 1;
        }
    }

    // Fixed-point: enforce downward-closed graph isomorphism + cyclic SCC entry parity + UseWitness soundness.
    var queue: ArrayListUnmanaged(u32) = .empty;
    const is_dirty = try scratch.alloc(bool, n2);
    const in_cone = try scratch.alloc(bool, n2);
    var cone_queue: ArrayListUnmanaged(u32) = .empty;

    for (0..max_use_fixpoint_iters) |_| {
        queue.clearRetainingCapacity();
        for (0..n2) |i| {
            const id2: u32 = @intCast(i);
            const id1 = match_2_to_1[id2];
            if (id1 == NONE) continue;
            const pf2 = pre2.pre_fns[id2];
            const pf1 = s1.pre_fns[id1];
            var ok = pf2.ref_fns_len == pf1.ref_fns_len;
            if (ok) {
                const refs2 = pre2.ref_fns[pf2.ref_fns_start..][0..pf2.ref_fns_len];
                const refs1 = s1.pre_ref_fns[pf1.ref_fns_start..][0..pf1.ref_fns_len];
                for (refs2, refs1) |v2, v1| {
                    if (v2 >= n2) {
                        ok = false;
                        break;
                    }
                    if (pre2.pre_fns[v2].absent) {
                        if (v1 >= n1 or !s1.pre_fns[v1].absent) {
                            ok = false;
                            break;
                        }
                    } else if (match_2_to_1[v2] != v1) {
                        const b_ok = barrier_2_to_1[v2] == v1 and
                            (barrier_kind[v2] == 2 or
                                (!hasPreCall(pre2, id2, v2) and
                                    !b1_direct_edges.contains((@as(u64, id1) << 32) | v1)));
                        if (!b_ok) {
                            ok = false;
                            break;
                        }
                    }
                }
            }
            if (ok) {
                if ((pf2.effects_scc_entry == NONE) != (pf1.effects_scc_entry == NONE)) ok = false;
                if (ok and
                    pf2.effects_scc_entry != NONE and
                    match_2_to_1[pf2.effects_scc_entry] != pf1.effects_scc_entry)
                {
                    ok = false;
                }
                if (ok and (pf2.order_scc_entry == NONE) != (pf1.order_scc_entry == NONE)) ok = false;
                if (ok and pf2.order_scc_entry != NONE and match_2_to_1[pf2.order_scc_entry] != pf1.order_scc_entry) {
                    ok = false;
                }
            }
            if (!ok) {
                match_2_to_1[id2] = NONE;
                match_1_to_2[id1] = NONE;
                if (can_barriers and barrier_2_to_1[id2] == NONE and barrier_1_to_2[id1] == NONE) {
                    const bk = Barrier.classify(module, s1, pre2, barrier_blocked_1, devirt_target_2, id2, id1);
                    if (bk != 0) {
                        barrier_2_to_1[id2] = id1;
                        barrier_1_to_2[id1] = id2;
                        barrier_kind[id2] = bk;
                    }
                }
                try queue.append(scratch, id2);
            }
        }
        var qh: usize = 0;
        while (qh < queue.items.len) : (qh += 1) {
            const v2 = queue.items[qh];
            const vk = barrier_kind[v2];
            if (vk == 2) continue;
            const v1 = barrier_2_to_1[v2];
            for (rev_data[rev_off[v2]..rev_off[v2 + 1]]) |caller2| {
                const c1 = match_2_to_1[caller2];
                if (c1 == NONE) continue;
                if (vk == 1 and v1 != NONE and
                    !hasPreCall(pre2, caller2, v2) and
                    !b1_direct_edges.contains((@as(u64, c1) << 32) | v1))
                {
                    continue;
                }
                match_2_to_1[caller2] = NONE;
                match_1_to_2[c1] = NONE;
                if (can_barriers and barrier_2_to_1[caller2] == NONE and barrier_1_to_2[c1] == NONE) {
                    const bk = Barrier.classify(module, s1, pre2, barrier_blocked_1, devirt_target_2, caller2, c1);
                    if (bk != 0) {
                        barrier_2_to_1[caller2] = c1;
                        barrier_1_to_2[c1] = caller2;
                        barrier_kind[caller2] = bk;
                    }
                }
                try queue.append(scratch, caller2);
            }
        }

        // Compute `Dirty` and `Cone(Dirty)` (including clone targets referenced by `Clean_inside`).
        @memset(is_dirty, false);
        @memset(in_cone, false);
        cone_queue.clearRetainingCapacity();
        var dirty_count: usize = 0;
        for (pre2.pre_fns, 0..) |pf2, i| {
            if (pf2.absent) continue;
            if (match_2_to_1[i] == NONE) {
                is_dirty[i] = true;
                in_cone[i] = true;
                dirty_count += 1;
                try cone_queue.append(scratch, @intCast(i));
            }
        }
        for (extra_cone_2) |id2| {
            if (id2 < n2 and !pre2.pre_fns[id2].absent and !in_cone[id2]) {
                in_cone[id2] = true;
                try cone_queue.append(scratch, id2);
            }
        }
        if (dirty_count == 0) {
            var any_b1_deleted = false;
            for (s1.pre_fns, 0..) |pf1, id1| {
                if (!pf1.absent and match_1_to_2[id1] == NONE) {
                    any_b1_deleted = true;
                    break;
                }
            }
            if (!any_b1_deleted) {
                return .{
                    .match_2_to_1 = match_2_to_1,
                    .match_1_to_2 = match_1_to_2,
                    .barrier_2_to_1 = barrier_2_to_1,
                    .barrier_1_to_2 = barrier_1_to_2,
                    .barrier_kind = barrier_kind,
                    .barrier_ancestors = barrier_ancestors,
                    .is_dirty = is_dirty,
                    .in_cone = in_cone,
                    .dirty_count = 0,
                    .cone_count = 0,
                    .live_count = live_count,
                    .barrier_count = 0,
                };
            }
        }
        if (live_count > 16 and dirty_count * 100 > live_count * max_dirty_percent) {
            var uncache_cnt: usize = 0;
            for (pre2.uncacheable) |u| {
                if (u) uncache_cnt += 1;
            }
            logTimes("matchAndClose: dirty={} live={} uncacheable={}", .{ dirty_count, live_count, uncache_cnt });
            return null;
        }

        const expandCone = struct {
            fn step(
                id2: u32,
                mod: *const Module,
                snap: *const Snapshot,
                pre: *const PreIndex,
                m2to1: []const u32,
                m1to2: []const u32,
                b1_off: []const u32,
                b1_data: []const u32,
                b1_i_off: []const u32,
                b1_i_data: []const u32,
                cone: []bool,
                q: *ArrayListUnmanaged(u32),
                a: Allocator,
            ) !void {
                const n2_lim = pre.pre_fns.len;
                const id1 = m2to1[id2];
                if (id1 != NONE) {
                    // `Clean_inside`: when neither global inline budget nor global/per-target specialization
                    // limits saturated in Build 1 (so DFS order between unrelated `Clean_inside` callers
                    // cannot flip either), expand only Build-1 inlined/budget-checked callees plus
                    // `edge_must_follow` callees (dead-in-B1, cyclic SCC / post-devirt cycle, or changing
                    // `effects`/`silentBody`/`metas` threshold).
                    if (!canPruneCleanEdges(snap) or snap.pre_fns[id1].peval_hit) {
                        for (b1_data[b1_off[id1]..b1_off[id1 + 1]]) |v1| {
                            if (!snap.pre_fns[v1].needs_cone) continue;
                            const v2 = m1to2[v1];
                            if (v2 != NONE and v2 < n2_lim and !pre.pre_fns[v2].absent and !cone[v2]) {
                                cone[v2] = true;
                                try q.append(a, v2);
                            }
                        }
                        const pf1 = snap.pre_fns[id1];
                        for (snap.pre_ref_fns[pf1.ref_fns_start..][0..pf1.ref_fns_len]) |v1| {
                            if (v1 >= snap.n_pre or !snap.pre_fns[v1].peval_attempted) continue;
                            const v2 = m1to2[v1];
                            if (v2 != NONE and v2 < n2_lim and !pre.pre_fns[v2].absent and !cone[v2]) {
                                cone[v2] = true;
                                try q.append(a, v2);
                            }
                        }
                        return;
                    }
                    for (b1_i_data[b1_i_off[id1]..b1_i_off[id1 + 1]]) |v1| {
                        const v2 = m1to2[v1];
                        if (v2 != NONE and v2 < n2_lim and !pre.pre_fns[v2].absent and !cone[v2]) {
                            cone[v2] = true;
                            try q.append(a, v2);
                        }
                    }
                    for (b1_data[b1_off[id1]..b1_off[id1 + 1]]) |v1| {
                        if (!snap.pre_fns[v1].edge_must_follow) continue;
                        const v2 = m1to2[v1];
                        if (v2 != NONE and v2 < n2_lim and !pre.pre_fns[v2].absent and !cone[v2]) {
                            cone[v2] = true;
                            try q.append(a, v2);
                        }
                    }
                    // Also follow pre-round-0 edges to `peval_attempted` callees, since `peval` runs
                    // before `inliner` in round 0 and may fold away a call before `edge_deltas` sees it.
                    const pf1 = snap.pre_fns[id1];
                    for (snap.pre_ref_fns[pf1.ref_fns_start..][0..pf1.ref_fns_len]) |v1| {
                        if (v1 >= snap.n_pre or !snap.pre_fns[v1].peval_attempted) continue;
                        const v2 = m1to2[v1];
                        if (v2 != NONE and v2 < n2_lim and !pre.pre_fns[v2].absent and !cone[v2]) {
                            cone[v2] = true;
                            try q.append(a, v2);
                        }
                    }
                    return;
                }
                // `Dirty`: walk direct calls, `fn_ptr`, `str_ptr` vtable entries, and promotable `devirt` targets.
                const f = &mod.functions.items[id2];
                if (f.absent() or f.machine != null) return;
                const ops = f.insts.items(.op);
                const lhss = f.insts.items(.lhs);
                const rhss = f.insts.items(.rhs);
                const auxs = f.insts.items(.aux);
                for (ops, lhss, rhss, auxs) |op, lhs, rhs, aux| {
                    if (op == .call or op == .fn_ptr) {
                        const v2 = aux;
                        if (v2 < n2_lim and !pre.pre_fns[v2].absent and !cone[v2]) {
                            const v1 = m2to1[v2];
                            if (v1 == NONE or snap.pre_fns[v1].needs_cone) {
                                cone[v2] = true;
                                try q.append(a, v2);
                            }
                        }
                    } else if (op == .str_ptr) {
                        const all_ro = mod.rodata.items;
                        if (lhs <= all_ro.len) {
                            const avail: u32 = @intCast(@min(@as(usize, rhs), all_ro.len - lhs));
                            const entries = mod.vtable_entries.items;
                            const first = sort.partitionPoint(ssa.VtableEntry, entries, lhs, struct {
                                fn before(at: u32, e: ssa.VtableEntry) bool {
                                    return e.rodata_offset + 4 <= at;
                                }
                            }.before);
                            for (entries[first..]) |e| {
                                if (e.rodata_offset >= lhs + avail) break;
                                const v2 = e.callee;
                                if (v2 < n2_lim and !pre.pre_fns[v2].absent and !cone[v2]) {
                                    const v1 = m2to1[v2];
                                    if (v1 == NONE or snap.pre_fns[v1].needs_cone) {
                                        cone[v2] = true;
                                        try q.append(a, v2);
                                    }
                                }
                            }
                        }
                    } else if (op == .load32 and aux != NONE and aux < mod.devirt.sites.len) {
                        const site = mod.devirt.sites[aux];
                        const targets = mod.devirt.targets[site.targets_start..][0..site.targets_len];
                        const caller_crate: u32 = if (id2 < mod.devirt.visibility.fn_crate.len)
                            mod.devirt.visibility.fn_crate[id2]
                        else
                            NONE;
                        var vis_count: usize = 0;
                        for (targets) |t| {
                            const vis = if (mod.devirt.visibility.crate_count != 0 and caller_crate != NONE)
                                mod.devirt.targetVisible(caller_crate, t)
                            else
                                true;
                            if (vis) vis_count += 1;
                        }
                        if (vis_count <= 2) {
                            for (targets) |t| {
                                const vis = if (mod.devirt.visibility.crate_count != 0 and caller_crate != NONE)
                                    mod.devirt.targetVisible(caller_crate, t)
                                else
                                    true;
                                if (!vis) continue;
                                const v2 = t.callee;
                                if (v2 < n2_lim and !pre.pre_fns[v2].absent and !cone[v2]) {
                                    const v1 = m2to1[v2];
                                    if (v1 == NONE or snap.pre_fns[v1].needs_cone) {
                                        cone[v2] = true;
                                        try q.append(a, v2);
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }.step;

        var ch: usize = 0;
        while (ch < cone_queue.items.len) : (ch += 1) {
            try expandCone(
                cone_queue.items[ch],
                module,
                s1,
                pre2,
                match_2_to_1,
                match_1_to_2,
                b1_edge_off,
                b1_edge_data,
                b1_inl_off,
                b1_inl_data,
                in_cone,
                &cone_queue,
                scratch,
            );
        }
        // Close `Cone(Dirty)` over nested specialization redirects until fixed point.
        var added_redir = true;
        while (added_redir) {
            added_redir = false;
            for (s1.redirects) |redir| {
                if (redir.caller >= n1) {
                    logTimes("matchAndClose: redir bounds", .{});
                    return null;
                }
                const caller2 = match_1_to_2[redir.caller];
                if (caller2 == NONE) {
                    logTimes("matchAndClose: redir caller dirty c1={}", .{redir.caller});
                    return null; // A Build-1 redirected caller is now Dirty -> fallback.
                }
                if (in_cone[caller2]) {
                    const target1 = s1.clones[redir.clone_idx].key.target;
                    if (target1 >= n1) return null;
                    const target2 = match_1_to_2[target1];
                    if (target2 == NONE) {
                        logTimes("matchAndClose: redir target dirty t1={}", .{target1});
                        return null;
                    }
                    if (!in_cone[target2]) {
                        in_cone[target2] = true;
                        added_redir = true;
                        try cone_queue.append(scratch, target2);
                        while (ch < cone_queue.items.len) : (ch += 1) {
                            try expandCone(
                                cone_queue.items[ch],
                                module,
                                s1,
                                pre2,
                                match_2_to_1,
                                match_1_to_2,
                                b1_edge_off,
                                b1_edge_data,
                                b1_inl_off,
                                b1_inl_data,
                                in_cone,
                                &cone_queue,
                                scratch,
                            );
                        }
                    }
                }
            }
        }

        // Verify exact per-round `uses == 1` invariance via exact `EdgeDelta` replay + XOR sole-caller tracking.
        // Zero overflow is possible: every `(round, caller, callee)` count change is tracked exactly.
        // Defer unmatching until after the round scan so `match_1_to_2` stays consistent across all rounds.
        const tot_cnt = try scratch.alloc(u32, n1);
        const clean_cnt = try scratch.alloc(u32, n1);
        const clean_xor = try scratch.alloc(u32, n1);
        const clean_clone_cnt = try scratch.alloc(u32, n1);
        const touched_mark = try scratch.alloc(u32, n1);
        @memset(tot_cnt, 0);
        @memset(clean_cnt, 0);
        @memset(clean_xor, 0);
        @memset(clean_clone_cnt, 0);
        @memset(touched_mark, 0);
        var touched_list: ArrayListUnmanaged(u32) = .empty;
        var to_unmatch: ArrayListUnmanaged(u32) = .empty;
        var mark_epoch: u32 = 0;

        var di: usize = 0;
        while (di < s1.edge_deltas.len) {
            const cur_round = s1.edge_deltas[di].round;
            mark_epoch += 1;
            touched_list.clearRetainingCapacity();
            while (di < s1.edge_deltas.len and s1.edge_deltas[di].round == cur_round) : (di += 1) {
                const d = s1.edge_deltas[di];
                if (d.callee >= n1) continue;
                if (d.new_direct) {
                    const b2 = barrier_1_to_2[d.callee];
                    if (b2 != NONE and barrier_kind[b2] == 1) {
                        if (d.caller < n1) {
                            const w2 = match_1_to_2[d.caller];
                            if (w2 != NONE) try to_unmatch.append(scratch, w2);
                        } else if (d.caller < n1 + s1.clone_count) {
                            const cl = s1.clones[d.caller - n1];
                            if (cl.creator < n1 and cl.key.target < n1 and
                                match_1_to_2[cl.creator] != NONE and match_1_to_2[cl.key.target] != NONE)
                            {
                                logTimes("matchAndClose: clone direct call to fn_ptr barrier c1={}", .{d.callee});
                                return null;
                            }
                        }
                    }
                }
                tot_cnt[d.callee] = tot_cnt[d.callee] + d.new_cnt - d.old_cnt;
                if (d.caller < n1) {
                    const w2 = match_1_to_2[d.caller];
                    if (w2 != NONE) {
                        clean_cnt[d.callee] = clean_cnt[d.callee] + d.new_cnt - d.old_cnt;
                        if ((d.old_cnt == 1) != (d.new_cnt == 1)) clean_xor[d.callee] ^= w2;
                    }
                } else if (d.caller < n1 + s1.clone_count) {
                    const cl = s1.clones[d.caller - n1];
                    const c2_cl = if (cl.creator < n1) match_1_to_2[cl.creator] else NONE;
                    const t2_cl = if (cl.key.target < n1) match_1_to_2[cl.key.target] else NONE;
                    if (c2_cl != NONE and t2_cl != NONE) {
                        clean_cnt[d.callee] = clean_cnt[d.callee] + d.new_cnt - d.old_cnt;
                        clean_clone_cnt[d.callee] = clean_clone_cnt[d.callee] + d.new_cnt - d.old_cnt;
                    }
                }
                if (touched_mark[d.callee] != mark_epoch) {
                    touched_mark[d.callee] = mark_epoch;
                    try touched_list.append(scratch, d.callee);
                }
            }
            for (touched_list.items) |c1| {
                if (clean_cnt[c1] != 1) continue;
                // Only unmatch a `Clean_outside` sole caller statically when `tot_cnt[c1] > 1` AND
                // `c1` is inlinable (`needs_cone`) AND `c1` is NOT in `Cone(Dirty)` (meaning `Dirty_M1`
                // called `c1` in Build 1 and `Dirty_M2` stopped calling `c1`). Any `1 <-> 2` flip on
                // a callee inside `Cone(Dirty)` is caught exactly at runtime during Phase 1.
                if (tot_cnt[c1] == 1 or !s1.pre_fns[c1].needs_cone) continue;
                const c2 = if (match_1_to_2[c1] != NONE) match_1_to_2[c1] else barrier_1_to_2[c1];
                if (c2 != NONE and in_cone[c2]) continue;
                if (clean_clone_cnt[c1] != 0) {
                    logTimes("matchAndClose: clone sole caller c1={}", .{c1});
                    return null;
                }
                const sole_w2 = clean_xor[c1];
                if (sole_w2 >= n2) return null;
                try to_unmatch.append(scratch, sole_w2);
            }
        }
        var newly_unmatched = false;
        for (to_unmatch.items) |sole_w2| {
            const sc1 = match_2_to_1[sole_w2];
            if (sc1 != NONE) {
                match_2_to_1[sole_w2] = NONE;
                match_1_to_2[sc1] = NONE;
                if (can_barriers and barrier_2_to_1[sole_w2] == NONE and barrier_1_to_2[sc1] == NONE) {
                    const bk = Barrier.classify(module, s1, pre2, barrier_blocked_1, devirt_target_2, sole_w2, sc1);
                    if (bk != 0) {
                        barrier_2_to_1[sole_w2] = sc1;
                        barrier_1_to_2[sc1] = sole_w2;
                        barrier_kind[sole_w2] = bk;
                    }
                }
                newly_unmatched = true;
            }
        }
        if (!newly_unmatched) {
            // Keep only active barriers actually referenced by at least one `Clean` function,
            // and compute their `Clean` reverse-reachable ancestors to guard against post-devirt cycles.
            // Track the minimum `Clean` ancestor of `bk=2` (direct-call) barriers separately, since
            // `bk=1` (`fn_ptr`-only) barriers are never entered from `Clean_outside` via direct-call DFS.
            var barrier_count: usize = 0;
            @memset(barrier_ancestors, false);
            var anc_q: ArrayListUnmanaged(u32) = .empty;
            var full_anc_seen = try scratch.alloc(bool, n2);
            @memset(full_anc_seen, false);
            var full_anc_q: ArrayListUnmanaged(u32) = .empty;
            for (0..n2) |i| {
                const bk = barrier_kind[i];
                if (bk == 0) continue;
                const id2: u32 = @intCast(i);
                var used_by_clean = false;
                for (rev_data[rev_off[id2]..rev_off[id2 + 1]]) |caller2| {
                    if (match_2_to_1[caller2] != NONE) {
                        used_by_clean = true;
                        if (!barrier_ancestors[caller2]) {
                            barrier_ancestors[caller2] = true;
                            try anc_q.append(scratch, caller2);
                        }
                        if (bk == 2 and !full_anc_seen[caller2]) {
                            full_anc_seen[caller2] = true;
                            try full_anc_q.append(scratch, caller2);
                        }
                    }
                }
                if (used_by_clean) {
                    barrier_count += 1;
                } else {
                    const b1 = barrier_2_to_1[id2];
                    if (b1 != NONE) barrier_1_to_2[b1] = NONE;
                    barrier_2_to_1[id2] = NONE;
                    barrier_kind[id2] = 0;
                }
            }
            var ah: usize = 0;
            while (ah < anc_q.items.len) : (ah += 1) {
                const cur = anc_q.items[ah];
                for (rev_data[rev_off[cur]..rev_off[cur + 1]]) |caller2| {
                    if (match_2_to_1[caller2] != NONE and !barrier_ancestors[caller2]) {
                        barrier_ancestors[caller2] = true;
                        try anc_q.append(scratch, caller2);
                    }
                }
            }
            var fh: usize = 0;
            while (fh < full_anc_q.items.len) : (fh += 1) {
                const cur = full_anc_q.items[fh];
                for (rev_data[rev_off[cur]..rev_off[cur + 1]]) |caller2| {
                    if (match_2_to_1[caller2] != NONE and !full_anc_seen[caller2]) {
                        full_anc_seen[caller2] = true;
                        try full_anc_q.append(scratch, caller2);
                    }
                }
            }
            var min_barrier_anc: u32 = NONE;
            for (full_anc_q.items) |anc| {
                if (anc < min_barrier_anc) min_barrier_anc = anc;
            }
            return .{
                .match_2_to_1 = match_2_to_1,
                .match_1_to_2 = match_1_to_2,
                .barrier_2_to_1 = barrier_2_to_1,
                .barrier_1_to_2 = barrier_1_to_2,
                .barrier_kind = barrier_kind,
                .barrier_ancestors = barrier_ancestors,
                .is_dirty = is_dirty,
                .in_cone = in_cone,
                .dirty_count = dirty_count,
                .cone_count = cone_queue.items.len,
                .live_count = live_count,
                .barrier_count = barrier_count,
                .min_barrier_anc = min_barrier_anc,
            };
        }
    }
    logTimes("matchAndClose: fixpoint iters exceeded", .{});
    return null;
}

const RoundUseInfo = struct {
    ext_uses: []u8,
    b1_was_sole: []bool,
};

fn computeExtUsesForRound(
    scratch: Allocator,
    s1: *const Snapshot,
    fn_map: []const u32,
    in_cone: []const bool,
    n2: usize,
    round: u16,
    running_clean_cnt: []u32,
    running_tot_cnt: []u32,
    delta_cursor: *usize,
) !RoundUseInfo {
    // Advance exact `Clean_outside` and total Build-1 use counts up through `round`.
    while (delta_cursor.* < s1.edge_deltas.len and s1.edge_deltas[delta_cursor.*].round <= round) {
        const d = s1.edge_deltas[delta_cursor.*];
        delta_cursor.* += 1;
        if (d.callee >= running_clean_cnt.len) continue;
        running_tot_cnt[d.callee] = running_tot_cnt[d.callee] + d.new_cnt - d.old_cnt;
        const caller_clean_out: bool = if (d.caller < s1.n_pre) blk: {
            const w2 = fn_map[d.caller];
            break :blk w2 != NONE and w2 < in_cone.len and !in_cone[w2];
        } else if (d.caller < s1.n_pre + s1.clone_count) blk: {
            const clone_id2 = fn_map[d.caller];
            break :blk clone_id2 != NONE and !(clone_id2 < in_cone.len and in_cone[clone_id2]);
        } else false;
        if (caller_clean_out) {
            running_clean_cnt[d.callee] = running_clean_cnt[d.callee] + d.new_cnt - d.old_cnt;
        }
    }
    const ext = try scratch.alloc(u8, n2);
    @memset(ext, 0);
    const was_sole = try scratch.alloc(bool, n2);
    @memset(was_sole, false);
    for (running_clean_cnt, running_tot_cnt, 0..) |cnt, tot, c1| {
        if (c1 >= fn_map.len) break;
        const c2 = fn_map[c1];
        if (c2 == NONE or c2 >= n2) continue;
        ext[c2] = @intCast(@min(2, cnt));
        was_sole[c2] = tot == 1;
    }
    return .{ .ext_uses = ext, .b1_was_sole = was_sole };
}

fn buildRebindMaps(
    scratch: Allocator,
    s1: *const Snapshot,
    pre2: *const PreIndex,
    module: *const Module,
    match_1_to_2: []const u32,
    barrier_1_to_2: []const u32,
    new_tables_start: u32,
    new_masks_off: u32,
    cmp_helper_2: u32,
) !?RebindMaps {
    const n1 = s1.n_pre;
    const n2: u32 = @intCast(pre2.pre_fns.len);

    // Function ID map: `0..n_pre_1` (clean + active barriers), clones `n_pre_1..n_pre_1+clone_count`, optional `cmp_helper`.
    const fn_map = try scratch.alloc(u32, s1.n_post);
    @memset(fn_map, NONE);
    for (0..n1) |id1| {
        const m2 = match_1_to_2[id1];
        fn_map[id1] = if (m2 != NONE) m2 else if (id1 < barrier_1_to_2.len) barrier_1_to_2[id1] else NONE;
    }
    for (0..s1.clone_count) |j| {
        if (n1 + j < fn_map.len) fn_map[n1 + j] = n2 + @as(u32, @intCast(j));
    }
    if (s1.cmp_info.helper_id != NONE and s1.cmp_info.helper_id < fn_map.len) {
        fn_map[s1.cmp_info.helper_id] = cmp_helper_2;
    }

    var rodata_map: AutoHashMapUnmanaged(u32, u32) = .empty;
    var global_map: AutoHashMapUnmanaged(u32, u32) = .empty;
    var thread_map: AutoHashMapUnmanaged(u32, u32) = .empty;
    var extern_map: AutoHashMapUnmanaged(u32, u32) = .empty;

    for (s1.peval_tables) |pt| {
        const old_off = math.add(u32, s1.old_tables_start, pt.rel_off) catch return null;
        const new_off = math.add(u32, new_tables_start, pt.rel_off) catch return null;
        try rodata_map.put(scratch, old_off, new_off);
    }
    if (s1.short_copies_masks_rel_off != NONE and new_masks_off != NONE) {
        const old_mask_off = math.add(u32, s1.old_tables_start, s1.short_copies_masks_rel_off) catch return null;
        try rodata_map.put(scratch, old_mask_off, new_masks_off);
    }
    var seen_globals: AutoHashMapUnmanaged(u32, u32) = .empty;
    var seen_threads: AutoHashMapUnmanaged(u32, u32) = .empty;
    for (s1.rodata_witnesses) |ow| {
        if (resolveWitness(ow, match_1_to_2, pre2.fn_rodata_refs)) |new_off| {
            try rodata_map.put(scratch, ow.old_off, new_off);
        }
    }
    for (s1.global_witnesses) |ow| {
        if (resolveWitness(ow, match_1_to_2, pre2.fn_global_refs)) |new_off| {
            // Two distinct old globals mapping to the same new offset signals an ambiguous swap.
            const rev = try seen_globals.getOrPut(scratch, new_off);
            if (rev.found_existing and rev.value_ptr.* != ow.old_off) return null;
            rev.value_ptr.* = ow.old_off;
            try global_map.put(scratch, ow.old_off, new_off);
        }
    }
    for (s1.thread_witnesses) |ow| {
        if (resolveWitness(ow, match_1_to_2, pre2.fn_thread_refs)) |new_off| {
            const rev = try seen_threads.getOrPut(scratch, new_off);
            if (rev.found_existing and rev.value_ptr.* != ow.old_off) return null;
            rev.value_ptr.* = ow.old_off;
            try thread_map.put(scratch, ow.old_off, new_off);
        }
    }

    var name_to_sym: std.StringHashMapUnmanaged(u32) = .empty;
    try name_to_sym.ensureTotalCapacity(scratch, @intCast(module.extern_syms.items.len));
    for (module.extern_syms.items, 0..) |sym_name, idx| {
        name_to_sym.putAssumeCapacity(sym_name, @intCast(idx));
    }
    for (s1.extern_entries) |e| {
        if (name_to_sym.get(e.name)) |mapped| {
            try extern_map.put(scratch, e.old_sym, mapped);
        }
    }

    return .{
        .fn_map = fn_map,
        .rodata_map = rodata_map,
        .global_map = global_map,
        .thread_map = thread_map,
        .extern_map = extern_map,
    };
}

fn resolveWitness(ow: OffsetWitness, match_1_to_2: []const u32, refs: []const []const u32) ?u32 {
    var resolved: ?u32 = null;
    for (ow.fns, ow.idxs) |fn_id, idx| {
        if (fn_id < match_1_to_2.len) {
            const id2 = match_1_to_2[fn_id];
            if (id2 != NONE and idx < refs[id2].len) {
                const candidate = math.add(u32, refs[id2][idx], ow.delta) catch return null;
                if (resolved) |prev| {
                    if (prev != candidate) return null;
                } else {
                    resolved = candidate;
                }
            }
        }
    }
    return resolved;
}

const platform = @import("../../accel/platform.zig");

fn logTimes(comptime fmt: []const u8, args: anytype) void {
    if (platform.timing()) {
        std.debug.print("cross_round: " ++ fmt ++ "\n", args);
    }
}

const AttemptResult = enum { complete, phase1_only, post_abi_only, fallback, retry_cone };

/// Attempts exact cross-round delta reuse for `rounds()` on `module`.
/// Returns `.complete` (all done), `.phase1_only` (Phase 1 done, caller runs Phase 2),
/// or `.fallback` (module restored identically to pre-`rounds`, caller runs full `rounds()`).
pub fn tryReplay(
    allocator: Allocator,
    module: *Module,
    opts: driver.OptimizeOptions,
    store: Store,
    team: ?*ssa.jobs.Team,
    changes: []bool,
    effects_cache: *effects.Cache,
    effects_dirty: []bool,
    each_fn: anytype,
) !ReplayOutcome {
    if (choices.left != null or module.entries == null or module.sections.items.len != 0 or module.traces != null) {
        return .fallback;
    }
    var arena = heap.ArenaAllocator.init(heap.smp_allocator);
    defer arena.deinit();
    const scratch = arena.allocator();

    var timer = platform.Timer.start();
    const raw = (try store.calls.load(store.context, scratch, module, team)) orelse {
        logTimes("miss (no snapshot)", .{});
        return .fallback;
    };
    const s1 = decodeSnapshot(scratch, raw) catch {
        logTimes("fallback (decode)", .{});
        return .fallback;
    };
    timer.lap("cross_round load+decode");

    if (s1.hot_cold_layout != opts.hot_cold_layout or
        s1.vectors != opts.vectors or
        s1.word != module.word or
        s1.has_personality != (module.personality != null))
    {
        logTimes("fallback (header mismatch)", .{});
        return .fallback;
    }

    const pre2 = try buildPreIndex(scratch, module, team);
    timer.lap("cross_round pre_index");
    if (pre2.has_profile != s1.has_profile or pre2.has_fixed_overflow) {
        logTimes("fallback (profile={} fixed_overflow={})", .{
            pre2.has_profile != s1.has_profile,
            pre2.has_fixed_overflow,
        });
        return .fallback;
    }

    var extra_cone_seeds: ArrayListUnmanaged(u32) = .empty;
    var missing_out: ArrayListUnmanaged(u32) = .empty;
    for (0..3) |attempt| {
        missing_out.clearRetainingCapacity();
        const res = try tryReplayOnce(
            allocator,
            scratch,
            module,
            opts,
            store,
            &s1,
            &pre2,
            extra_cone_seeds.items,
            &missing_out,
            team,
            changes,
            effects_cache,
            effects_dirty,
            each_fn,
        );
        switch (res) {
            .complete => return .complete,
            .phase1_only => return .phase1_only,
            .post_abi_only => return .post_abi_only,
            .fallback => return .fallback,
            .retry_cone => {
                if (attempt == 2 or missing_out.items.len == 0) {
                    logTimes("fallback (cone retry limit reached missing={})", .{missing_out.items.len});
                    return .fallback;
                }
                logTimes("retry_cone attempt={} added={}", .{ attempt + 1, missing_out.items.len });
                try extra_cone_seeds.appendSlice(scratch, missing_out.items);
            },
        }
    }
    return .fallback;
}

fn tryReplayOnce(
    allocator: Allocator,
    scratch: Allocator,
    module: *Module,
    opts: driver.OptimizeOptions,
    store: Store,
    s1: *const Snapshot,
    pre2: *const PreIndex,
    extra_cone_2: []const u32,
    missing_out: *ArrayListUnmanaged(u32),
    team: ?*ssa.jobs.Team,
    changes: []bool,
    effects_cache: *effects.Cache,
    effects_dirty: []bool,
    each_fn: anytype,
) !AttemptResult {
    var timer = platform.Timer.start();
    const initial_matched = (try matchAndClose(scratch, module, s1, pre2, &.{}, extra_cone_2)) orelse {
        logTimes("fallback (matchAndClose)", .{});
        return .fallback;
    };
    const can_tail_budget = s1.budget_refused and
        !s1.sensitive_overflow and
        s1.first_sensitive_round != math.maxInt(u16) and
        s1.sensitive_fns.len != 0;
    var tail_budget_mode = false;
    const matched: MatchState = if (initial_matched.dirty_count != 0 and can_tail_budget) blk: {
        if (try matchAndClose(scratch, module, s1, pre2, s1.sensitive_fns, extra_cone_2)) |m_tail| {
            tail_budget_mode = true;
            break :blk m_tail;
        }
        break :blk initial_matched;
    } else initial_matched;
    timer.lap("cross_round match");
    logTimes("match dirty={} cone={} live={} barriers={}", .{
        matched.dirty_count,
        matched.cone_count,
        matched.live_count,
        matched.barrier_count,
    });
    if (matched.live_count > 16 and matched.cone_count * 100 > matched.live_count * max_cone_percent) {
        logTimes("fallback (cone cap cone={} live={})", .{ matched.cone_count, matched.live_count });
        return .fallback;
    }

    // Verify personality matches.
    if (s1.has_personality) {
        if (s1.personality_id >= s1.n_pre or matched.match_1_to_2[s1.personality_id] != module.personality.?) {
            logTimes("fallback (personality)", .{});
            return .fallback;
        }
    }

    // Verify all Build-1 specialize clone creators, targets, and redirected callers are in `Clean`.
    var seeded_clones: [specialize.max_clones]specialize.Key = undefined;
    for (0..s1.clone_count) |j| {
        const cl = s1.clones[j];
        if (cl.creator >= s1.n_pre or cl.key.target >= s1.n_pre) {
            logTimes("fallback (clone bounds)", .{});
            return .fallback;
        }
        const c2 = matched.match_1_to_2[cl.creator];
        const t2 = matched.match_1_to_2[cl.key.target];
        if (c2 == NONE or t2 == NONE) {
            logTimes("fallback (clone dirty j={} creator={} target={})", .{ j, cl.creator, cl.key.target });
            return .fallback;
        }
        seeded_clones[j] = cl.key;
        seeded_clones[j].target = t2;
    }
    for (s1.redirects) |redir| {
        if (redir.caller >= s1.n_pre or matched.match_1_to_2[redir.caller] == NONE) {
            logTimes("fallback (redirect dirty caller={})", .{redir.caller});
            return .fallback;
        }
    }

    // Verify all Build-1 `peval` rodata tables were emitted by `Clean` functions in monotonic `FnId` order.
    var prev_peval_round: u16 = 0;
    var prev_peval_fn2: u32 = 0;
    var have_prev_peval = false;
    var expected_peval: ArrayListUnmanaged(peval.RodataHook.Expected) = .empty;
    for (s1.peval_tables) |pt| {
        if (pt.fn_id >= s1.n_pre) {
            logTimes("fallback (peval bounds)", .{});
            return .fallback;
        }
        const fn2 = matched.match_1_to_2[pt.fn_id];
        if (fn2 == NONE) {
            logTimes("fallback (peval dirty fn={})", .{pt.fn_id});
            return .fallback;
        }
        if (have_prev_peval and pt.round == prev_peval_round and fn2 < prev_peval_fn2) {
            logTimes("fallback (peval order)", .{});
            return .fallback;
        }
        prev_peval_round = pt.round;
        prev_peval_fn2 = fn2;
        have_prev_peval = true;
    }

    // Capture full rollback state and isolate `Cone(Dirty)` with deep clones before any mutation of `module`
    // so `rollback.apply(module)` always restores untouched original function columns on error, retry, or fallback.
    const rollback = try ModuleRollback.capture(scratch, module);
    var committed = false;
    errdefer if (!committed) rollback.apply(module);
    const n_pre_2: usize = module.functions.items.len;
    for (0..n_pre_2) |id2| {
        if (matched.in_cone[id2] and !module.functions.items[id2].absent()) {
            const cloned = try module.functions.items[id2].clone(allocator);
            module.functions.items[id2] = cloned;
        }
    }
    const new_tables_start: u32 = @intCast(mem.alignForward(usize, module.rodata.items.len, 8));

    // Replay `peval` rodata tables into `M2.rodata` in exact Build-1 order.
    for (s1.peval_tables) |pt| {
        const off = try module.addAlignedRodata(allocator, pt.bytes, 8);
        if (off - new_tables_start != pt.rel_off) {
            rollback.apply(module);
            return .fallback;
        }
        const fn2 = matched.match_1_to_2[pt.fn_id];
        if (matched.in_cone[fn2]) {
            try expected_peval.append(scratch, .{
                .round = pt.round,
                .fn_id = fn2,
                .offset = off,
                .bytes = pt.bytes,
            });
        }
    }

    // Build Phase-1 rebind maps (without `short_copies` masks or `cmp_helper` yet).
    const pre_maps = (try buildRebindMaps(
        scratch,
        s1,
        pre2,
        module,
        matched.match_1_to_2,
        matched.barrier_1_to_2,
        new_tables_start,
        NONE,
        NONE,
    )) orelse {
        logTimes("fallback (pre_maps)", .{});
        rollback.apply(module);
        return .fallback;
    };

    // Index `S1.surviving` by `fn_id` (`0..s1.n_post-1`).
    const surv_by_id = try scratch.alloc(?usize, s1.n_post);
    @memset(surv_by_id, null);
    for (s1.surviving, 0..) |sv, idx| {
        if (sv.fn_id < surv_by_id.len) surv_by_id[sv.fn_id] = idx;
    }

    // Compute `Clean_outside` post-round-0 instruction count so round-0 replay uses the exact M2 program budget.
    var clean_outside_r0_insts: u64 = 0;
    for (0..n_pre_2) |id2| {
        if (!matched.in_cone[id2] and !pre2.pre_fns[id2].absent) {
            const id1 = matched.match_2_to_1[id2];
            if (id1 != NONE) clean_outside_r0_insts += s1.pre_fns[id1].r0_insts;
        }
    }
    const budget_m2_no_cone = @max(
        4 * 4096,
        @as(usize, @intCast(clean_outside_r0_insts)) * choices.limits.program / 100,
    );

    // Run Phase 1 (`rounds 0..K`) restricted strictly to `Cone(Dirty)`.
    const cone_mask = try scratch.alloc(bool, changes.len);
    @memset(cone_mask, false);
    @memcpy(cone_mask[0..n_pre_2], matched.in_cone);

    const dirty_mask = try scratch.alloc(bool, changes.len);
    @memset(dirty_mask, false);
    @memcpy(dirty_mask[0..n_pre_2], matched.is_dirty);

    @memset(changes, false);
    @memcpy(changes[0..n_pre_2], matched.in_cone);
    @memset(effects_dirty, false);
    @memcpy(effects_dirty[0..n_pre_2], matched.in_cone);

    // Seed `effects_cache` with Build 1's exact round-0 `effects` for all `Clean_outside` functions
    // (whose effects are guaranteed invariant across rounds because `!needs_cone`), and prepare
    // `outside_needs_cone` / `outside_r0_insts` for `inliner`.
    const clean_out_mask = try scratch.alloc(bool, n_pre_2);
    const outside_needs_cone = try scratch.alloc(bool, n_pre_2);
    const outside_must_follow = try scratch.alloc(bool, n_pre_2);
    const outside_r0_meta_insts = try scratch.alloc(u32, n_pre_2);
    @memset(clean_out_mask, false);
    @memset(outside_needs_cone, true);
    @memset(outside_must_follow, true);
    @memset(outside_r0_meta_insts, 0);
    const prune_clean_edges = canPruneCleanEdges(s1);
    var clean_inside_active_union: u32 = 0;
    for (0..n_pre_2) |id2| {
        if (!pre2.pre_fns[id2].absent) {
            const id1 = matched.match_2_to_1[id2];
            if (id1 != NONE) {
                if (!matched.in_cone[id2]) {
                    clean_out_mask[id2] = true;
                    outside_needs_cone[id2] = s1.pre_fns[id1].needs_cone or matched.barrier_ancestors[id2];
                    outside_must_follow[id2] = if (prune_clean_edges)
                        s1.pre_fns[id1].edge_must_follow
                    else
                        s1.pre_fns[id1].needs_cone;
                    outside_r0_meta_insts[id2] = s1.pre_fns[id1].r0_meta_insts;
                } else if (!matched.is_dirty[id2]) {
                    clean_inside_active_union |= s1.pre_fns[id1].active_rounds;
                }
            }
        }
    }
    try seedEffectsCache(effects_cache, module, s1, pre_maps.fn_map, surv_by_id, clean_out_mask, NONE, .round0);

    // Determine which Build-1 specialized clones will be materialized inside `Cone(Dirty)`.
    var cone_clone: [specialize.max_clones]bool = @splat(false);
    for (s1.redirects) |redir| {
        if (redir.clone_idx < s1.clone_count and redir.caller < s1.n_pre) {
            const c2 = matched.match_1_to_2[redir.caller];
            if (c2 != NONE and matched.in_cone[c2]) cone_clone[redir.clone_idx] = true;
        }
    }

    // Partition Build-1 per-round growth into `Dirty_M1`, `Clean_inside`, and `Clean_outside`.
    const n_rounds_cap: usize = @as(usize, s1.num_rounds) + 1;
    const cone_growth_m1 = try scratch.alloc(u64, if (s1.budget_refused) n_rounds_cap else 0);
    const dirty_growth_m1 = try scratch.alloc(u64, if (s1.budget_refused) n_rounds_cap else 0);
    const clean_growth_m1 = try scratch.alloc(u64, if (s1.budget_refused) n_rounds_cap else 0);
    var clean_tight_growth = false;
    const has_clean_spender = try scratch.alloc(bool, if (s1.budget_refused) n_rounds_cap else 0);
    const max_clean_spender = try scratch.alloc(u32, if (s1.budget_refused) n_rounds_cap else 0);
    const clean_clone_spent = try scratch.alloc(bool, if (s1.budget_refused) n_rounds_cap else 0);
    const seen_dirty_m1 = try scratch.alloc(bool, if (s1.budget_refused) n_rounds_cap else 0);
    const dirty_m1_before_clean = try scratch.alloc(bool, if (s1.budget_refused) n_rounds_cap else 0);
    // Compute which `Dirty` IDs are guaranteed to be their own DFS root in both Build 1 and Build 2
    // (no smaller `Dirty` ID can reach them via `ref_fns`).
    const dirty_own_root = try scratch.alloc(bool, if (s1.budget_refused) n_pre_2 else 0);
    if (s1.budget_refused) {
        for (0..n_pre_2) |id2| {
            dirty_own_root[id2] = dirty_mask[id2] and id2 < s1.n_pre and matched.match_1_to_2[id2] == NONE;
        }
        const min_reach_m1 = try scratch.alloc(u32, s1.n_pre);
        const min_reach_m2 = try scratch.alloc(u32, n_pre_2);
        @memset(min_reach_m1, NONE);
        @memset(min_reach_m2, NONE);
        var q_root: ArrayListUnmanaged(u32) = .empty;
        for (0..s1.n_pre) |r1| {
            if (s1.pre_fns[r1].absent or matched.match_1_to_2[r1] != NONE) continue;
            if (min_reach_m1[r1] != NONE) continue;
            min_reach_m1[r1] = @intCast(r1);
            q_root.clearRetainingCapacity();
            try q_root.append(scratch, @intCast(r1));
            var qh: usize = 0;
            while (qh < q_root.items.len) : (qh += 1) {
                const cur = q_root.items[qh];
                const pf = s1.pre_fns[cur];
                for (s1.pre_ref_fns[pf.ref_fns_start..][0..pf.ref_fns_len]) |tgt| {
                    if (tgt < s1.n_pre and
                        !s1.pre_fns[tgt].absent and
                        matched.match_1_to_2[tgt] == NONE and
                        min_reach_m1[tgt] == NONE)
                    {
                        min_reach_m1[tgt] = @intCast(r1);
                        try q_root.append(scratch, tgt);
                    }
                }
            }
        }
        for (0..n_pre_2) |r2| {
            if (!dirty_mask[r2] or min_reach_m2[r2] != NONE) continue;
            min_reach_m2[r2] = @intCast(r2);
            q_root.clearRetainingCapacity();
            try q_root.append(scratch, @intCast(r2));
            var qh: usize = 0;
            while (qh < q_root.items.len) : (qh += 1) {
                const cur = q_root.items[qh];
                const pf = pre2.pre_fns[cur];
                for (pre2.ref_fns[pf.ref_fns_start..][0..pf.ref_fns_len]) |tgt| {
                    if (tgt < n_pre_2 and dirty_mask[tgt] and min_reach_m2[tgt] == NONE) {
                        min_reach_m2[tgt] = @intCast(r2);
                        try q_root.append(scratch, tgt);
                    }
                }
            }
        }
        for (0..n_pre_2) |id2| {
            if (!dirty_own_root[id2]) continue;
            if (min_reach_m1[id2] != id2 or min_reach_m2[id2] != id2) dirty_own_root[id2] = false;
        }
    }
    // In Build 1 round `first_sensitive_round`, every `Dirty_M1` entry with `!rg.tight` ran strictly
    // before `s1.tight_start_fn` (when headroom was >= `s1.min_safe_headroom`).
    var b1_before_tight_dirty_growth: u64 = 0;
    if (s1.budget_refused) {
        @memset(cone_growth_m1, 0);
        @memset(dirty_growth_m1, 0);
        @memset(clean_growth_m1, 0);
        @memset(has_clean_spender, false);
        @memset(max_clean_spender, 0);
        @memset(clean_clone_spent, false);
        @memset(seen_dirty_m1, false);
        @memset(dirty_m1_before_clean, false);
        for (s1.round_growth) |rg| {
            if (rg.round >= n_rounds_cap) continue;
            if (rg.fn_id >= s1.n_pre) {
                const j = rg.fn_id - s1.n_pre;
                if (j < s1.clone_count and cone_clone[j]) {
                    cone_growth_m1[rg.round] += rg.growth;
                } else {
                    if (rg.tight) clean_tight_growth = true;
                    clean_growth_m1[rg.round] += rg.growth;
                    if (rg.growth != 0) clean_clone_spent[rg.round] = true;
                }
                continue;
            }
            const id2: u32 = matched.match_1_to_2[rg.fn_id];
            if (id2 == NONE) {
                const is_bt = rg.round == s1.first_sensitive_round and !rg.tight;
                if (is_bt) {
                    b1_before_tight_dirty_growth += rg.growth;
                } else if (rg.growth != 0 and !(rg.fn_id < dirty_own_root.len and dirty_own_root[rg.fn_id])) {
                    seen_dirty_m1[rg.round] = true;
                }
                cone_growth_m1[rg.round] += rg.growth;
                dirty_growth_m1[rg.round] += rg.growth;
            } else if (matched.in_cone[id2]) {
                cone_growth_m1[rg.round] += rg.growth;
            } else {
                if (rg.tight) clean_tight_growth = true;
                clean_growth_m1[rg.round] += rg.growth;
                if (rg.growth != 0) {
                    if (seen_dirty_m1[rg.round]) dirty_m1_before_clean[rg.round] = true;
                    if (!has_clean_spender[rg.round] or id2 > max_clean_spender[rg.round]) {
                        has_clean_spender[rg.round] = true;
                        max_clean_spender[rg.round] = id2;
                    }
                }
            }
        }
    }
    const replay_sens_mask = try scratch.alloc(bool, if (tail_budget_mode) changes.len else 0);
    if (tail_budget_mode) {
        @memset(replay_sens_mask, false);
        for (s1.sensitive_fns) |sid1| {
            if (sid1 < s1.n_pre) {
                const sid2 = matched.match_1_to_2[sid1];
                if (sid2 != NONE and sid2 < replay_sens_mask.len) replay_sens_mask[sid2] = true;
            }
        }
        // Sensitive functions were forced into `Dirty` (so `match_1_to_2` is `NONE`), so map them via `initial_matched`.
        for (s1.sensitive_fns) |sid1| {
            if (sid1 < s1.n_pre) {
                const sid2 = initial_matched.match_1_to_2[sid1];
                if (sid2 != NONE and sid2 < replay_sens_mask.len) replay_sens_mask[sid2] = true;
            }
        }
    }

    const tight_start_2: u32 = if (tail_budget_mode and s1.tight_start_fn < s1.n_pre)
        initial_matched.match_1_to_2[s1.tight_start_fn]
    else
        NONE;
    const fsr_clean_growth: u64 = if (tail_budget_mode and s1.first_sensitive_round < clean_growth_m1.len)
        clean_growth_m1[s1.first_sensitive_round]
    else
        0;

    // Pre-map Build-1 clone records, redirects, blocked specialization sites, and `Clean_outside`
    // round-0 direct-call overrides to `M2` FnIds so `inliner.verifyReplaySpecOrder` can verify
    // exact post-`each_fn`/post-`devirt` round-0 postorder before mutating any function.
    const dirty_can_skip_spec = try scratch.alloc(bool, n_pre_2);
    @memset(dirty_can_skip_spec, false);
    var replay_clones: [specialize.max_clones]inliner.InlineHook.CloneRecord = undefined;
    var replay_redirects: []inliner.InlineHook.RedirectRecord = &.{};
    var replay_blocked_specs: ArrayListUnmanaged(inliner.InlineHook.BlockedSpec) = .empty;
    var replay_r0_override_idx: []u32 = &.{};
    var replay_r0_overrides: ArrayListUnmanaged(inliner.InlineHook.CallOverride) = .empty;
    var replay_r0_call_pool: ArrayListUnmanaged(u32) = .empty;
    if (s1.clone_count != 0) {
        if (s1.blocked_specs_overflow) {
            logTimes("fallback (blocked_specs overflow)", .{});
            rollback.apply(module);
            return .fallback;
        }
        for (0..s1.clone_count) |j| {
            replay_clones[j] = .{
                .creator = matched.match_1_to_2[s1.clones[j].creator],
                .key = seeded_clones[j],
                .target_before_creator = s1.clones[j].target_before_creator,
            };
        }
        replay_redirects = try scratch.alloc(inliner.InlineHook.RedirectRecord, s1.redirects.len);
        for (s1.redirects, replay_redirects) |redir, *dst| {
            dst.* = .{
                .caller = matched.match_1_to_2[redir.caller],
                .clone_idx = redir.clone_idx,
                .target_before_caller = redir.target_before_caller,
            };
        }
        for (s1.blocked_specs) |bs| {
            const c2 = matched.match_1_to_2[bs.caller];
            if (c2 != NONE) {
                const t2 = matched.match_1_to_2[bs.target];
                if (t2 == NONE) {
                    logTimes("fallback (blocked_spec dirty target={})", .{bs.target});
                    rollback.apply(module);
                    return .fallback;
                }
                try replay_blocked_specs.append(scratch, .{
                    .caller = c2,
                    .target = t2,
                    .blocker_clone_idx = bs.blocker_clone_idx,
                    .target_before_caller = bs.target_before_caller,
                });
            }
        }
        if (s1.r0_call_overrides.len != 0) {
            replay_r0_override_idx = try scratch.alloc(u32, n_pre_2);
            @memset(replay_r0_override_idx, NONE);
            for (s1.r0_call_overrides) |ov| {
                const fn2 = matched.match_1_to_2[ov.fn_id];
                if (fn2 == NONE or matched.in_cone[fn2]) continue;
                const start: u32 = @intCast(replay_r0_call_pool.items.len);
                for (s1.r0_call_pool[ov.start..][0..ov.len]) |callee1| {
                    const callee2 = pre_maps.fn_map[callee1];
                    if (callee2 == NONE) {
                        logTimes("fallback (r0_call_override dirty callee={})", .{callee1});
                        rollback.apply(module);
                        return .fallback;
                    }
                    try replay_r0_call_pool.append(scratch, callee2);
                }
                replay_r0_override_idx[fn2] = @intCast(replay_r0_overrides.items.len);
                try replay_r0_overrides.append(scratch, .{
                    .fn_id = fn2,
                    .start = start,
                    .len = ov.len,
                });
            }
        }
    }

    const barrier_r0_meta_insts = try scratch.alloc(u32, if (matched.barrier_count != 0) n_pre_2 else 0);
    const barrier_init_silent = try scratch.alloc(bool, if (matched.barrier_count != 0) n_pre_2 else 0);
    const barrier_r0_noreturn = try scratch.alloc(bool, if (matched.barrier_count != 0) n_pre_2 else 0);
    if (matched.barrier_count != 0) {
        @memset(barrier_r0_meta_insts, 0);
        @memset(barrier_init_silent, false);
        @memset(barrier_r0_noreturn, false);
        for (0..n_pre_2) |id2| {
            if (matched.barrier_kind[id2] == 0) continue;
            const id1 = matched.barrier_2_to_1[id2];
            assert(id1 != NONE);
            barrier_r0_meta_insts[id2] = s1.pre_fns[id1].r0_meta_insts;
            barrier_init_silent[id2] = s1.pre_fns[id1].init_silent;
            barrier_r0_noreturn[id2] = module.functions.items[id2].attrs.noreturn_;
        }
    }

    const Work = @import("call_graph.zig").Work;
    var work: ?Work = null;
    var inline_hook: inliner.InlineHook = .{
        .mode = .replay,
        .a = scratch,
        .clean_outside_r0_insts = clean_outside_r0_insts,
        .replay_budget_m2 = budget_m2_no_cone,
        .replay_sensitive_round = s1.first_sensitive_round,
        .replay_tight_start_fn = tight_start_2,
        .replay_fsr_clean_growth = fsr_clean_growth,
        .replay_sensitive_mask = replay_sens_mask,
        .in_cone = cone_mask,
        .is_dirty = dirty_mask,
        .outside_needs_cone = outside_needs_cone,
        .outside_must_follow = outside_must_follow,
        .outside_r0_meta_insts = outside_r0_meta_insts,
        .barrier_kind = if (matched.barrier_count != 0) matched.barrier_kind else &.{},
        .barrier_r0_meta_insts = barrier_r0_meta_insts,
        .barrier_init_silent = barrier_init_silent,
        .barrier_r0_noreturn = barrier_r0_noreturn,
        .seeded_clones = seeded_clones[0..s1.clone_count],
        .replay_clones = replay_clones[0..s1.clone_count],
        .replay_redirects = replay_redirects,
        .replay_blocked_specs = replay_blocked_specs.items,
        .replay_r0_override_idx = replay_r0_override_idx,
        .replay_r0_overrides = replay_r0_overrides.items,
        .replay_r0_call_pool = replay_r0_call_pool.items,
        .dirty_can_skip_spec = dirty_can_skip_spec,
    };
    var budget_underflow = false;
    var peval_hook: peval.RodataHook = .{
        .mode = .replay,
        .a = scratch,
        .expected = expected_peval.items,
        .is_dirty = dirty_mask,
        .in_cone = cone_mask,
    };
    const n_with_clones: usize = @as(usize, s1.n_pre) + s1.clone_count;
    const running_clean_cnt = try scratch.alloc(u32, n_with_clones);
    @memset(running_clean_cnt, 0);
    const running_tot_cnt = try scratch.alloc(u32, n_with_clones);
    @memset(running_tot_cnt, 0);
    var delta_cursor: usize = 0;
    var scc_cursor: usize = 0;
    var eff_scc_cursor: usize = 0;
    var round_scc_cands: ArrayListUnmanaged(inliner.InlineHook.SccEntry) = .empty;
    var clean_monotone = true;
    {
        var prev_clean_id2: u32 = 0;
        var have_clean = false;
        for (0..s1.n_pre) |id1| {
            const id2 = matched.match_1_to_2[id1];
            if (id2 != NONE) {
                if (have_clean and id2 <= prev_clean_id2) {
                    clean_monotone = false;
                    break;
                }
                prev_clean_id2 = id2;
                have_clean = true;
            }
        }
    }
    const scc_allow_seed = clean_monotone and !pre2.has_profile;
    const min_dirty_anc = try scratch.alloc(u32, changes.len);
    const anc_worklist = try scratch.alloc(u32, changes.len + 1);
    const in_anc_wl = try scratch.alloc(bool, changes.len);
    const effects_scc_seed = try scratch.alloc(bool, changes.len);

    // Computes for every node `u` in `Cone(Dirty)` the smallest effective Cold-Build-2 discovery root
    // among all `Dirty` nodes (including `Clean` ancestors of active barriers) that reach `u` via direct calls.
    const MinDirtyAnc = struct {
        fn compute(
            funcs: []const Function,
            cone: []const bool,
            dirty: []const bool,
            bkind: []const u8,
            min_b_anc: u32,
            out: []u32,
            wl: []u32,
            in_wl: []bool,
        ) void {
            const lim = funcs.len;
            const cap = wl.len;
            @memset(out[0..lim], NONE);
            @memset(in_wl[0..lim], false);
            var head: usize = 0;
            var tail: usize = 0;
            for (0..lim) |i| {
                if (!cone[i] or !dirty[i]) continue;
                var eff_id: u32 = @intCast(i);
                if (i < bkind.len and bkind[i] == 2 and min_b_anc < eff_id) eff_id = min_b_anc;
                out[i] = eff_id;
                wl[tail] = @intCast(i);
                tail += 1;
                in_wl[i] = true;
            }
            while (head != tail) {
                const u = wl[head];
                head = (head + 1) % cap;
                in_wl[u] = false;
                const val = out[u];
                const f = &funcs[u];
                if (f.absent() or f.machine != null) continue;
                var edges = ssa.remap.Edges{ .ops = f.insts.items(.op) };
                while (edges.next(false)) |site| {
                    const v = f.insts.items(.aux)[site];
                    if (v >= lim or !cone[v] or val >= out[v]) continue;
                    out[v] = val;
                    if (!in_wl[v]) {
                        wl[tail] = v;
                        tail = (tail + 1) % cap;
                        in_wl[v] = true;
                    }
                }
            }
        }
    };

    // Never open the per-round `opt-1` pack during speculative cross-round replay.
    const runs = passes.runs;

    var t2_rank_fsr: u32 = NONE;
    if (matched.cone_count != 0) {
        var round: usize = 0;
        while (true) : (round += 1) {
            const funcs = module.functions.items;
            const modified = changes[0..funcs.len];
            const round_u16: u16 = @intCast(@min(round, math.maxInt(u16)));
            if (s1.effects_scc_entries.len != 0) {
                @memset(effects_scc_seed[0..funcs.len], false);
                while (eff_scc_cursor < s1.effects_scc_entries.len and
                    s1.effects_scc_entries[eff_scc_cursor].round < round_u16)
                {
                    eff_scc_cursor += 1;
                }
                var any_eff_seed = false;
                if (eff_scc_cursor < s1.effects_scc_entries.len and
                    s1.effects_scc_entries[eff_scc_cursor].round == round_u16)
                {
                    MinDirtyAnc.compute(
                        funcs,
                        cone_mask,
                        dirty_mask,
                        matched.barrier_kind,
                        matched.min_barrier_anc,
                        min_dirty_anc,
                        anc_worklist,
                        in_anc_wl,
                    );
                    while (eff_scc_cursor < s1.effects_scc_entries.len and
                        s1.effects_scc_entries[eff_scc_cursor].round == round_u16) : (eff_scc_cursor += 1)
                    {
                        const se = s1.effects_scc_entries[eff_scc_cursor];
                        const e2 = if (se.entry < pre_maps.fn_map.len) pre_maps.fn_map[se.entry] else NONE;
                        if (e2 == NONE or e2 >= funcs.len or !cone_mask[e2] or dirty_mask[e2]) continue;
                        const r2 = if (se.root < pre_maps.fn_map.len) pre_maps.fn_map[se.root] else NONE;
                        const root_outside = r2 != NONE and r2 < funcs.len and !cone_mask[r2];
                        if (root_outside) {
                            if (clean_monotone and min_dirty_anc[e2] > r2) {
                                effects_scc_seed[e2] = true;
                                any_eff_seed = true;
                            } else {
                                logTimes("fallback (effects scc entry unproved round={} e2={} r2={} mono={} mda={})", .{
                                    round,
                                    e2,
                                    r2,
                                    clean_monotone,
                                    min_dirty_anc[e2],
                                });
                                rollback.apply(module);
                                return .fallback;
                            }
                        } else if (!clean_monotone) {
                            logTimes("fallback (effects scc non-monotone round={} e2={})", .{ round, e2 });
                            rollback.apply(module);
                            return .fallback;
                        }
                    }
                }
                effects_cache.replay_scc_seed = if (any_eff_seed) effects_scc_seed[0..funcs.len] else &.{};
            } else {
                effects_cache.replay_scc_seed = &.{};
            }
            {
                defer effects_cache.replay_scc_seed = &.{};
                _ = try each_fn(.release, allocator, module, modified, team, .{
                    .kept = null,
                    .stage = .{ .round = round },
                    .layout = opts.hot_cold_layout,
                    .borrowed = round == 0,
                    .last = false,
                    .vectors = opts.vectors,
                    .effects_cache = effects_cache,
                    .effects_dirty = effects_dirty,
                    .effects_restrict = cone_mask[0..funcs.len],
                });
            }
            if (matched.barrier_count != 0) {
                for (0..@min(funcs.len, n_pre_2)) |id2| {
                    if (matched.barrier_kind[id2] != 2) continue;
                    const id1 = matched.barrier_2_to_1[id2];
                    const got_eff: ssa.Attributes = if (id2 < effects_cache.facts.items.len)
                        effects_cache.facts.items[id2]
                    else
                        .{};
                    if (!meta.eql(got_eff, s1.pre_fns[id1].r0_effects)) {
                        logTimes("fallback (barrier r0_effects changed round={} id2={} name={s})", .{
                            round,
                            id2,
                            funcs[id2].name,
                        });
                        rollback.apply(module);
                        return .fallback;
                    }
                }
            }
            const peval_mod = try scratch.alloc(bool, funcs.len);
            @memcpy(peval_mod, modified);
            peval_hook.round = @intCast(@min(round, math.maxInt(u16)));
            peval_hook.in_cone = cone_mask[0..funcs.len];
            const peval_hits = if (runs(.evaluation))
                try peval.runModuleTracked(allocator, module, peval_mod, team, &peval_hook)
            else
                0;
            if (peval_hook.aborted) {
                logTimes("fallback (peval_hook aborted round={} reason={s} caller={} callee={})", .{
                    round,
                    @tagName(peval_hook.abort_reason),
                    peval_hook.abort_caller,
                    peval_hook.abort_callee,
                });
                rollback.apply(module);
                return .fallback;
            }
            if (peval_hits != 0) {
                for (modified, peval_mod, 0..) |*m, p, i| {
                    m.* = m.* or p;
                    if (p) effects_dirty[i] = true;
                }
            }
            if (work) |*w| {
                try w.refreshRestricted(funcs, modified, cone_mask[0..funcs.len]);
                // Preserve Build-1 caller reactivations triggered by modified `Clean_outside` callees.
                if (prune_clean_edges and round < 32) {
                    const round_bit: u32 = @as(u32, 1) << @intCast(round);
                    for (0..@min(funcs.len, n_pre_2)) |id2| {
                        if (cone_mask[id2] and !dirty_mask[id2] and !w.active[id2]) {
                            const id1 = matched.match_2_to_1[id2];
                            if (id1 != NONE and (s1.pre_fns[id1].active_rounds & round_bit) != 0) {
                                w.active[id2] = true;
                            }
                        }
                    }
                }
            } else {
                work = try Work.init(scratch, changes.len);
                @memset(work.?.active, false);
                @memcpy(work.?.active[0..funcs.len], cone_mask[0..funcs.len]);
                @memset(work.?.graphs, .{ .refused = .never });
            }
            const use_info = try computeExtUsesForRound(
                scratch,
                s1,
                pre_maps.fn_map[0..n_with_clones],
                cone_mask,
                funcs.len,
                @intCast(@min(round, math.maxInt(u16))),
                running_clean_cnt,
                running_tot_cnt,
                &delta_cursor,
            );
            inline_hook.round = @intCast(@min(round, math.maxInt(u16)));
            inline_hook.ext_uses = use_info.ext_uses;
            inline_hook.b1_was_sole = use_info.b1_was_sole;
            inline_hook.in_cone = cone_mask[0..funcs.len];
            inline_hook.is_dirty = dirty_mask[0..funcs.len];
            round_scc_cands.clearRetainingCapacity();
            while (scc_cursor < s1.scc_entries.len and s1.scc_entries[scc_cursor].round < inline_hook.round) {
                scc_cursor += 1;
            }
            while (scc_cursor < s1.scc_entries.len and
                s1.scc_entries[scc_cursor].round == inline_hook.round) : (scc_cursor += 1)
            {
                const se = s1.scc_entries[scc_cursor];
                const e2 = if (se.entry < pre_maps.fn_map.len) pre_maps.fn_map[se.entry] else NONE;
                const r2 = if (se.root < pre_maps.fn_map.len) pre_maps.fn_map[se.root] else NONE;
                if (e2 != NONE and e2 < funcs.len and cone_mask[e2] and !dirty_mask[e2]) {
                    try round_scc_cands.append(scratch, .{ .round = se.round, .entry = e2, .root = r2 });
                }
            }
            inline_hook.replay_scc_candidates = round_scc_cands.items;
            inline_hook.replay_scc_monotone = clean_monotone;
            inline_hook.replay_scc_allow_seed = scc_allow_seed;
            inline_hook.replay_min_barrier_anc = matched.min_barrier_anc;

            const pre_sub_clean = s1.budget_refused and
                !tail_budget_mode and
                work != null and
                round > 0 and
                round >= s1.first_sensitive_round;
            const rem_before_round: usize = if (work) |w|
                w.program_remaining orelse @intCast(inline_hook.replay_budget_m2)
            else
                @intCast(inline_hook.replay_budget_m2);
            inline_hook.replay_round_start_budget = rem_before_round;
            inline_hook.replay_dirty_after_clean_spenders = &.{};
            inline_hook.replay_b1_dirty_tail_growth = &.{};
            inline_hook.replay_dirty_before_tight = &.{};
            if (pre_sub_clean) {
                if (round == s1.first_sensitive_round and
                    rem_before_round != 0 and
                    !pre2.has_profile and
                    s1.tight_start_fn < s1.n_pre and
                    matched.match_1_to_2[s1.tight_start_fn] != NONE)
                {
                    // Exact combined postorder DFS: `Clean` is downward-closed (zero edges to `Dirty`),
                    // so `post_rank[d] < post_rank[T2]` for `d in Dirty` depends only on `Cone(Dirty)`'s
                    // exact ordered edges (`work.edges`) and `Clean_outside`'s unordered edge set (`s1.edge_deltas`).
                    var has_dirty_devirt = false;
                    for (0..funcs.len) |fi| {
                        if (!dirty_mask[fi]) continue;
                        const df = &funcs[fi];
                        for (df.insts.items(.op), df.insts.items(.aux)) |op, aux| {
                            if (op == .load32 and aux != NONE) {
                                has_dirty_devirt = true;
                                break;
                            }
                        }
                        if (has_dirty_devirt) break;
                    }
                    if (!has_dirty_devirt) {
                        const t2 = matched.match_1_to_2[s1.tight_start_fn];
                        var active1_fsr: AutoHashMapUnmanaged(u64, void) = .empty;
                        for (s1.edge_deltas) |d| {
                            if (d.round > s1.first_sensitive_round) break;
                            if (d.caller >= n_with_clones or d.callee >= n_with_clones) continue;
                            const k: u64 = (@as(u64, d.caller) << 32) | d.callee;
                            if (d.new_cnt != 0) {
                                try active1_fsr.put(scratch, k, {});
                            } else {
                                _ = active1_fsr.remove(k);
                            }
                        }
                        const co_cnt = try scratch.alloc(u32, funcs.len);
                        @memset(co_cnt, 0);
                        var it_co1 = active1_fsr.keyIterator();
                        while (it_co1.next()) |kp| {
                            const c1: u32 = @intCast(kp.* >> 32);
                            const tg1: u32 = @truncate(kp.*);
                            const c2 = pre_maps.fn_map[c1];
                            const tg2 = pre_maps.fn_map[tg1];
                            if (c2 == NONE or tg2 == NONE or c2 >= funcs.len or tg2 >= funcs.len) continue;
                            if (cone_mask[c2]) continue;
                            co_cnt[c2] += 1;
                        }
                        const co_off = try scratch.alloc(u32, funcs.len + 1);
                        var co_tot: u32 = 0;
                        for (co_cnt, 0..) |c, i| {
                            co_off[i] = co_tot;
                            co_tot += c;
                        }
                        co_off[funcs.len] = co_tot;
                        const co_data = try scratch.alloc(u32, co_tot);
                        const co_cur = try scratch.dupe(u32, co_off[0..funcs.len]);
                        var it_co2 = active1_fsr.keyIterator();
                        while (it_co2.next()) |kp| {
                            const c1: u32 = @intCast(kp.* >> 32);
                            const tg1: u32 = @truncate(kp.*);
                            const c2 = pre_maps.fn_map[c1];
                            const tg2 = pre_maps.fn_map[tg1];
                            if (c2 == NONE or tg2 == NONE or c2 >= funcs.len or tg2 >= funcs.len) continue;
                            if (cone_mask[c2]) continue;
                            co_data[co_cur[c2]] = tg2;
                            co_cur[c2] += 1;
                        }
                        const post_rank = try scratch.alloc(u32, funcs.len);
                        @memset(post_rank, NONE);
                        const seen_dfs = try Bitset.init(scratch, funcs.len);
                        const Frame = struct { id: u32, pos: usize = 0 };
                        const stk = try scratch.alloc(Frame, funcs.len);
                        var cur_rank: u32 = 0;
                        for (0..funcs.len) |root| {
                            if (seen_dfs.get(root)) continue;
                            seen_dfs.set(root);
                            stk[0] = .{ .id = @intCast(root) };
                            var depth: usize = 1;
                            while (depth != 0) {
                                const top = &stk[depth - 1];
                                var pushed = false;
                                if (cone_mask[top.id]) {
                                    const list = work.?.edges[top.id].items;
                                    while (top.pos < list.len) {
                                        const edge = list[top.pos];
                                        top.pos += 1;
                                        if (edge.kind == .fn_ptr or edge.target >= funcs.len) continue;
                                        if (!seen_dfs.get(edge.target)) {
                                            seen_dfs.set(edge.target);
                                            stk[depth] = .{ .id = edge.target };
                                            depth += 1;
                                            pushed = true;
                                            break;
                                        }
                                    }
                                } else {
                                    const list = co_data[co_off[top.id]..co_off[top.id + 1]];
                                    while (top.pos < list.len) {
                                        const tgt = list[top.pos];
                                        top.pos += 1;
                                        if (!seen_dfs.get(tgt)) {
                                            seen_dfs.set(tgt);
                                            stk[depth] = .{ .id = tgt };
                                            depth += 1;
                                            pushed = true;
                                            break;
                                        }
                                    }
                                }
                                if (!pushed) {
                                    post_rank[top.id] = cur_rank;
                                    cur_rank += 1;
                                    depth -= 1;
                                }
                            }
                        }
                        t2_rank_fsr = post_rank[t2];
                        const bt_mask = try scratch.alloc(bool, funcs.len);
                        for (0..funcs.len) |fi| {
                            bt_mask[fi] = dirty_mask[fi] and post_rank[fi] < t2_rank_fsr;
                        }
                        inline_hook.replay_dirty_before_tight = bt_mask;
                    }
                }
                if (rem_before_round != 0 and !pre2.has_profile) {
                    const b1_dirty_g = try scratch.alloc(u32, funcs.len);
                    @memset(b1_dirty_g, 0);
                    for (s1.round_growth) |rg| {
                        if (rg.round == round and rg.fn_id < dirty_own_root.len and dirty_own_root[rg.fn_id]) {
                            b1_dirty_g[rg.fn_id] +|= rg.growth;
                        }
                    }
                    inline_hook.replay_b1_dirty_tail_growth = b1_dirty_g;
                }
                const clone_spent_r = round < clean_clone_spent.len and clean_clone_spent[round];
                const has_spender_r = round < has_clean_spender.len and has_clean_spender[round];
                const max_spender_r: u32 = if (has_spender_r) max_clean_spender[round] else 0;
                if (rem_before_round != 0 and !pre2.has_profile and !clone_spent_r) {
                    const after_mask = try scratch.alloc(bool, funcs.len);
                    for (0..funcs.len) |fi| after_mask[fi] = dirty_mask[fi];
                    if (has_spender_r) {
                        const seen_bfs = try Bitset.init(scratch, funcs.len);
                        var bfs_q: ArrayListUnmanaged(u32) = .empty;
                        for (0..@min(funcs.len, @as(usize, max_spender_r) + 1)) |fi| {
                            if (cone_mask[fi]) {
                                seen_bfs.set(fi);
                                after_mask[fi] = false;
                                try bfs_q.append(scratch, @intCast(fi));
                            }
                        }
                        var bh: usize = 0;
                        while (bh < bfs_q.items.len) : (bh += 1) {
                            const cur = bfs_q.items[bh];
                            for (work.?.edges[cur].items) |edge| {
                                if (edge.kind == .fn_ptr or edge.target >= funcs.len) continue;
                                if (!seen_bfs.get(edge.target)) {
                                    seen_bfs.set(edge.target);
                                    after_mask[edge.target] = false;
                                    try bfs_q.append(scratch, edge.target);
                                }
                            }
                            if (cur < pre2.pre_fns.len and dirty_mask[cur]) {
                                const pf = pre2.pre_fns[cur];
                                for (pre2.ref_fns[pf.ref_fns_start..][0..pf.ref_fns_len]) |tgt| {
                                    if (tgt < funcs.len and !seen_bfs.get(tgt)) {
                                        seen_bfs.set(tgt);
                                        after_mask[tgt] = false;
                                        try bfs_q.append(scratch, tgt);
                                    }
                                }
                            }
                        }
                    }
                    inline_hook.replay_dirty_after_clean_spenders = after_mask;
                }
                const cg: u64 = if (round < clean_growth_m1.len) clean_growth_m1[round] else 0;
                if (cg > rem_before_round) {
                    budget_underflow = true;
                    work.?.program_remaining = 0;
                } else {
                    work.?.program_remaining = rem_before_round - @as(usize, @intCast(cg));
                }
            }

            const inlined = if (runs(.inlining))
                try inliner.inlineActiveTracked(
                    allocator,
                    module,
                    choices.limits.leaf,
                    modified,
                    round == 0,
                    team,
                    &work.?,
                    &inline_hook,
                )
            else
                0;
            if (inline_hook.aborted) {
                if (inline_hook.abort_reason == 2 and inline_hook.missing_cone_targets.items.len != 0) {
                    try missing_out.appendSlice(scratch, inline_hook.missing_cone_targets.items);
                    rollback.apply(module);
                    effects_cache.initialized = false;
                    return .retry_cone;
                }
                logTimes("fallback (inline_hook aborted round={} reason={} id={} target={} name={s})", .{
                    round,
                    inline_hook.abort_reason,
                    inline_hook.abort_id,
                    inline_hook.abort_target,
                    if (inline_hook.abort_id < module.functions.items.len)
                        module.functions.items[inline_hook.abort_id].name
                    else
                        "",
                });
                rollback.apply(module);
                return .fallback;
            }
            if (s1.budget_refused and work != null and !pre_sub_clean) {
                const already_applied = tail_budget_mode and
                    round == s1.first_sensitive_round and
                    inline_hook.replay_fsr_applied;
                if (!already_applied) {
                    const cg: u64 = if (round < clean_growth_m1.len) clean_growth_m1[round] else 0;
                    const rem: usize = work.?.program_remaining orelse @intCast(inline_hook.replay_budget_m2);
                    if (cg > rem) {
                        budget_underflow = true;
                        work.?.program_remaining = 0;
                    } else {
                        work.?.program_remaining = rem - @as(usize, @intCast(cg));
                    }
                }
            }
            for (modified, 0..) |m, i| {
                if (m) effects_dirty[i] = true;
            }
            if (peval_hits != 0) {
                for (modified[0..peval_mod.len], peval_mod) |*m, p| m.* = m.* or p;
            }
            // Append `S1`'s `clone_count` specialized slots after round 0 so `Clean_inside` callers can optimize them.
            var any_materialized = false;
            if (round == 0 and s1.clone_count != 0) {
                try module.functions.ensureUnusedCapacity(allocator, s1.clone_count);
                for (0..s1.clone_count) |j| {
                    if (inline_hook.materialized_clones[j]) |clone_fn| {
                        const cid = try module.addFunction(allocator, clone_fn);
                        cone_mask[cid] = true;
                        changes[cid] = true;
                        effects_dirty[cid] = true;
                        any_materialized = true;
                    } else {
                        _ = try module.addFunction(allocator, .{ .name = "" });
                    }
                }
            }
            const pending_reactivation = prune_clean_edges and
                round + 1 < 32 and
                (clean_inside_active_union >> @intCast(round + 1)) != 0;
            if (peval_hits == 0 and inlined == 0 and !any_materialized and !pending_reactivation) break;
        }
    } else if (s1.clone_count != 0) {
        if (!try inliner.verifyReplaySpecOrder(
            scratch,
            module.functions.items,
            pre2.has_profile,
            null,
            &inline_hook,
        )) {
            logTimes("fallback (spec order cone=0)", .{});
            rollback.apply(module);
            return .fallback;
        }
        try module.functions.ensureUnusedCapacity(allocator, s1.clone_count);
        for (0..s1.clone_count) |_| _ = try module.addFunction(allocator, .{ .name = "" });
    }

    // Verify any remaining Build-1 rounds after `Cone(Dirty)` converged did not leave a `Clean_outside`
    // sole caller whose `uses == 1` status differs from Build 1 because `Cone(Dirty)` still calls `c2`.
    if (delta_cursor < s1.edge_deltas.len) {
        const final_cone_uses = try scratch.alloc(u32, module.functions.items.len);
        @memset(final_cone_uses, 0);
        for (0..module.functions.items.len) |cid| {
            if (!cone_mask[cid]) continue;
            const f = &module.functions.items[cid];
            if (f.absent() or f.machine != null) continue;
            var edges = ssa.remap.Edges{ .ops = f.insts.items(.op) };
            while (edges.next(true)) |site| {
                const target = f.insts.items(.aux)[site];
                if (target < final_cone_uses.len) final_cone_uses[target] +|= 1;
            }
        }
        while (delta_cursor < s1.edge_deltas.len) {
            const cur_round = s1.edge_deltas[delta_cursor].round;
            const use_info = try computeExtUsesForRound(
                scratch,
                s1,
                pre_maps.fn_map[0..n_with_clones],
                cone_mask,
                module.functions.items.len,
                cur_round,
                running_clean_cnt,
                running_tot_cnt,
                &delta_cursor,
            );
            for (0..module.functions.items.len) |c2| {
                if (use_info.ext_uses[c2] == 1 and ((final_cone_uses[c2] + 1) == 1) != use_info.b1_was_sole[c2]) {
                    logTimes("fallback (post-loop sole-caller flip c2={} round={})", .{ c2, cur_round });
                    rollback.apply(module);
                    return .fallback;
                }
            }
        }
    }

    // Verify global program budget soundness (either no budget refusal, tail-budget proof, or zero-drift exact proof).
    const max_single = @max(s1.max_site_growth, inline_hook.max_site_growth);
    const budget_ok: bool = if (!s1.budget_refused)
        (!inline_hook.budget_refused and
            inline_hook.replay_budget_m2 >= s1.total_growth_spent +| inline_hook.total_growth_spent +| max_single)
    else if (budget_underflow)
        false
    else if (tail_budget_mode) blk: {
        if (clean_tight_growth or
            inline_hook.replay_refused_pre or
            inline_hook.replay_nonsens_in_tail or
            inline_hook.replay_fsr_underflow or
            (fsr_clean_growth != 0 and !inline_hook.replay_fsr_applied) or
            s1.first_sensitive_round == 0)
        {
            break :blk false;
        }
        const init_up = inline_hook.replay_budget_m2 -| s1.round0_budget;
        const init_down = s1.round0_budget -| inline_hook.replay_budget_m2;
        var cum_m1: u64 = 0;
        var cum_m2: u64 = 0;
        var ok = true;
        const fsr: usize = @min(
            s1.first_sensitive_round,
            @max(cone_growth_m1.len, inline_hook.replay_round_growth.items.len),
        );
        for (0..fsr) |r| {
            const m1_r: u64 = if (r < cone_growth_m1.len) cone_growth_m1[r] else 0;
            const m2_r: u64 = if (r < inline_hook.replay_round_growth.items.len)
                inline_hook.replay_round_growth.items[r]
            else
                0;
            const d1_r: u64 = if (r < dirty_growth_m1.len) dirty_growth_m1[r] else 0;
            const d2_r: u64 = if (r < inline_hook.replay_dirty_round_growth.items.len)
                inline_hook.replay_dirty_round_growth.items[r]
            else
                0;
            // If `Clean_inside` spent identical growth in round `r`, only `Dirty` can drift within round `r`.
            const same_ci = (m1_r -| d1_r) == (m2_r -| d2_r);
            const in_r1 = if (same_ci) d1_r else m1_r;
            const in_r2 = if (same_ci) d2_r else m2_r;
            const up_r = (init_up +| cum_m1 +| in_r1) -| (init_down +| cum_m2);
            const down_r = (init_down +| cum_m2 +| in_r2) -| (init_up +| cum_m1);
            const r_slot: usize = @min(r, s1.round_min_headroom.len - 1);
            const hr_b1 = s1.round_min_headroom[r_slot];
            const hr_b2 = inline_hook.replay_round_min_headroom[r_slot];
            if (down_r > hr_b1 or up_r >= s1.min_safe_shortfall or down_r > hr_b2) {
                ok = false;
                break;
            }
            cum_m1 +|= m1_r;
            cum_m2 +|= m2_r;
        }
        const final_up = (init_up +| cum_m1) -| (init_down +| cum_m2);
        const final_down = (init_down +| cum_m2) -| (init_up +| cum_m1);
        const fsr_slot: usize = @min(s1.first_sensitive_round, s1.round_min_headroom.len - 1);
        if (final_down > s1.round_min_headroom[fsr_slot] or
            final_up >= s1.min_safe_shortfall or
            final_down > inline_hook.replay_min_headroom_pre)
        {
            ok = false;
        }
        break :blk ok;
    } else blk: {
        // Zero-drift exact proof (handles 0-edit and same-budget edits even when budget ran out early).
        if (inline_hook.replay_budget_m2 != s1.round0_budget) break :blk false;
        if (inline_hook.replay_refused_pre or
            inline_hook.replay_dirty_refused_tail or
            inline_hook.replay_dirty_spent_unsafe_tail)
        {
            break :blk false;
        }
        if (b1_before_tight_dirty_growth != inline_hook.replay_dirty_before_tight_growth or
            b1_before_tight_dirty_growth > s1.min_safe_headroom or
            b1_before_tight_dirty_growth >= s1.min_safe_shortfall)
        {
            logTimes("budget2B bt fail b1_bt={} m2_bt={} min_hr={} t2_rank={}", .{
                b1_before_tight_dirty_growth,
                inline_hook.replay_dirty_before_tight_growth,
                s1.min_safe_headroom,
                t2_rank_fsr,
            });
            break :blk false;
        }
        const r_lim: usize = @max(cone_growth_m1.len, inline_hook.replay_round_growth.items.len);
        var ok = true;
        for (0..r_lim) |r| {
            const m1_r: u64 = if (r < cone_growth_m1.len) cone_growth_m1[r] else 0;
            const m2_r: u64 = if (r < inline_hook.replay_round_growth.items.len)
                inline_hook.replay_round_growth.items[r]
            else
                0;
            const d1_r: u64 = if (r < dirty_growth_m1.len) dirty_growth_m1[r] else 0;
            const d2_r: u64 = if (r < inline_hook.replay_dirty_round_growth.items.len)
                inline_hook.replay_dirty_round_growth.items[r]
            else
                0;
            if (r < s1.first_sensitive_round) {
                const drift = if ((m1_r -| d1_r) == (m2_r -| d2_r)) @max(d1_r, d2_r) else @max(m1_r, m2_r);
                const r_slot: usize = @min(r, s1.round_min_headroom.len - 1);
                if (m1_r != m2_r or
                    drift > s1.round_min_headroom[r_slot] or
                    drift >= s1.min_safe_shortfall or
                    drift > inline_hook.replay_round_min_headroom[r_slot])
                {
                    logTimes("budget2B fail r={} m1={} m2={} d1={} d2={} hr1={} hr2={}", .{
                        r,
                        m1_r,
                        m2_r,
                        d1_r,
                        d2_r,
                        s1.round_min_headroom[r_slot],
                        inline_hook.replay_round_min_headroom[r_slot],
                    });
                    ok = false;
                    break;
                }
            } else {
                const b1_unsafe = r < dirty_m1_before_clean.len and dirty_m1_before_clean[r];
                var own_root_match = true;
                if (d1_r != 0) {
                    for (s1.round_growth) |rg| {
                        if (rg.round != r or rg.growth == 0) continue;
                        if (r == s1.first_sensitive_round and !rg.tight) continue;
                        if (rg.fn_id < dirty_own_root.len and dirty_own_root[rg.fn_id]) {
                            var m2_g: u32 = 0;
                            for (inline_hook.replay_dirty_tail_spends.items) |sp| {
                                if (sp.round == r and sp.fn_id == rg.fn_id) m2_g +|= sp.growth;
                            }
                            if (m2_g != rg.growth) {
                                own_root_match = false;
                                break;
                            }
                        }
                    }
                }
                if (m1_r != m2_r or d1_r != d2_r or b1_unsafe or !own_root_match) {
                    logTimes("budget2B tail fail r={} m1={} m2={} d1={} d2={} b1_unsafe={} orm={}", .{
                        r,
                        m1_r,
                        m2_r,
                        d1_r,
                        d2_r,
                        b1_unsafe,
                        own_root_match,
                    });
                    ok = false;
                    break;
                }
            }
        }
        break :blk ok;
    };
    if (!budget_ok) {
        logTimes(
            "fallback (budget check tail_mode={} r0_m1={} r0_m2={} underflow={} ref_pre={} dref_tail={} dref_r={} dref_id={} dspent={} dspent_r={} dspent_id={} dspent_g={} t2_rank={})",
            .{
                tail_budget_mode,
                s1.round0_budget,
                inline_hook.replay_budget_m2,
                budget_underflow,
                inline_hook.replay_refused_pre,
                inline_hook.replay_dirty_refused_tail,
                inline_hook.replay_dirty_refused_round,
                inline_hook.replay_dirty_refused_id,
                inline_hook.replay_dirty_spent_unsafe_tail,
                inline_hook.replay_dirty_spent_round,
                inline_hook.replay_dirty_spent_id,
                inline_hook.replay_dirty_spent_growth,
                t2_rank_fsr,
            },
        );
        rollback.apply(module);
        return .fallback;
    }

    // Verify no function in `Cone(Dirty)` materialized a direct `.call` to an outside function needing `Cone`.
    for (0..module.functions.items.len) |id2| {
        if (!cone_mask[id2]) continue;
        const f = &module.functions.items[id2];
        if (f.absent() or f.machine != null) continue;
        const caller_is_clean = id2 < n_pre_2 and !dirty_mask[id2];
        for (f.insts.items(.op), f.insts.items(.aux)) |op, aux| {
            if (op == .call and aux < outside_needs_cone.len and !cone_mask[aux]) {
                const need = if (caller_is_clean) outside_must_follow[aux] else outside_needs_cone[aux];
                if (!need) continue;
                var dup = false;
                for (missing_out.items) |prev| {
                    if (prev == aux) {
                        dup = true;
                        break;
                    }
                }
                if (!dup) try missing_out.append(scratch, aux);
            }
        }
    }
    if (missing_out.items.len != 0) {
        rollback.apply(module);
        effects_cache.initialized = false;
        return .retry_cone;
    }
    timer.lap("cross_round phase1");

    // Clear devirt tags copy-on-write so `rollback` stays intact if `clean_inside` self-check fails.
    try ssa.Devirt.clearTagsCow(allocator, module, null);

    const pieces = try collectGlobalPieces(scratch, module);

    // Self-check: every `Clean_inside` function (and materialized clone) that survived in `S1`
    // must match `S1`'s exact post-`reach_mid` IR.
    var check_arena = heap.ArenaAllocator.init(heap.smp_allocator);
    defer check_arena.deinit();
    for (0..module.functions.items.len) |id2| {
        if (!cone_mask[id2] or dirty_mask[id2]) continue;
        if (module.functions.items[id2].machine != null) continue;
        const id1: u32 = if (id2 < n_pre_2)
            matched.match_2_to_1[id2]
        else if (id2 < n_pre_2 + s1.clone_count)
            s1.n_pre + @as(u32, @intCast(id2 - n_pre_2))
        else
            NONE;
        if (id1 == NONE) continue;
        const sv_idx = surv_by_id[id1] orelse continue;
        const sv = s1.surviving[sv_idx];
        const mid_bytes = if (sv.mid_bytes.len != 0) sv.mid_bytes else sv.final_bytes;
        _ = check_arena.reset(.{ .retain_with_limit = @import("../../fast/arena.zig").scratch_kept });
        const expected = (try pre_maps.restoreFunc(
            check_arena.allocator(),
            check_arena.allocator(),
            module,
            pieces,
            mid_bytes,
            module.functions.items[id2].name,
            sv.mid_rodata_overlap,
            sv.mid_global_overlap,
        )) orelse {
            logTimes("fallback (clean_inside restore id2={})", .{id2});
            rollback.apply(module);
            return .fallback;
        };
        if (!sameFunction(&module.functions.items[id2], &expected)) {
            logTimes("fallback (clean_inside diff id2={} name={s})", .{ id2, module.functions.items[id2].name });
            rollback.apply(module);
            return .fallback;
        }
    }

    // Restore surviving `Clean_outside` functions (and non-cone clones) at their post-`reach_mid` state.
    var restored_phase1: usize = 0;
    for (0..s1.n_pre + s1.clone_count) |id1| {
        const id2 = pre_maps.fn_map[id1];
        if (id2 == NONE or id2 >= module.functions.items.len or cone_mask[id2]) continue;
        if (module.functions.items[id2].machine != null) continue;
        if (surv_by_id[id1]) |sv_idx| {
            const sv = s1.surviving[sv_idx];
            const mid_bytes = if (sv.mid_bytes.len != 0) sv.mid_bytes else sv.final_bytes;
            const restored = (try pre_maps.restoreFunc(
                allocator,
                scratch,
                module,
                pieces,
                mid_bytes,
                module.functions.items[id2].name,
                sv.mid_rodata_overlap,
                sv.mid_global_overlap,
            )) orelse {
                logTimes("fallback (clean_outside restore id1={} id2={})", .{ id1, id2 });
                rollback.apply(module);
                return .fallback;
            };
            module.functions.items[id2] = restored;
            restored_phase1 += 1;
        } else {
            // Dropped by `reach_mid` in Build 1; mark absent so `reach_mid` doesn't walk stale pre-inlining bodies.
            module.functions.items[id2] = .{ .name = module.functions.items[id2].name };
        }
    }

    // Run real `reach_mid` on the merged module (exact live set + unlinked vtable_entries/data_pointers).
    try reach.run(allocator, module, .functions);
    if (matched.barrier_count != 0) {
        // Verify every active barrier survived identically to Build 1 (`reach_mid` + `post_mid_effects`).
        var any_full_opaque = false;
        for (0..n_pre_2) |id2| {
            const bk = matched.barrier_kind[id2];
            if (bk == 0) continue;
            const id1 = matched.barrier_2_to_1[id2];
            const b1_surv = surv_by_id[id1] != null;
            const b2_surv = !module.functions.items[id2].absent();
            if (b1_surv != b2_surv) {
                logTimes("fallback (barrier reach_mid mismatch id2={} b1={} b2={})", .{ id2, b1_surv, b2_surv });
                rollback.apply(module);
                return .fallback;
            }
            if (bk == 2 and b2_surv) any_full_opaque = true;
        }
        if (any_full_opaque) {
            for (0..module.functions.items.len) |id2| {
                effects_dirty[id2] = id2 < dirty_mask.len and dirty_mask[id2];
            }
            const mid_eff = try effects_cache.refreshRestricted(
                module,
                effects_dirty,
                cone_mask[0..module.functions.items.len],
                team,
            );
            for (0..n_pre_2) |id2| {
                if (matched.barrier_kind[id2] != 2 or module.functions.items[id2].absent()) continue;
                const id1 = matched.barrier_2_to_1[id2];
                const sv = s1.surviving[surv_by_id[id1].?];
                if (id2 >= mid_eff.len or !meta.eql(mid_eff[id2], sv.post_mid_effects)) {
                    logTimes("fallback (barrier post_mid_effects mismatch id2={})", .{id2});
                    rollback.apply(module);
                    return .fallback;
                }
            }
        }
    }
    timer.lap("cross_round restore+reach");

    // ========================================================================
    // Tier 2: Check whether Phase 2 (`tail_cycle`, `comparisons`, `internal_abi`,
    // `PostBatch`, `short_copies`, `final_each`, `stack_coloring`) can run ONLY on `Surv_dirty`!
    // ========================================================================
    const n_mid = module.functions.items.len;
    const surv_clean = try scratch.alloc(bool, n_mid);
    const surv_dirty = try scratch.alloc(bool, n_mid);
    @memset(surv_clean, false);
    @memset(surv_dirty, false);
    var surv_clean_count: usize = 0;
    var surv_dirty_count: usize = 0;
    for (module.functions.items, 0..) |*f, id2| {
        if (f.absent()) continue;
        if (id2 < dirty_mask.len and dirty_mask[id2]) {
            surv_dirty[id2] = true;
            surv_dirty_count += 1;
        } else {
            surv_clean[id2] = true;
            surv_clean_count += 1;
        }
    }

    const orig_surv_clean = try scratch.dupe(bool, surv_clean);
    const orig_surv_dirty = try scratch.dupe(bool, surv_dirty);
    const orig_surv_clean_count = surv_clean_count;
    const orig_surv_dirty_count = surv_dirty_count;

    if (matched.barrier_count == 0 and try canRunTier2(
        scratch,
        s1,
        module,
        pre_maps.fn_map,
        surv_by_id,
        surv_clean,
        surv_dirty,
        &surv_clean_count,
        &surv_dirty_count,
    )) {
        const tier2_ok = try runTier2(
            allocator,
            scratch,
            module,
            opts,
            s1,
            pre2,
            matched.match_1_to_2,
            matched.barrier_1_to_2,
            new_tables_start,
            surv_by_id,
            surv_clean,
            surv_dirty,
            team,
            changes,
            effects_cache,
            effects_dirty,
            each_fn,
        );
        if (tier2_ok) {
            timer.lap("cross_round tier2");
            logTimes("tier2 hit dirty={} cone={} live={} restored={} surv_dirty={}", .{
                matched.dirty_count,
                matched.cone_count,
                matched.live_count,
                surv_clean_count,
                surv_dirty_count,
            });
            store.calls.report(store.context, surv_clean_count, surv_dirty_count);
            committed = true;
            return .complete;
        }
    }

    // When `canRunTier2`'s conservative ABI witness check over-promoted callers of `abi_changed` helpers,
    // or when active barriers are present, run exact `tail_cycle` + `comparisons` + `internal_abi` (~40 ms)
    // and diff each function's `FnPlan` hash against Build 1 so `PostBatch` + `final_each` + `stack_coloring`
    // still run only on `Surv_dirty`.
    if (orig_surv_dirty_count != 0) {
        var pa_clean_count = orig_surv_clean_count;
        var pa_dirty_count = orig_surv_dirty_count;
        const pa_ok = try runTier2PostAbi(
            allocator,
            scratch,
            module,
            opts,
            s1,
            pre2,
            matched.match_1_to_2,
            matched.barrier_1_to_2,
            matched.barrier_kind,
            pre_maps.fn_map,
            new_tables_start,
            surv_by_id,
            orig_surv_clean,
            orig_surv_dirty,
            &pa_clean_count,
            &pa_dirty_count,
            team,
            changes,
            effects_cache,
            effects_dirty,
            each_fn,
        );
        if (pa_ok) {
            timer.lap("cross_round tier2");
            logTimes("tier2 post-abi hit dirty={} cone={} live={} restored={} surv_dirty={}", .{
                matched.dirty_count,
                matched.cone_count,
                matched.live_count,
                pa_clean_count,
                pa_dirty_count,
            });
            store.calls.report(store.context, pa_clean_count, pa_dirty_count);
            committed = true;
            return .complete;
        }
        logTimes("tier1 post-abi hit dirty={} cone={} live={} restored_p1={} surv_dirty={}", .{
            matched.dirty_count,
            matched.cone_count,
            matched.live_count,
            restored_phase1,
            pa_dirty_count,
        });
        effects_cache.initialized = false;
        @memset(effects_dirty[0..module.functions.items.len], true);
        store.calls.report(store.context, restored_phase1, matched.dirty_count);
        committed = true;
        return .post_abi_only;
    }

    // Tier 1 succeeded, Tier 2 fell back: reset `effects_cache` so normal Phase 2 runs cleanly on all live functions.
    logTimes("tier1 hit (tier2 fallback) dirty={} cone={} live={} restored_p1={} surv_dirty={}", .{
        matched.dirty_count,
        matched.cone_count,
        matched.live_count,
        restored_phase1,
        surv_dirty_count,
    });
    effects_cache.initialized = false;
    @memset(changes[0..module.functions.items.len], false);
    @memset(effects_dirty[0..module.functions.items.len], true);
    store.calls.report(store.context, restored_phase1, matched.dirty_count);
    committed = true;
    return .phase1_only;
}

fn runTier2PostAbi(
    allocator: Allocator,
    scratch: Allocator,
    module: *Module,
    opts: driver.OptimizeOptions,
    s1: *const Snapshot,
    pre2: *const PreIndex,
    match_1_to_2: []const u32,
    barrier_1_to_2: []const u32,
    barrier_kind: []const u8,
    pre_fn_map: []const u32,
    new_tables_start: u32,
    surv_by_id: []const ?usize,
    init_clean: []const bool,
    init_dirty: []const bool,
    surv_clean_count: *usize,
    surv_dirty_count: *usize,
    team: ?*ssa.jobs.Team,
    changes: []bool,
    effects_cache: *effects.Cache,
    effects_dirty: []bool,
    each_fn: anytype,
) !bool {
    const runs = passes.runs;
    const n_mid = module.functions.items.len;

    // 1. Run exact `tail_cycle`, `comparisons`, and `internal_abi` (recording per-function `FnPlan` hashes).
    //    Never return `false` before all three finish, since callers return `.post_abi_only` on `false`.
    //    Reset `effects_cache` upfront so `internal_abi` (and any `.post_abi_only` fallback) has complete
    //    callee dependency edges across all surviving functions.
    @memset(changes, false);
    @memset(effects_dirty[0..n_mid], true);
    effects_cache.initialized = false;

    var tail_cycle_abort = false;
    if (runs(.tail_cycles)) {
        try tail_cycle.run(allocator, scratch, module, changes);
        for (changes[0..n_mid], 0..) |c, i| {
            if (c) {
                effects_dirty[i] = true;
                if (barrier_kind.len != 0 and
                    (init_clean[i] or (i < barrier_kind.len and barrier_kind[i] != 0)))
                {
                    tail_cycle_abort = true;
                }
            }
        }
        if (barrier_kind.len != 0 and !tail_cycle_abort) {
            for (0..s1.n_pre + s1.clone_count) |id1| {
                const sv_idx = surv_by_id[id1] orelse continue;
                if (!s1.surviving[sv_idx].tail_cycle_hit) continue;
                const id2 = pre_fn_map[id1];
                if (id2 != NONE and id2 < n_mid and
                    (init_clean[id2] or (id2 < barrier_kind.len and barrier_kind[id2] != 0)))
                {
                    tail_cycle_abort = true;
                    break;
                }
            }
        }
    }
    var cmp_info_2: transfers.ComparisonInfo = .{};
    var cmp_helper_2: u32 = NONE;
    if (opts.vectors and runs(.transfers)) {
        const before_cmp = module.functions.items.len;
        try transfers.comparisonsTracked(allocator, module, changes, &cmp_info_2);
        const after_cmp = module.functions.items.len;
        if (after_cmp > before_cmp) {
            cmp_helper_2 = @intCast(before_cmp);
            @memset(effects_dirty[before_cmp..after_cmp], true);
        }
        for (changes[0..after_cmp], 0..) |c, i| {
            if (c) effects_dirty[i] = true;
        }
    }
    var abi_verify: internal_abi.AbiHook = .{ .mode = .verify, .a = scratch };
    if (runs(.internal_abi)) {
        _ = try internal_abi.runWithTracked(
            allocator,
            scratch,
            module,
            changes[0..module.functions.items.len],
            effects_cache,
            effects_dirty,
            team,
            &abi_verify,
        );
    }

    // 2. Verify `tail_cycle` barrier isolation, `comparisons` helper parity, and `internal_abi` `FnPlan` hashes.
    if (tail_cycle_abort) {
        logTimes("runTier2PostAbi: tail_cycle touched clean or barrier fn", .{});
        effects_cache.initialized = false;
        return false;
    }
    if (opts.vectors and runs(.transfers) and cmp_info_2.chosen_sig != s1.cmp_info.chosen_sig) {
        logTimes("runTier2PostAbi: cmp_sig mismatch", .{});
        effects_cache.initialized = false;
        return false;
    }
    const n_final = module.functions.items.len;
    const surv_clean = try scratch.alloc(bool, n_final);
    const surv_dirty = try scratch.alloc(bool, n_final);
    @memset(surv_clean, false);
    @memset(surv_dirty, false);
    @memcpy(surv_clean[0..n_mid], init_clean);
    @memcpy(surv_dirty[0..n_mid], init_dirty);
    if (cmp_helper_2 != NONE and cmp_helper_2 < n_final) {
        surv_clean[cmp_helper_2] = true;
        surv_clean_count.* += 1;
    }
    const total_surv = surv_clean_count.* + surv_dirty_count.*;

    const rev_id1 = try scratch.alloc(u32, n_final);
    @memset(rev_id1, NONE);
    for (0..s1.n_pre + s1.clone_count) |id1| {
        const id2 = pre_fn_map[id1];
        if (id2 != NONE and id2 < n_final) rev_id1[id2] = @intCast(id1);
    }
    if (cmp_helper_2 != NONE and s1.cmp_info.helper_id != NONE and cmp_helper_2 < n_final) {
        rev_id1[cmp_helper_2] = s1.cmp_info.helper_id;
    }

    // Build reverse caller adjacency over live post-`internal_abi` functions so any function with a
    // changed `FnPlan` also promotes all of its transitive callers into `Surv_dirty`.
    const rev_counts = try scratch.alloc(u32, n_final);
    @memset(rev_counts, 0);
    for (module.functions.items) |*f| {
        if (f.absent()) continue;
        var edges = ssa.remap.Edges{ .ops = f.insts.items(.op) };
        while (edges.next(true)) |site| {
            const target = f.insts.items(.aux)[site];
            if (target < n_final) rev_counts[target] += 1;
        }
    }
    const rev_off = try scratch.alloc(u32, n_final + 1);
    var total_rev: u32 = 0;
    for (rev_counts, 0..) |c, i| {
        rev_off[i] = total_rev;
        total_rev += c;
    }
    rev_off[n_final] = total_rev;
    const rev_data = try scratch.alloc(u32, total_rev);
    const rev_cur = try scratch.dupe(u32, rev_off[0..n_final]);
    for (module.functions.items, 0..) |*f, cid| {
        if (f.absent()) continue;
        var edges = ssa.remap.Edges{ .ops = f.insts.items(.op) };
        while (edges.next(true)) |site| {
            const target = f.insts.items(.aux)[site];
            if (target < n_final) {
                rev_data[rev_cur[target]] = @intCast(cid);
                rev_cur[target] += 1;
            }
        }
    }

    var promo_q: ArrayListUnmanaged(u32) = .empty;
    for (0..n_final) |id2| {
        const is_barrier = id2 < barrier_kind.len and barrier_kind[id2] != 0;
        if (!surv_clean[id2] and !is_barrier) continue;
        const id1 = rev_id1[id2];
        const sv_idx = if (id1 != NONE and id1 < surv_by_id.len) (surv_by_id[id1] orelse null) else null;
        var changed_abi = sv_idx == null;
        if (!changed_abi and runs(.internal_abi)) {
            const got_h: u64 = if (id2 < abi_verify.plan_hashes.len) abi_verify.plan_hashes[id2] else 0;
            if (got_h != s1.surviving[sv_idx.?].abi_rec.plan_hash) changed_abi = true;
        }
        if (!changed_abi) continue;
        var qh = promo_q.items.len;
        if (surv_clean[id2]) {
            surv_clean[id2] = false;
            surv_dirty[id2] = true;
            surv_clean_count.* -= 1;
            surv_dirty_count.* += 1;
        }
        try promo_q.append(scratch, @intCast(id2));
        while (qh < promo_q.items.len) : (qh += 1) {
            const cur = promo_q.items[qh];
            for (rev_data[rev_off[cur]..rev_off[cur + 1]]) |caller| {
                if (surv_clean[caller]) {
                    surv_clean[caller] = false;
                    surv_dirty[caller] = true;
                    surv_clean_count.* -= 1;
                    surv_dirty_count.* += 1;
                    try promo_q.append(scratch, caller);
                }
            }
        }
    }
    if (total_surv > 16 and surv_dirty_count.* * 100 > total_surv * max_dirty_percent) {
        logTimes("runTier2PostAbi: promo cap dirty={} total={}", .{ surv_dirty_count.*, total_surv });
        return false;
    }

    // 3. Verify `short_copies` witness remains in `Surv_clean` if Build 1 emitted `ones_and_zeros`.
    if (s1.short_copies_masks_rel_off != NONE) {
        const w1 = s1.short_copies_witness;
        if (w1 == NONE or w1 >= pre_fn_map.len) return false;
        const w2 = if (w1 == s1.cmp_info.helper_id) cmp_helper_2 else pre_fn_map[w1];
        if (w2 == NONE or w2 >= n_final or !surv_clean[w2]) {
            logTimes("runTier2PostAbi: short_copies witness dirty w1={} w2={}", .{ w1, w2 });
            return false;
        }
    }

    // 4. Restore all remaining `Surv_clean` functions from `final_bytes` and run `PostBatch`..`stack_coloring`
    //    only on `Surv_dirty`. When full opaque barriers are active, isolate `Surv_dirty` with clones so
    //    `pre_final`/`post_final` effects mismatches roll back losslessly to `.post_abi_only`.
    const rollback_pb = try ModuleRollback.capture(scratch, module);
    const saved_changes = try scratch.dupe(bool, changes[0..n_final]);
    var committed_pb = false;
    errdefer if (!committed_pb) {
        rollback_pb.apply(module);
        @memcpy(changes[0..n_final], saved_changes);
        effects_cache.initialized = false;
    };
    var has_full_opaque = false;
    for (0..@min(n_final, barrier_kind.len)) |id2| {
        if (barrier_kind[id2] == 2 and !module.functions.items[id2].absent()) {
            has_full_opaque = true;
            break;
        }
    }
    if (has_full_opaque) {
        for (0..n_final) |id2| {
            if (surv_dirty[id2] and !module.functions.items[id2].absent()) {
                const cloned = try module.functions.items[id2].clone(allocator);
                module.functions.items[id2] = cloned;
            }
        }
    }
    var new_masks_off: u32 = NONE;
    if (s1.short_copies_masks_rel_off != NONE) {
        new_masks_off = try module.addAlignedRodata(allocator, &short_copies.ones_and_zeros, 16);
        if (s1.extern_entries.len != 0) {
            var has_memcpy = false;
            for (module.extern_syms.items) |name| {
                if (mem.eql(u8, name, "memcpy")) {
                    has_memcpy = true;
                    break;
                }
            }
            if (!has_memcpy) _ = try module.internExternSym(allocator, "memcpy");
        }
    }
    const final_maps = (try buildRebindMaps(
        scratch,
        s1,
        pre2,
        module,
        match_1_to_2,
        barrier_1_to_2,
        new_tables_start,
        new_masks_off,
        cmp_helper_2,
    )) orelse {
        logTimes("runTier2PostAbi: final_maps fail", .{});
        rollback_pb.apply(module);
        @memcpy(changes[0..n_final], saved_changes);
        effects_cache.initialized = false;
        return false;
    };
    const pieces = try collectGlobalPieces(scratch, module);
    for (0..s1.n_post) |id1| {
        const id2 = final_maps.fn_map[id1];
        if (id2 == NONE or id2 >= n_final or !surv_clean[id2]) continue;
        if (module.functions.items[id2].machine != null) continue;
        const sv_idx = surv_by_id[id1] orelse {
            rollback_pb.apply(module);
            @memcpy(changes[0..n_final], saved_changes);
            effects_cache.initialized = false;
            return false;
        };
        const sv = s1.surviving[sv_idx];
        const restored = (try final_maps.restoreFunc(
            allocator,
            scratch,
            module,
            pieces,
            sv.final_bytes,
            module.functions.items[id2].name,
            sv.final_rodata_overlap,
            sv.final_global_overlap,
        )) orelse {
            logTimes("runTier2PostAbi: restoreFunc fail id1={} id2={}", .{ id1, id2 });
            rollback_pb.apply(module);
            @memcpy(changes[0..n_final], saved_changes);
            effects_cache.initialized = false;
            return false;
        };
        module.functions.items[id2] = restored;
        changes[id2] = false;
    }

    const dirty_restrict = try scratch.alloc(bool, n_final);
    @memcpy(dirty_restrict, surv_dirty);
    const settled = try scratch.alloc(bool, n_final);
    @memset(settled, false);
    var copies: short_copies = .{ .masks = if (new_masks_off != NONE) new_masks_off else null };
    const pipeline = @import("pipeline.zig");
    const cfg = @import("cfg.zig");
    const Before = @import("honest.zig").Before;
    var local = heap.ArenaAllocator.init(heap.smp_allocator);
    defer local.deinit();

    for (0..n_final) |i| {
        if (!surv_dirty[i]) continue;
        _ = local.reset(.{ .retain_with_limit = @import("../../fast/arena.zig").scratch_kept });
        const f = &module.functions.items[i];
        const forgot = pipeline.forget(f, .words);
        const claimed: Before = .of(f);
        const trusted = runs(.proofs) and try cfg.trust(allocator, f);
        try claimed.check(f, "proofs", trusted);
        const apart: Before = .of(f);
        const gathered = runs(.gather) and try @import("gather.zig").run(allocator, f, local.allocator());
        try apart.check(f, "gather", gathered);
        const has_sc = runs(.short_copies) and short_copies.hasCandidate(module, i);
        if (forgot or trusted or gathered) effects_dirty[i] = true;
        const divides = mem.findAny(
            ssa.Op,
            f.insts.items(.op),
            &.{ .udiv, .sdiv, .urem, .fdiv, .fmul, .fadd, .mul },
        ) != null;
        if (forgot or trusted or gathered or divides or pipeline.hasBorrows(f)) changes[i] = true;
        const has_wide = opts.vectors and
            (loop_lanes.candidate(f) or
                loop_unroll.candidate(f) or
                slp.candidate(f));
        const has_diamond = runs(.diamonds) and @import("fast_math.zig").hasCheapDiamond(f);
        if (!changes[i] and !has_sc and (has_wide or has_diamond)) {
            changes[i] = true;
            settled[i] = true;
        }
        if (has_sc) {
            const called: Before = .of(f);
            const written = try copies.run(allocator, module, i, local.allocator());
            try called.check(f, "short_copies", written);
            if (written) {
                effects_dirty[i] = true;
                changes[i] = true;
                settled[i] = false;
            } else if (opts.vectors and
                !changes[i] and
                (loop_lanes.candidate(f) or
                    loop_unroll.candidate(f) or
                    slp.candidate(f)))
            {
                changes[i] = true;
                settled[i] = true;
            }
        }
    }

    const again = mem.findScalar(bool, changes[0..n_final], true) != null;
    if (again or has_full_opaque) {
        updateCleanEffects(effects_cache, s1, final_maps.fn_map, surv_by_id, surv_clean, cmp_helper_2, .pre_final);
        for (0..n_final) |id2| {
            effects_dirty[id2] = surv_dirty[id2];
        }
        if (has_full_opaque) {
            const pre_eff = try effects_cache.refreshRestricted(module, effects_dirty, dirty_restrict, team);
            for (0..@min(n_final, barrier_kind.len)) |id2| {
                if (barrier_kind[id2] != 2 or module.functions.items[id2].absent()) continue;
                const id1 = rev_id1[id2];
                const sv_idx = if (id1 != NONE and id1 < surv_by_id.len) (surv_by_id[id1] orelse null) else null;
                if (sv_idx == null or
                    id2 >= pre_eff.len or
                    !meta.eql(pre_eff[id2], s1.surviving[sv_idx.?].pre_final_effects))
                {
                    logTimes("runTier2PostAbi: barrier pre_final_effects mismatch id2={}", .{id2});
                    rollback_pb.apply(module);
                    @memcpy(changes[0..n_final], saved_changes);
                    effects_cache.initialized = false;
                    return false;
                }
            }
            for (0..n_final) |id2| effects_dirty[id2] = surv_dirty[id2];
        }
        if (again) {
            _ = try each_fn(.release, allocator, module, changes[0..n_final], team, .{
                .kept = null,
                .stage = .final,
                .settled = settled,
                .layout = opts.hot_cold_layout,
                .vectors = opts.vectors,
                .effects_cache = effects_cache,
                .effects_dirty = effects_dirty,
                .effects_restrict = dirty_restrict,
            });
        }
    }
    if (runs(.stack_coloring) or has_full_opaque) {
        updateCleanEffects(effects_cache, s1, final_maps.fn_map, surv_by_id, surv_clean, cmp_helper_2, .post_final);
        for (0..n_final) |id2| {
            effects_dirty[id2] = surv_dirty[id2];
        }
        const callees = try effects_cache.refreshRestricted(module, effects_dirty, dirty_restrict, team);
        if (has_full_opaque) {
            for (0..@min(n_final, barrier_kind.len)) |id2| {
                if (barrier_kind[id2] != 2 or module.functions.items[id2].absent()) continue;
                const id1 = rev_id1[id2];
                const sv_idx = if (id1 != NONE and id1 < surv_by_id.len) (surv_by_id[id1] orelse null) else null;
                if (sv_idx == null or
                    id2 >= callees.len or
                    !meta.eql(callees[id2], s1.surviving[sv_idx.?].post_final_effects))
                {
                    logTimes("runTier2PostAbi: barrier post_final_effects mismatch id2={}", .{id2});
                    rollback_pb.apply(module);
                    @memcpy(changes[0..n_final], saved_changes);
                    effects_cache.initialized = false;
                    return false;
                }
            }
        }
        if (runs(.stack_coloring)) {
            _ = try stack_coloring.runModuleRestricted(allocator, module, callees, opts.borrowed, dirty_restrict, team);
        }
    }
    committed_pb = true;
    return true;
}

fn canRunTier2(
    scratch: Allocator,
    s1: *const Snapshot,
    module: *const Module,
    fn_map: []const u32,
    surv_by_id: []const ?usize,
    surv_clean: []bool,
    surv_dirty: []bool,
    surv_clean_count: *usize,
    surv_dirty_count: *usize,
) !bool {
    const n_mid = module.functions.items.len;
    const runs = passes.runs;
    const total_surv = surv_clean_count.* + surv_dirty_count.*;

    // Map `id2 -> id1` for surviving `Clean` functions and promote any `Surv_clean` without an `S1` record.
    const rev_id1 = try scratch.alloc(u32, n_mid);
    @memset(rev_id1, NONE);
    for (0..s1.n_pre + s1.clone_count) |id1| {
        const id2 = fn_map[id1];
        if (id2 != NONE and id2 < n_mid) rev_id1[id2] = @intCast(id1);
    }

    // Build reverse caller adjacency over live post-`reach_mid` functions so `internal_abi` promotion
    // pulls both an affected callee and its callers into `Surv_dirty`.
    const rev_counts = try scratch.alloc(u32, n_mid);
    @memset(rev_counts, 0);
    for (module.functions.items, 0..) |*f, cid| {
        if (f.absent()) continue;
        _ = cid;
        var edges = ssa.remap.Edges{ .ops = f.insts.items(.op) };
        while (edges.next(true)) |site| {
            const target = f.insts.items(.aux)[site];
            if (target < n_mid) rev_counts[target] += 1;
        }
    }
    const rev_off = try scratch.alloc(u32, n_mid + 1);
    var total_rev: u32 = 0;
    for (rev_counts, 0..) |c, i| {
        rev_off[i] = total_rev;
        total_rev += c;
    }
    rev_off[n_mid] = total_rev;
    const rev_data = try scratch.alloc(u32, total_rev);
    const rev_cur = try scratch.dupe(u32, rev_off[0..n_mid]);
    for (module.functions.items, 0..) |*f, cid| {
        if (f.absent()) continue;
        var edges = ssa.remap.Edges{ .ops = f.insts.items(.op) };
        while (edges.next(true)) |site| {
            const target = f.insts.items(.aux)[site];
            if (target < n_mid) {
                rev_data[rev_cur[target]] = @intCast(cid);
                rev_cur[target] += 1;
            }
        }
    }

    const promoteToDirty = struct {
        fn run(
            id2: usize,
            clean: []bool,
            dirty: []bool,
            clean_cnt: *usize,
            dirty_cnt: *usize,
            r_off: []const u32,
            r_data: []const u32,
            q: *ArrayListUnmanaged(u32),
            a: Allocator,
        ) !void {
            if (!clean[id2]) return;
            var up_start = q.items.len;
            clean[id2] = false;
            dirty[id2] = true;
            clean_cnt.* -= 1;
            dirty_cnt.* += 1;
            try q.append(a, @intCast(id2));
            while (up_start < q.items.len) : (up_start += 1) {
                const cur = q.items[up_start];
                for (r_data[r_off[cur]..r_off[cur + 1]]) |caller| {
                    if (clean[caller]) {
                        clean[caller] = false;
                        dirty[caller] = true;
                        clean_cnt.* -= 1;
                        dirty_cnt.* += 1;
                        try q.append(a, caller);
                    }
                }
            }
        }
    }.run;

    var promo_q: ArrayListUnmanaged(u32) = .empty;
    // 0. Any live `Surv_clean` function without a surviving `S1` record must be promoted to `Surv_dirty`.
    for (0..n_mid) |id2| {
        if (!surv_clean[id2]) continue;
        const id1 = rev_id1[id2];
        if (id1 == NONE or surv_by_id[id1] == null) {
            try promoteToDirty(
                id2,
                surv_clean,
                surv_dirty,
                surv_clean_count,
                surv_dirty_count,
                rev_off,
                rev_data,
                &promo_q,
                scratch,
            );
        }
    }

    // 1. Fixed-point `internal_abi` soundness + bounded `Surv_dirty` promotion.
    if (runs(.internal_abi)) {
        const dirty_touches = try scratch.alloc(bool, n_mid);
        @memset(dirty_touches, false);
        for (0..n_mid) |id2| {
            if (!surv_dirty[id2]) continue;
            const f = &module.functions.items[id2];
            var edges = ssa.remap.Edges{ .ops = f.insts.items(.op) };
            while (edges.next(true)) |site| {
                const target = f.insts.items(.aux)[site];
                if (target < n_mid) dirty_touches[target] = true;
            }
        }
        var qh: usize = 0;
        for (0..max_use_fixpoint_iters) |_| {
            while (qh < promo_q.items.len) : (qh += 1) {
                const d = promo_q.items[qh];
                const f = &module.functions.items[d];
                var edges = ssa.remap.Edges{ .ops = f.insts.items(.op) };
                while (edges.next(true)) |site| {
                    const target = f.insts.items(.aux)[site];
                    if (target < n_mid) dirty_touches[target] = true;
                }
            }
            if (total_surv > 16 and surv_dirty_count.* * 100 > total_surv * max_dirty_percent) {
                logTimes("canRunTier2: promo cap dirty={} total={}", .{ surv_dirty_count.*, total_surv });
                return false;
            }
            var promoted_any = false;
            for (0..n_mid) |id2| {
                if (!surv_clean[id2]) continue;
                const id1 = rev_id1[id2];
                const sv_idx = if (id1 != NONE) (surv_by_id[id1] orelse null) else null;
                if (sv_idx == null) {
                    try promoteToDirty(
                        id2,
                        surv_clean,
                        surv_dirty,
                        surv_clean_count,
                        surv_dirty_count,
                        rev_off,
                        rev_data,
                        &promo_q,
                        scratch,
                    );
                    promoted_any = true;
                    continue;
                }
                const rec = s1.surviving[sv_idx.?].abi_rec;
                var needs_promo = !rec.blockers_complete;
                if (!needs_promo and rec.pin_witness != internal_abi.AbiHook.root_pin) {
                    if (rec.pin_witness != NONE) {
                        if (rec.pin_witness >= fn_map.len) {
                            needs_promo = true;
                        } else {
                            const pw2 = fn_map[rec.pin_witness];
                            if (pw2 == NONE or pw2 >= n_mid or !surv_clean[pw2]) needs_promo = true;
                        }
                    } else if (!rec.had_sites) {
                        if (dirty_touches[id2]) needs_promo = true;
                    } else if (rec.abi_changed and dirty_touches[id2]) {
                        needs_promo = true;
                    } else {
                        const witnesses = s1.abi_witness_pool[rec.witnesses_start..][0..rec.witnesses_len];
                        for (witnesses) |w1| {
                            if (w1 >= fn_map.len) {
                                needs_promo = true;
                                break;
                            }
                            const w2 = fn_map[w1];
                            if (w2 == NONE or w2 >= n_mid or !surv_clean[w2]) {
                                needs_promo = true;
                                break;
                            }
                        }
                    }
                }
                if (needs_promo) {
                    try promoteToDirty(
                        id2,
                        surv_clean,
                        surv_dirty,
                        surv_clean_count,
                        surv_dirty_count,
                        rev_off,
                        rev_data,
                        &promo_q,
                        scratch,
                    );
                    promoted_any = true;
                }
            }
            if (!promoted_any) break;
        } else {
            logTimes("canRunTier2: promo iters exceeded", .{});
            return false;
        }
        if (total_surv > 16 and surv_dirty_count.* * 100 > total_surv * max_dirty_percent) {
            logTimes("canRunTier2: promo cap post dirty={} total={}", .{ surv_dirty_count.*, total_surv });
            return false;
        }
    }

    // 2. Check `transfers.comparisons`: verify `Surv_dirty` does not change `chosen_sig`
    // and at least one witness (or `Surv_dirty`) still has a matching site.
    if (s1.vectors and runs(.transfers)) {
        var dirty_best: u8 = 4;
        for (0..n_mid) |id2| {
            if (!surv_dirty[id2]) continue;
            const f = &module.functions.items[id2];
            for (0..f.insts.len) |i| {
                if (transfers.comparisonSiteRank(module, f, i)) |rank| {
                    if (rank < dirty_best) dirty_best = rank;
                }
            }
        }
        if (s1.cmp_info.chosen_sig) |sig| {
            if (dirty_best < sig) {
                logTimes("canRunTier2: cmp dirty_best={} < sig={}", .{ dirty_best, sig });
                return false;
            }
            var has_site = dirty_best == sig;
            if (!has_site) {
                for (s1.cmp_info.witnesses[0..s1.cmp_info.witness_len]) |w1| {
                    if (w1 < fn_map.len) {
                        const w2 = fn_map[w1];
                        if (w2 != NONE and w2 < n_mid and surv_clean[w2]) {
                            has_site = true;
                            break;
                        }
                    }
                }
            }
            if (!has_site) {
                logTimes("canRunTier2: cmp witness lost", .{});
                return false;
            }
        } else if (dirty_best < 4) {
            logTimes("canRunTier2: cmp new site dirty_best={}", .{dirty_best});
            return false;
        }
    }

    // 3. Check `short_copies` masks witness: if Build 1 emitted `ones_and_zeros`, verify a `Surv_clean` witness stays
    //    live.
    if (s1.short_copies_masks_rel_off != NONE) {
        const w1 = s1.short_copies_witness;
        if (w1 == NONE or w1 >= fn_map.len) {
            logTimes("canRunTier2: short_copies witness bounds", .{});
            return false;
        }
        const w2 = fn_map[w1];
        if (w2 == NONE or w2 >= n_mid or !surv_clean[w2]) {
            logTimes("canRunTier2: short_copies witness dirty w1={} w2={}", .{ w1, w2 });
            return false;
        }
    }

    return true;
}

fn runTier2(
    allocator: Allocator,
    scratch: Allocator,
    module: *Module,
    opts: driver.OptimizeOptions,
    s1: *const Snapshot,
    pre2: *const PreIndex,
    match_1_to_2: []const u32,
    barrier_1_to_2: []const u32,
    new_tables_start: u32,
    surv_by_id: []const ?usize,
    surv_clean: []const bool,
    surv_dirty: []const bool,
    team: ?*ssa.jobs.Team,
    changes: []bool,
    effects_cache: *effects.Cache,
    effects_dirty: []bool,
    each_fn: anytype,
) !bool {
    const runs = passes.runs;
    const n_mid = module.functions.items.len;
    const rollback_p2 = try ModuleRollback.capture(scratch, module);

    // 1. Place `short_copies` `ones_and_zeros` mask at its exact offset if Build 1 emitted it.
    var new_masks_off: u32 = NONE;
    if (s1.short_copies_masks_rel_off != NONE) {
        new_masks_off = try module.addAlignedRodata(allocator, &short_copies.ones_and_zeros, 16);
        // Ensure `"memcpy"` exists if needed by restored functions.
        if (s1.extern_entries.len != 0) {
            var has_memcpy = false;
            for (module.extern_syms.items) |name| {
                if (mem.eql(u8, name, "memcpy")) {
                    has_memcpy = true;
                    break;
                }
            }
            if (!has_memcpy) _ = try module.internExternSym(allocator, "memcpy");
        }
    }

    // 2. Reserve `cmp_helper` slot if `S1.cmp_info.chosen_sig != null`.
    var cmp_helper_2: u32 = NONE;
    if (s1.vectors and runs(.transfers) and s1.cmp_info.chosen_sig != null) {
        cmp_helper_2 = @intCast(module.functions.items.len);
        try module.functions.ensureUnusedCapacity(allocator, 1);
        _ = try module.addFunction(allocator, .{ .name = "byte_difference" });
    }

    const final_maps = (try buildRebindMaps(
        scratch,
        s1,
        pre2,
        module,
        match_1_to_2,
        barrier_1_to_2,
        new_tables_start,
        new_masks_off,
        cmp_helper_2,
    )) orelse {
        logTimes("runTier2: final_maps fail", .{});
        rollback_p2.apply(module);
        return false;
    };

    const pieces = try collectGlobalPieces(scratch, module);

    // 3. Restore ALL `Surv_clean` functions (plus `cmp_helper` if present) directly from their final post-`rounds`
    //    bodies.
    for (0..s1.n_post) |id1| {
        const id2 = final_maps.fn_map[id1];
        if (id2 == NONE or id2 >= module.functions.items.len) continue;
        const is_cmp = cmp_helper_2 != NONE and id2 == cmp_helper_2;
        if (!is_cmp and (id2 >= surv_clean.len or !surv_clean[id2])) continue;
        if (module.functions.items[id2].machine != null) continue;
        const sv_idx = surv_by_id[id1] orelse {
            logTimes("runTier2: missing surv_by_id id1={} id2={}", .{ id1, id2 });
            rollback_p2.apply(module);
            return false;
        };
        const sv = s1.surviving[sv_idx];
        const restored = (try final_maps.restoreFunc(
            allocator,
            scratch,
            module,
            pieces,
            sv.final_bytes,
            module.functions.items[id2].name,
            sv.final_rodata_overlap,
            sv.final_global_overlap,
        )) orelse {
            logTimes("runTier2: restoreFunc fail id1={} id2={}", .{ id1, id2 });
            rollback_p2.apply(module);
            return false;
        };
        module.functions.items[id2] = restored;
    }

    // 4. Run Phase 2 ONLY on `Surv_dirty`!
    const n_final = module.functions.items.len;
    const dirty_restrict = try scratch.alloc(bool, n_final);
    @memset(dirty_restrict, false);
    @memcpy(dirty_restrict[0..n_mid], surv_dirty);

    @memset(changes[0..n_final], false);
    @memset(effects_dirty[0..n_final], false);

    // Seed `effects_cache` with Build 1's exact post-`reach_mid` `effects` for `Surv_clean` (and `cmp_helper`).
    try seedEffectsCache(effects_cache, module, s1, final_maps.fn_map, surv_by_id, surv_clean, cmp_helper_2, .post_mid);
    for (0..n_mid) |id2| {
        if (surv_dirty[id2]) effects_dirty[id2] = true;
    }

    if (runs(.tail_cycles)) {
        try tail_cycle.runRestricted(allocator, scratch, module, changes, dirty_restrict);
        for (0..n_mid) |id2| {
            if (changes[id2]) {
                effects_dirty[id2] = true;
            }
        }
    }

    if (s1.vectors and runs(.transfers) and s1.cmp_info.chosen_sig != null) {
        const sig = s1.cmp_info.chosen_sig.?;
        for (0..n_mid) |id2| {
            if (!surv_dirty[id2]) continue;
            if (try transfers.rewriteComparisonsInFunc(module, id2, sig, cmp_helper_2)) {
                changes[id2] = true;
                effects_dirty[id2] = true;
            }
        }
    }

    if (runs(.internal_abi)) {
        var abi_hook: internal_abi.AbiHook = .{
            .mode = .restrict,
            .restrict = dirty_restrict,
        };
        _ = try internal_abi.runWithTracked(
            allocator,
            scratch,
            module,
            changes[0..n_final],
            effects_cache,
            effects_dirty,
            team,
            &abi_hook,
        );
    }

    // PostBatch + short_copies ONLY on `Surv_dirty`.
    const settled = try scratch.alloc(bool, n_final);
    @memset(settled, false);
    var copies: short_copies = .{ .masks = if (new_masks_off != NONE) new_masks_off else null };
    const pipeline = @import("pipeline.zig");
    const cfg = @import("cfg.zig");
    const Before = @import("honest.zig").Before;
    var local = heap.ArenaAllocator.init(heap.smp_allocator);
    defer local.deinit();

    for (0..n_mid) |i| {
        if (!surv_dirty[i]) continue;
        _ = local.reset(.{ .retain_with_limit = @import("../../fast/arena.zig").scratch_kept });
        const f = &module.functions.items[i];
        const forgot = pipeline.forget(f, .words);
        const claimed: Before = .of(f);
        const trusted = runs(.proofs) and try cfg.trust(allocator, f);
        try claimed.check(f, "proofs", trusted);
        const apart: Before = .of(f);
        const gathered = runs(.gather) and try @import("gather.zig").run(allocator, f, local.allocator());
        try apart.check(f, "gather", gathered);
        var wrote_short = false;
        if (runs(.short_copies) and short_copies.hasCandidate(module, i)) {
            const called: Before = .of(f);
            wrote_short = try copies.run(allocator, module, i, local.allocator());
            try called.check(f, "short_copies", wrote_short);
        }
        if (forgot or trusted or gathered or wrote_short) effects_dirty[i] = true;
        const divides = mem.findAny(
            ssa.Op,
            f.insts.items(.op),
            &.{ .udiv, .sdiv, .urem, .fdiv, .fmul, .fadd, .mul },
        ) != null;
        if (forgot or trusted or gathered or wrote_short or divides or pipeline.hasBorrows(f)) changes[i] = true;
        const has_wide = opts.vectors and
            (loop_lanes.candidate(f) or
                loop_unroll.candidate(f) or
                slp.candidate(f));
        const has_diamond = runs(.diamonds) and @import("fast_math.zig").hasCheapDiamond(f);
        if (!changes[i] and (has_wide or has_diamond)) {
            changes[i] = true;
            settled[i] = true;
        }
    }

    const again = mem.findScalar(bool, changes[0..n_final], true) != null;
    if (again) {
        updateCleanEffects(effects_cache, s1, final_maps.fn_map, surv_by_id, surv_clean, cmp_helper_2, .pre_final);
        for (0..n_mid) |id2| {
            if (surv_dirty[id2]) {
                effects_dirty[id2] = true;
            }
        }
        _ = try each_fn(.release, allocator, module, changes[0..n_final], team, .{
            .kept = null,
            .stage = .final,
            .settled = settled,
            .layout = opts.hot_cold_layout,
            .vectors = opts.vectors,
            .effects_cache = effects_cache,
            .effects_dirty = effects_dirty,
            .effects_restrict = dirty_restrict,
        });
    }
    if (runs(.stack_coloring)) {
        updateCleanEffects(effects_cache, s1, final_maps.fn_map, surv_by_id, surv_clean, cmp_helper_2, .post_final);
        for (0..n_mid) |id2| {
            if (surv_dirty[id2]) {
                effects_dirty[id2] = true;
            }
        }
        const callees = try effects_cache.refreshRestricted(module, effects_dirty, dirty_restrict, team);
        _ = try stack_coloring.runModuleRestricted(allocator, module, callees, opts.borrowed, dirty_restrict, team);
    }
    return true;
}

const EffectsStage = enum { round0, post_mid, pre_final, post_final };

fn updateCleanEffects(
    ec: *effects.Cache,
    s1: *const Snapshot,
    fn_map: []const u32,
    surv_by_id: []const ?usize,
    surv_clean: []const bool,
    cmp_helper_2: u32,
    stage: EffectsStage,
) void {
    const n = ec.facts.items.len;
    const lim: usize = if (stage == .round0) s1.n_pre else s1.n_post;
    for (0..lim) |id1| {
        const id2 = fn_map[id1];
        if (id2 == NONE or id2 >= n) continue;
        const is_cmp = cmp_helper_2 != NONE and id2 == cmp_helper_2;
        if (!is_cmp and (id2 >= surv_clean.len or !surv_clean[id2])) continue;
        if (stage == .round0) {
            ec.facts.items[id2] = s1.pre_fns[id1].r0_effects;
        } else if (surv_by_id[id1]) |sv_idx| {
            const sv = s1.surviving[sv_idx];
            ec.facts.items[id2] = switch (stage) {
                .round0 => unreachable,
                .post_mid => sv.post_mid_effects,
                .pre_final => sv.pre_final_effects,
                .post_final => sv.post_final_effects,
            };
        }
    }
}

fn seedEffectsCache(
    ec: *effects.Cache,
    module: *const Module,
    s1: *const Snapshot,
    fn_map: []const u32,
    surv_by_id: []const ?usize,
    surv_clean: []const bool,
    cmp_helper_2: u32,
    stage: EffectsStage,
) !void {
    const n = module.functions.items.len;
    const ca = ec.arena.allocator();
    ec.facts.items.len = 0;
    ec.callees.items.len = 0;
    ec.was_residual.items.len = 0;
    ec.in_cycle.items.len = 0;
    ec.scc_entry.items.len = 0;
    ec.scc_root.items.len = 0;
    ec.scc_sig.items.len = 0;
    try ec.facts.resize(ca, n);
    try ec.callees.resize(ca, n);
    try ec.was_residual.resize(ca, n);
    try ec.in_cycle.resize(ca, n);
    try ec.scc_entry.resize(ca, n);
    try ec.scc_root.resize(ca, n);
    try ec.scc_sig.resize(ca, n);
    @memset(ec.facts.items, .{});
    @memset(ec.callees.items, &.{});
    @memset(ec.was_residual.items, false);
    @memset(ec.in_cycle.items, false);
    @memset(ec.scc_entry.items, math.maxInt(u32));
    @memset(ec.scc_root.items, math.maxInt(u32));
    @memset(ec.scc_sig.items, 0);
    updateCleanEffects(ec, s1, fn_map, surv_by_id, surv_clean, cmp_helper_2, stage);
    ec.callers_dirty = true;
    ec.initialized = true;
}

fn sameFunction(x: *const Function, y: *const Function) bool {
    if (x.param_noalias_mask != y.param_noalias_mask or
        !meta.eql(x.attrs, y.attrs) or
        x.param_count != y.param_count or
        !mem.eql(ssa.IrType, x.param_types[0..x.param_count], y.param_types[0..y.param_count]) or
        x.ret_type != y.ret_type or
        x.convention != y.convention or
        x.system_heap != y.system_heap or
        x.insts.len != y.insts.len)
    {
        return false;
    }
    inline for (.{ .op, .ty, .lhs, .rhs, .aux }) |field| {
        if (!mem.eql(@TypeOf(x.insts.items(field)[0]), x.insts.items(field), y.insts.items(field))) return false;
    }
    inline for (fn_lists) |field| {
        if (!mem.eql(u8, mem.sliceAsBytes(@field(x, field).items), mem.sliceAsBytes(@field(y, field).items))) {
            return false;
        }
    }
    return true;
}

test "cross_round decodeSnapshot rejects structurally malformed snapshot ranges" {
    const t = std.testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();

    const encodeAndDecode = struct {
        fn check(al: Allocator, snap: *const Snapshot) !void {
            var w: squeeze.Writer = .{ .by = {}, .a = al };
            try encodeSnapshot(&w, snap);
            _ = try decodeSnapshot(al, w.bytes.items);
        }
    }.check;

    // 1. Valid minimal snapshot decodes cleanly.
    const good_pre = [_]PreFn{.{ .absent = false }};
    const good: Snapshot = .{
        .n_pre = 1,
        .n_post = 1,
        .pre_fns = &good_pre,
    };
    try encodeAndDecode(a, &good);

    // 2. Out-of-bounds `ref_fns_start + ref_fns_len` is rejected.
    const bad_ref_pre = [_]PreFn{.{ .absent = false, .ref_fns_start = 0, .ref_fns_len = 2 }};
    const bad_ref: Snapshot = .{
        .n_pre = 1,
        .n_post = 1,
        .pre_fns = &bad_ref_pre,
    };
    try t.expectError(error.OutOfStep, encodeAndDecode(a, &bad_ref));

    // 3. Invalid `redirect.clone_idx >= clone_count`, `blocked_specs`, and `r0_call_overrides` are rejected.
    const bad_redirs = [_]inliner.InlineHook.RedirectRecord{.{ .caller = 0, .clone_idx = 1 }};
    const bad_redir: Snapshot = .{
        .n_pre = 1,
        .n_post = 1,
        .pre_fns = &good_pre,
        .redirects = &bad_redirs,
    };
    try t.expectError(error.OutOfStep, encodeAndDecode(a, &bad_redir));

    const bad_bs = [_]inliner.InlineHook.BlockedSpec{.{ .caller = 0, .target = 0, .blocker_clone_idx = 0 }};
    try t.expectError(error.OutOfStep, encodeAndDecode(a, &.{
        .n_pre = 1,
        .n_post = 1,
        .pre_fns = &good_pre,
        .blocked_specs = &bad_bs,
    }));

    const bad_ov = [_]inliner.InlineHook.CallOverride{.{ .fn_id = 0, .start = 0, .len = 2 }};
    try t.expectError(error.OutOfStep, encodeAndDecode(a, &.{
        .n_pre = 1,
        .n_post = 1,
        .pre_fns = &good_pre,
        .r0_call_overrides = &bad_ov,
    }));

    const dup_ov = [_]inliner.InlineHook.CallOverride{
        .{ .fn_id = 0, .start = 0, .len = 0 },
        .{ .fn_id = 0, .start = 0, .len = 0 },
    };
    try t.expectError(error.OutOfStep, encodeAndDecode(a, &.{
        .n_pre = 1,
        .n_post = 1,
        .pre_fns = &good_pre,
        .r0_call_overrides = &dup_ov,
    }));

    const bad_pool = [_]u32{5};
    try t.expectError(error.OutOfStep, encodeAndDecode(a, &.{
        .n_pre = 1,
        .n_post = 1,
        .pre_fns = &good_pre,
        .r0_call_pool = &bad_pool,
    }));

    // 4. Out-of-bounds `abi_rec.witnesses_start + witnesses_len` is rejected.
    const bad_surv = [_]SurvFn{.{
        .fn_id = 0,
        .mid_bytes = "",
        .final_bytes = "",
        .post_mid_effects = .{},
        .pre_final_effects = .{},
        .post_final_effects = .{},
        .abi_rec = .{ .witnesses_start = 0, .witnesses_len = 3 },
        .mid_rodata_overlap = 0,
        .mid_global_overlap = 0,
        .final_rodata_overlap = 0,
        .final_global_overlap = 0,
    }};
    const bad_abi: Snapshot = .{
        .n_pre = 1,
        .n_post = 1,
        .pre_fns = &good_pre,
        .surviving = &bad_surv,
    };
    try t.expectError(error.OutOfStep, encodeAndDecode(a, &bad_abi));

    // 5. Out-of-bounds `edge_deltas` callee and inconsistent `old_cnt` transition are rejected.
    const bad_edge_oob = [_]inliner.InlineHook.EdgeDelta{.{
        .round = 0,
        .caller = 0,
        .callee = 5,
        .old_cnt = 0,
        .new_cnt = 1,
    }};
    try t.expectError(error.OutOfStep, encodeAndDecode(a, &.{
        .n_pre = 1,
        .n_post = 1,
        .pre_fns = &good_pre,
        .edge_deltas = &bad_edge_oob,
    }));
    const bad_edge_cnt = [_]inliner.InlineHook.EdgeDelta{.{
        .round = 0,
        .caller = 0,
        .callee = 0,
        .old_cnt = 1,
        .new_cnt = 0,
    }};
    try t.expectError(error.OutOfStep, encodeAndDecode(a, &.{
        .n_pre = 1,
        .n_post = 1,
        .pre_fns = &good_pre,
        .edge_deltas = &bad_edge_cnt,
    }));

    // 6. Overflowing `old_tables_start + rel_off` and `resolveWitness` `base + delta` are rejected cleanly.
    const bad_peval = [_]PevalTable{.{ .round = 0, .fn_id = 0, .rel_off = 16, .bytes = "" }};
    try t.expectError(error.OutOfStep, encodeAndDecode(a, &.{
        .n_pre = 1,
        .n_post = 1,
        .old_tables_start = math.maxInt(u32) - 4,
        .pre_fns = &good_pre,
        .peval_tables = &bad_peval,
    }));
    try t.expectError(error.OutOfStep, encodeAndDecode(a, &.{
        .n_pre = 1,
        .n_post = 1,
        .old_tables_start = math.maxInt(u32) - 4,
        .short_copies_masks_rel_off = 16,
        .pre_fns = &good_pre,
    }));
    const ref_row = [_]u32{math.maxInt(u32) - 4};
    const refs_arr = [_][]const u32{&ref_row};
    const map_1_to_2 = [_]u32{0};
    try t.expectEqual(@as(?u32, null), resolveWitness(.{
        .old_off = 0,
        .delta = 16,
        .fns = .{ 0, NONE, NONE, NONE },
        .idxs = .{ 0, 0, 0, 0 },
    }, &map_1_to_2, &refs_arr));
}

test "cross_round matchAndClose preserves wrapper isomorphism across FnId shifts" {
    const t = std.testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();

    // Build a module with 80 distinct leaves (> max_bucket_scan=64) and 80 thin unnamed wrappers
    // that all share the exact same canonical `local_hash` (`fn(x) { call local_0(x) }`). Inserting
    // one new function before the wrappers shifts every wrapper and leaf FnId by +1; structural
    // matching must keep all 160 unchanged functions clean instead of scrambling duplicate buckets.
    const count: u32 = 80;
    const makeModule = struct {
        fn build(al: Allocator, insert_extra: bool) !Module {
            var m: Module = .{};
            const wrapper_base: u32 = if (insert_extra) 2 else 1;
            const leaf_base: u32 = wrapper_base + count;
            {
                var b = try ssa.SsaBuilder.init(al, "entry", &.{.u64}, .u64);
                defer b.deinit();
                b.switchToBlock(try b.createBlock());
                var acc = try b.param(0);
                for (0..count) |k| {
                    const r = try b.call(wrapper_base + @as(u32, @intCast(k)), .u64, &.{acc});
                    acc = try b.add(acc, r);
                }
                if (insert_extra) {
                    const extra = try b.call(1, .u64, &.{acc});
                    acc = try b.add(acc, extra);
                }
                try b.ret(acc);
                _ = try m.addFunction(al, try b.finish());
            }
            if (insert_extra) {
                var b = try ssa.SsaBuilder.init(al, "", &.{.u64}, .u64);
                defer b.deinit();
                b.switchToBlock(try b.createBlock());
                const p = try b.param(0);
                try b.ret(try b.sub(p, try b.constU64(0x1337)));
                _ = try m.addFunction(al, try b.finish());
            }
            for (0..count) |k| {
                var b = try ssa.SsaBuilder.init(al, "", &.{.u64}, .u64);
                defer b.deinit();
                b.switchToBlock(try b.createBlock());
                const p = try b.param(0);
                try b.ret(try b.call(leaf_base + @as(u32, @intCast(k)), .u64, &.{p}));
                _ = try m.addFunction(al, try b.finish());
            }
            for (0..count) |k| {
                var b = try ssa.SsaBuilder.init(al, "", &.{.u64}, .u64);
                defer b.deinit();
                b.switchToBlock(try b.createBlock());
                const p = try b.param(0);
                try b.ret(try b.add(p, try b.constU64(100 + k * 7)));
                _ = try m.addFunction(al, try b.finish());
            }
            m.entries = try al.dupe(ssa.FnId, &.{0});
            return m;
        }
    }.build;

    const m1 = try makeModule(a, false);
    const m2 = try makeModule(a, true);
    const pre1 = try buildPreIndex(a, &m1, null);
    const pre2 = try buildPreIndex(a, &m2, null);

    // Confirm all 80 wrappers truly share one identical `local_hash` and `name_hash`.
    for (2..1 + count) |w| {
        try t.expectEqualSlices(u8, &pre1.pre_fns[1].local_hash, &pre1.pre_fns[w].local_hash);
        try t.expectEqual(pre1.pre_fns[1].name_hash, pre1.pre_fns[w].name_hash);
    }

    const snap: Snapshot = .{
        .n_pre = @intCast(m1.functions.items.len),
        .n_post = @intCast(m1.functions.items.len),
        .pre_fns = pre1.pre_fns,
        .pre_ref_fns = pre1.ref_fns,
    };
    const matched = try matchAndClose(a, &m2, &snap, &pre2, &.{}, &.{}) orelse
        return error.TestUnexpectedResult;
    // Only `entry` (0) and the inserted function (1) are dirty; all 80 wrappers + 80 leaves stay clean!
    try t.expectEqual(@as(usize, 2), matched.dirty_count);
    for (0..count) |k| {
        const w2: u32 = @intCast(2 + k);
        const w1: u32 = @intCast(1 + k);
        const l2: u32 = @intCast(2 + count + k);
        const l1: u32 = @intCast(1 + count + k);
        try t.expectEqual(w1, matched.match_2_to_1[w2]);
        try t.expectEqual(l1, matched.match_2_to_1[l2]);
    }
}

test "cross_round matchAndClose respects forced_1 duplicates, self-loops, and monotone disconnected leaves" {
    const t = std.testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();

    // 20 functions:
    // - 0..2: three identical disconnected leaves (0 will be forced dirty; 1 and 2 must keep their own slots).
    // - 3: self-recursive function.
    // - 4: absent slot.
    // - 5..19: 15 distinct leaves so dirty ratio (1/19 < 25%) stays below `max_dirty_percent`.
    var m: Module = .{};
    for (0..3) |_| {
        var b = try ssa.SsaBuilder.init(a, "", &.{.u64}, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        try b.ret(try b.add(try b.param(0), try b.constU64(7)));
        _ = try m.addFunction(a, try b.finish());
    }
    {
        var b = try ssa.SsaBuilder.init(a, "rec", &.{.u64}, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const p = try b.param(0);
        const r = try b.call(3, .u64, &.{p});
        try b.ret(r);
        _ = try m.addFunction(a, try b.finish());
    }
    _ = try m.addFunction(a, .{ .name = "" }); // 4: absent
    for (0..15) |k| {
        var b = try ssa.SsaBuilder.init(a, "", &.{.u64}, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        try b.ret(try b.add(try b.param(0), try b.constU64(100 + k)));
        _ = try m.addFunction(a, try b.finish());
    }
    m.entries = try a.dupe(ssa.FnId, &.{ 0, 1, 2, 3, 5 });

    const pre = try buildPreIndex(a, &m, null);
    const snap: Snapshot = .{
        .n_pre = @intCast(m.functions.items.len),
        .n_post = @intCast(m.functions.items.len),
        .pre_fns = pre.pre_fns,
        .pre_ref_fns = pre.ref_fns,
    };

    // Forcing duplicate 0 dirty must NOT steal twin 1 or 2; 0 stays dirty while 1->1, 2->2, and self-loop 3->3.
    const matched = try matchAndClose(a, &m, &snap, &pre, &.{0}, &.{}) orelse
        return error.TestUnexpectedResult;
    try t.expectEqual(@as(usize, 1), matched.dirty_count);
    try t.expectEqual(NONE, matched.match_2_to_1[0]);
    try t.expectEqual(@as(u32, 1), matched.match_2_to_1[1]);
    try t.expectEqual(@as(u32, 2), matched.match_2_to_1[2]);
    try t.expectEqual(@as(u32, 3), matched.match_2_to_1[3]);
    try t.expect(matched.is_dirty[0]);
    try t.expect(!matched.is_dirty[1]);
    try t.expect(!matched.is_dirty[2]);
    try t.expect(!matched.is_dirty[3]);

    // Conflicting witnesses on the same OffsetWitness must be rejected (`null`) rather than taking the first.
    const ref_a = [_]u32{16};
    const ref_b = [_]u32{32};
    const conflict_refs = [_][]const u32{ &ref_a, &ref_b };
    const conflict_map = [_]u32{ 0, 1 };
    try t.expectEqual(@as(?u32, null), resolveWitness(.{
        .old_off = 16,
        .delta = 0,
        .fns = .{ 0, 1, NONE, NONE },
        .idxs = .{ 0, 0, 0, 0 },
    }, &conflict_map, &conflict_refs));

    // Shifting disconnected identical leaves `[0, 1]` -> `[1, 2]` preserves strict monotone order `1->0, 2->1`.
    var m_shift: Module = .{};
    {
        var b = try ssa.SsaBuilder.init(a, "extra", &.{.u64}, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        try b.ret(try b.add(try b.param(0), try b.constU64(999)));
        _ = try m_shift.addFunction(a, try b.finish());
    }
    for (0..3) |_| {
        var b = try ssa.SsaBuilder.init(a, "", &.{.u64}, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        try b.ret(try b.add(try b.param(0), try b.constU64(7)));
        _ = try m_shift.addFunction(a, try b.finish());
    }
    {
        var b = try ssa.SsaBuilder.init(a, "rec", &.{.u64}, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const p = try b.param(0);
        try b.ret(try b.call(4, .u64, &.{p}));
        _ = try m_shift.addFunction(a, try b.finish());
    }
    _ = try m_shift.addFunction(a, .{ .name = "" });
    for (0..15) |k| {
        var b = try ssa.SsaBuilder.init(a, "", &.{.u64}, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        try b.ret(try b.add(try b.param(0), try b.constU64(100 + k)));
        _ = try m_shift.addFunction(a, try b.finish());
    }
    m_shift.entries = try a.dupe(ssa.FnId, &.{ 0, 1, 2, 3, 4, 6 });
    const pre_shift = try buildPreIndex(a, &m_shift, null);
    const matched_shift = try matchAndClose(a, &m_shift, &snap, &pre_shift, &.{}, &.{}) orelse
        return error.TestUnexpectedResult;
    try t.expectEqual(@as(usize, 1), matched_shift.dirty_count);
    try t.expectEqual(@as(u32, 0), matched_shift.match_2_to_1[1]);
    try t.expectEqual(@as(u32, 1), matched_shift.match_2_to_1[2]);
    try t.expectEqual(@as(u32, 2), matched_shift.match_2_to_1[3]);
    try t.expectEqual(@as(u32, 3), matched_shift.match_2_to_1[4]);
}

test "cross_round parallel captureMid and publish match sequential bytes and preserve mid refs" {
    const t = std.testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();

    const makeMod = struct {
        fn build(alloc: Allocator) !Module {
            var m: Module = .{};
            const ro_off = try m.addRodata(alloc, "mid_only_rodata!");
            const gl_off = try m.addGlobal(alloc, &.{ 1, 2, 3, 4, 5, 6, 7, 8 }, 8);
            m.threads = .{ .offsets = &.{0}, .shapes = &.{.{ .len = 8, .alignment = 8 }}, .size = 8, .alignment = 8 };
            try m.extern_syms.append(alloc, try alloc.dupe(u8, "mid_only_ext"));
            // Function 0 holds all 4 ref kinds in `mid` and drops them before `final`.
            {
                var b = try ssa.SsaBuilder.init(alloc, "mid_refs", &.{}, .u64);
                defer b.deinit();
                b.switchToBlock(try b.createBlock());
                const s = try b.load64(try b.strPtr(ro_off, 16), 0);
                const g = try b.load64(try b.globalAddr(gl_off), 0);
                const th = try b.load64(try b.threadAddr(0), 0);
                const ex = try b.externAddr(0);
                const sum = try b.add(try b.add(s, g), try b.add(th, ex));
                try b.ret(sum);
                _ = try m.addFunction(alloc, try b.finish());
            }
            // Exceed `ssa.jobs.team_min` (16) so the parallel worker path runs.
            for (1..24) |k| {
                var b = try ssa.SsaBuilder.init(alloc, "", &.{.u64}, .u64);
                defer b.deinit();
                b.switchToBlock(try b.createBlock());
                try b.ret(try b.add(try b.param(0), try b.constU64(k * 3 + 1)));
                _ = try m.addFunction(alloc, try b.finish());
            }
            var entries: [24]ssa.FnId = undefined;
            for (&entries, 0..) |*e, i| e.* = @intCast(i);
            m.entries = try alloc.dupe(ssa.FnId, &entries);
            return m;
        }
    }.build;

    const Capture = struct {
        alloc: Allocator,
        bytes: []const u8 = &.{},

        fn load(_: *anyopaque, _: Allocator, _: *const Module, _: ?*ssa.jobs.Team) anyerror!?[]const u8 {
            return null;
        }

        fn save(ctx: *anyopaque, _: *const Module, data: []const u8, _: ?*ssa.jobs.Team) anyerror!void {
            const self: *@This() = @ptrCast(@alignCast(ctx));
            self.bytes = try self.alloc.dupe(u8, data);
        }

        fn report(_: *anyopaque, _: usize, _: usize) void {}
    };

    const runOnce = struct {
        fn run(alloc: Allocator, team: ?*ssa.jobs.Team) ![]const u8 {
            var m = try makeMod(alloc);
            var rec: Recorder = undefined;
            try rec.initInPlace(&m, true, true, team);
            defer rec.deinit();
            try rec.captureMid(&m, team);
            // Mutate function 0 after `captureMid` so `mid_bytes` differs from `final_bytes` and drops all 4 refs.
            {
                var b = try ssa.SsaBuilder.init(alloc, "mid_refs", &.{}, .u64);
                defer b.deinit();
                b.switchToBlock(try b.createBlock());
                try b.ret(try b.constU64(42));
                const next_fn = try b.finish();
                m.functions.items[0] = next_fn;
            }
            var cap: Capture = .{ .alloc = alloc };
            try rec.publish(
                &m,
                .{
                    .context = &cap,
                    .calls = &.{ .load = Capture.load, .save = Capture.save, .report = Capture.report },
                },
                team,
            );
            return cap.bytes;
        }
    }.run;

    const seq_bytes = try runOnce(a, null);
    const lease = try ssa.jobs.lease(24, 4);
    defer if (lease) |owned| owned.release();
    const par_bytes = try runOnce(a, if (lease) |owned| owned.pool else null);
    try t.expectEqualSlices(u8, seq_bytes, par_bytes);

    const snap = try decodeSnapshot(a, par_bytes);
    try t.expectEqual(@as(usize, 1), snap.rodata_witnesses.len);
    try t.expectEqual(@as(usize, 1), snap.global_witnesses.len);
    try t.expectEqual(@as(usize, 1), snap.thread_witnesses.len);
    try t.expectEqual(@as(usize, 1), snap.extern_entries.len);
    try t.expect(snap.surviving[0].mid_bytes.len != 0);
}

test "cross_round prunes Clean_inside cone to Build-1 inlined edges and handles sole-caller flips" {
    const t = std.testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();

    // Build a 21-function module:
    // - f0 (Dirty root): calls f1 (Clean_inside), optionally calls f3 when `f0_calls_f3` is true, adds `tag`.
    // - f1 (Clean_inside): calls tiny helper f2 (inlined!) and mid-size f3 twice (`sites == 2`).
    // - f2: tiny leaf helper (inlined into f1).
    // - f3..f19: 17-deep chain of 2-block ~460-inst `ever_inlinable` functions (`<= 768` so
    //   `graphs[fi].refused == null`, yet `> 768/2 = 384` so refused by `.cost` at `sites == 2, uses >= 2`,
    //   and newly inlined into `f1` when `uses` drops to 1 since `(768 + 384)/2 = 576 > 460`).
    // - f20: optional extra caller of f3..f19 (keeps `uses >= 2` in subtest 1).
    const buildMid = struct {
        fn add(alloc: Allocator, m: *Module, name: []const u8, next_id: ?ssa.FnId, seed: u64) !void {
            var b = try ssa.SsaBuilder.init(alloc, name, &.{.u64}, .u64);
            defer b.deinit();
            const entry = try b.createBlock();
            const b_true = try b.createBlock();
            const b_false = try b.createBlock();
            b.switchToBlock(entry);
            const p = try b.param(0);
            const zero = try b.constU64(0);
            const cond = try b.cmp(.cmp_ne, p, zero);
            try b.branch(cond, b_true, b_false);

            b.switchToBlock(b_true);
            var acc = p;
            // ~460 post-GVN IR insts across 2 blocks: `ever_inlinable` (<= 768), refused at `sites == 2, uses >= 2`.
            for (0..145) |k| {
                const c = try b.constU64(seed +% @as(u64, k) *% 0x9e3779b97f4a7c15 +% 1);
                acc = try b.bitXor(acc, c);
                acc = try b.mul(acc, try b.constU64(0xbf58476d1ce4e5b9));
            }
            if (next_id) |nid| {
                const r1 = try b.call(nid, .u64, &.{acc});
                const r2 = try b.call(nid, .u64, &.{r1});
                acc = try b.add(acc, r2);
            }
            try b.ret(acc);

            b.switchToBlock(b_false);
            try b.ret(try b.constU64(seed +% 7));
            _ = try m.addFunction(alloc, try b.finish());
        }
    }.add;

    const makeMod = struct {
        fn build(alloc: Allocator, tag: u64, f0_calls_f3: bool, extra_caller: bool) !Module {
            var m: Module = .{};
            // f0: Dirty entry
            {
                var b = try ssa.SsaBuilder.init(alloc, "root", &.{.u64}, .u64);
                defer b.deinit();
                b.switchToBlock(try b.createBlock());
                const p = try b.param(0);
                var r = try b.call(1, .u64, &.{p});
                if (f0_calls_f3) {
                    const r3 = try b.call(3, .u64, &.{p});
                    r = try b.add(r, r3);
                }
                try b.ret(try b.add(r, try b.constU64(tag)));
                _ = try m.addFunction(alloc, try b.finish());
            }
            // f1: Clean_inside caller (calls tiny f2 once and mid-size f3 twice)
            {
                var b = try ssa.SsaBuilder.init(alloc, "mid_caller", &.{.u64}, .u64);
                defer b.deinit();
                b.switchToBlock(try b.createBlock());
                const p = try b.param(0);
                const r2 = try b.call(2, .u64, &.{p});
                const r3a = try b.call(3, .u64, &.{r2});
                const r3b = try b.call(3, .u64, &.{r3a});
                try b.ret(try b.add(r2, r3b));
                _ = try m.addFunction(alloc, try b.finish());
            }
            // f2: tiny leaf helper (inlined into f1)
            {
                var b = try ssa.SsaBuilder.init(alloc, "tiny", &.{.u64}, .u64);
                defer b.deinit();
                b.switchToBlock(try b.createBlock());
                try b.ret(try b.add(try b.param(0), try b.constU64(13)));
                _ = try m.addFunction(alloc, try b.finish());
            }
            // f3..f19: 17-deep `ever_inlinable` non-inlined chain
            for (3..20) |fid| {
                const next_id: ?ssa.FnId = if (fid + 1 < 20) @intCast(fid + 1) else null;
                try buildMid(alloc, &m, "", next_id, @as(u64, fid) * 17);
            }
            // f20: external caller keeping `uses >= 2` on f3..f19 (or f4..f19 when `!extra_caller`)
            {
                var b = try ssa.SsaBuilder.init(alloc, "pin_uses", &.{.u64}, .u64);
                defer b.deinit();
                b.switchToBlock(try b.createBlock());
                var acc = try b.param(0);
                const start: usize = if (extra_caller) 3 else 4;
                for (start..20) |fid| {
                    const r = try b.call(@intCast(fid), .u64, &.{acc});
                    acc = try b.add(acc, r);
                }
                try b.ret(acc);
                _ = try m.addFunction(alloc, try b.finish());
            }
            m.entries = try alloc.dupe(ssa.FnId, &.{ 0, 20 });
            return m;
        }
    }.build;

    const MemStore = struct {
        alloc: Allocator,
        bytes: ?[]const u8 = null,
        restored: usize = 0,
        recomputed: usize = 0,

        fn load(ctx: *anyopaque, alloc: Allocator, _: *const Module, _: ?*ssa.jobs.Team) anyerror!?[]const u8 {
            const self: *@This() = @ptrCast(@alignCast(ctx));
            return if (self.bytes) |b| try alloc.dupe(u8, b) else null;
        }

        fn save(ctx: *anyopaque, _: *const Module, data: []const u8, _: ?*ssa.jobs.Team) anyerror!void {
            const self: *@This() = @ptrCast(@alignCast(ctx));
            self.bytes = try self.alloc.dupe(u8, data);
        }

        fn report(ctx: *anyopaque, restored: usize, recomputed: usize) void {
            const self: *@This() = @ptrCast(@alignCast(ctx));
            self.restored = restored;
            self.recomputed = recomputed;
        }

        fn noopOpen(
            _: *anyopaque,
            _: driver.Kept.Stage,
            _: *const Module,
            _: ssa.CalleeFacts,
            _: []const u64,
            _: bool,
            _: ?[]const bool,
            _: ?*ssa.jobs.Team,
        ) anyerror!void {}

        fn noopTake(
            _: *anyopaque,
            _: Allocator,
            _: Allocator,
            _: usize,
            _: *Function,
            _: bool,
        ) anyerror!driver.Kept.Hit {
            return .miss;
        }

        fn noopClose(_: *anyopaque, _: *const Module, _: []const bool) anyerror!void {}

        fn kept(self: *@This()) driver.Kept {
            return .{
                .context = self,
                .calls = &.{ .open = noopOpen, .take = noopTake, .close = noopClose },
                .cross_round = .{
                    .context = self,
                    .calls = &.{ .load = load, .save = save, .report = report },
                },
            };
        }
    };

    // 1. Cold Build 1 (f0 calls f1 only, f20 pins uses >= 2 on f3..f19 so none are inlined).
    var store1: MemStore = .{ .alloc = a };
    {
        var m1 = try makeMod(a, 1, false, true);
        _ = try driver.rounds(a, &m1, .{ .level = .release, .kept = store1.kept() }, null);
    }
    const snap1 = try decodeSnapshot(a, store1.bytes.?);
    try t.expectEqual(true, snap1.pre_fns[3].needs_cone);
    try t.expectEqual(false, snap1.pre_fns[3].edge_must_follow);

    // Edit f0 (`tag = 2`, still doesn't call f3): `f3..f19` MUST stay outside `Cone(Dirty)`!
    {
        var m2_match = try makeMod(a, 2, false, true);
        const pre2 = try buildPreIndex(a, &m2_match, null);
        const matched = try matchAndClose(a, &m2_match, &snap1, &pre2, &.{}, &.{}) orelse
            return error.TestUnexpectedResult;
        try t.expectEqual(@as(usize, 1), matched.dirty_count);
        try t.expectEqual(true, matched.in_cone[0]);
        try t.expectEqual(true, matched.in_cone[1]);
        try t.expectEqual(true, matched.in_cone[2]);
        for (3..20) |fid| try t.expectEqual(false, matched.in_cone[fid]);
        try t.expectEqual(@as(usize, 3), matched.cone_count);

        var m2_inc = try makeMod(a, 2, false, true);
        _ = try driver.rounds(a, &m2_inc, .{ .level = .release, .kept = store1.kept() }, null);
        try t.expect(store1.restored >= 17);

        var m2_cold = try makeMod(a, 2, false, true);
        _ = try driver.rounds(a, &m2_cold, .{ .level = .release }, null);
        try t.expectEqual(m2_cold.functions.items.len, m2_inc.functions.items.len);
        for (m2_cold.functions.items, m2_inc.functions.items) |*want, *got| {
            try t.expectEqual(want.absent(), got.absent());
            if (!want.absent()) try t.expect(sameFunction(want, got));
        }
    }

    // 2. Sole-caller flip: Build 1 has `f0` AND `f1` each calling a ~200-inst leaf `leaf` once
    //    (`tot_cnt == 2` -> refused by `.cost` since `200 > leaf=155`); Build 2 drops `f0 -> leaf`
    //    (`clean_cnt == 1` -> `uses` drops to 1 -> `200 <= 155 + 77 = 232` -> `f1` newly inlines `leaf`!).
    //    `matchAndClose` MUST unmatch `f1` so `leaf` enters `Cone` and replay matches cold bit-for-bit!
    const makeSoleMod = struct {
        fn build(alloc: Allocator, f0_calls_leaf: bool) !Module {
            var m: Module = .{};
            // f0: Dirty entry
            {
                var b = try ssa.SsaBuilder.init(alloc, "root", &.{.u64}, .u64);
                defer b.deinit();
                b.switchToBlock(try b.createBlock());
                const p = try b.param(0);
                var r = try b.call(1, .u64, &.{p});
                if (f0_calls_leaf) {
                    const rl = try b.call(2, .u64, &.{p});
                    r = try b.add(r, rl);
                }
                try b.ret(r);
                _ = try m.addFunction(alloc, try b.finish());
            }
            // f1: Clean_inside caller calling f2 once AND non-inlined f3 twice
            {
                var b = try ssa.SsaBuilder.init(alloc, "sole_caller", &.{.u64}, .u64);
                defer b.deinit();
                b.switchToBlock(try b.createBlock());
                const p = try b.param(0);
                const r2 = try b.call(2, .u64, &.{p});
                const r3a = try b.call(3, .u64, &.{r2});
                const r3b = try b.call(3, .u64, &.{r3a});
                try b.ret(try b.add(r2, r3b));
                _ = try m.addFunction(alloc, try b.finish());
            }
            // f2: ~200-inst single-block leaf (refused at uses >= 2, inlined at uses == 1)
            {
                var b = try ssa.SsaBuilder.init(alloc, "sole_leaf", &.{.u64}, .u64);
                defer b.deinit();
                b.switchToBlock(try b.createBlock());
                var acc = try b.param(0);
                for (0..65) |k| {
                    const c = try b.constU64(@as(u64, k) *% 0x9e3779b97f4a7c15 +% 3);
                    acc = try b.bitXor(acc, c);
                    acc = try b.mul(acc, try b.constU64(0xbf58476d1ce4e5b9));
                }
                try b.ret(acc);
                _ = try m.addFunction(alloc, try b.finish());
            }
            // f3..f19: 17-deep `ever_inlinable` non-inlined chain
            for (3..20) |fid| {
                const next_id: ?ssa.FnId = if (fid + 1 < 20) @intCast(fid + 1) else null;
                try buildMid(alloc, &m, "", next_id, @as(u64, fid) * 17);
            }
            // f20: external caller keeping uses >= 2 on f3..f19
            {
                var b = try ssa.SsaBuilder.init(alloc, "pin_uses", &.{.u64}, .u64);
                defer b.deinit();
                b.switchToBlock(try b.createBlock());
                var acc = try b.param(0);
                for (3..20) |fid| {
                    const r = try b.call(@intCast(fid), .u64, &.{acc});
                    acc = try b.add(acc, r);
                }
                try b.ret(acc);
                _ = try m.addFunction(alloc, try b.finish());
            }
            m.entries = try alloc.dupe(ssa.FnId, &.{ 0, 20 });
            return m;
        }
    }.build;

    var store2: MemStore = .{ .alloc = a };
    {
        var m1 = try makeSoleMod(a, true);
        _ = try driver.rounds(a, &m1, .{ .level = .release, .kept = store2.kept() }, null);
    }
    const snap2 = try decodeSnapshot(a, store2.bytes.?);
    var m2_match = try makeSoleMod(a, false);
    const pre2 = try buildPreIndex(a, &m2_match, null);
    const matched = try matchAndClose(a, &m2_match, &snap2, &pre2, &.{}, &.{}) orelse
        return error.TestUnexpectedResult;
    // `f1` was unmatched (became Dirty) and pulled `f2` and `f3` into `Cone`, while `f4..f19` stay outside!
    try t.expectEqual(true, matched.is_dirty[1]);
    try t.expectEqual(true, matched.in_cone[2]);
    for (4..20) |fid| try t.expectEqual(false, matched.in_cone[fid]);

    var m2_inc = try makeSoleMod(a, false);
    _ = try driver.rounds(a, &m2_inc, .{ .level = .release, .kept = store2.kept() }, null);

    var m2_cold = try makeSoleMod(a, false);
    _ = try driver.rounds(a, &m2_cold, .{ .level = .release }, null);
    try t.expectEqual(m2_cold.functions.items.len, m2_inc.functions.items.len);
    for (m2_cold.functions.items, m2_inc.functions.items) |*want, *got| {
        try t.expectEqual(want.absent(), got.absent());
        if (!want.absent()) try t.expect(sameFunction(want, got));
    }

    // 3. Newly reachable dead-in-Build-1 pair (`C -> T`, both `!survived_mid` in Build 1):
    //    Build 2 adds a call `f0 -> C`. `T` MUST have `edge_must_follow == true` so `T` enters
    //    `Cone(Dirty)` instead of being blanked by Clean_outside restoration!
    const makeDeadPair = struct {
        fn build(alloc: Allocator, f0_calls_c: bool) !Module {
            var m: Module = .{};
            {
                var b = try ssa.SsaBuilder.init(alloc, "root", &.{.u64}, .u64);
                defer b.deinit();
                b.switchToBlock(try b.createBlock());
                const p = try b.param(0);
                if (f0_calls_c) {
                    try b.ret(try b.call(1, .u64, &.{p}));
                } else {
                    try b.ret(try b.add(p, try b.constU64(1)));
                }
                _ = try m.addFunction(alloc, try b.finish());
            }
            {
                var b = try ssa.SsaBuilder.init(alloc, "dead_c", &.{.u64}, .u64);
                defer b.deinit();
                b.switchToBlock(try b.createBlock());
                const p = try b.param(0);
                const r1 = try b.call(2, .u64, &.{p});
                const r2 = try b.call(2, .u64, &.{r1});
                try b.ret(try b.add(r1, r2));
                _ = try m.addFunction(alloc, try b.finish());
            }
            try buildMid(alloc, &m, "dead_t", null, 99);
            for (3..20) |fid| {
                const next_id: ?ssa.FnId = if (fid + 1 < 20) @intCast(fid + 1) else null;
                try buildMid(alloc, &m, "", next_id, @as(u64, fid) * 23);
            }
            m.entries = try alloc.dupe(ssa.FnId, &.{ 0, 3 });
            return m;
        }
    }.build;

    var store3: MemStore = .{ .alloc = a };
    {
        var m1 = try makeDeadPair(a, false);
        _ = try driver.rounds(a, &m1, .{ .level = .release, .kept = store3.kept() }, null);
    }
    const snap3 = try decodeSnapshot(a, store3.bytes.?);
    try t.expectEqual(true, snap3.pre_fns[2].edge_must_follow);
    {
        var m3_match = try makeDeadPair(a, true);
        const pre3 = try buildPreIndex(a, &m3_match, null);
        const m3 = try matchAndClose(a, &m3_match, &snap3, &pre3, &.{}, &.{}) orelse
            return error.TestUnexpectedResult;
        try t.expectEqual(true, m3.in_cone[1]);
        try t.expectEqual(true, m3.in_cone[2]);

        var m3_inc = try makeDeadPair(a, true);
        _ = try driver.rounds(a, &m3_inc, .{ .level = .release, .kept = store3.kept() }, null);
        try t.expect(!m3_inc.functions.items[2].absent());

        var m3_cold = try makeDeadPair(a, true);
        _ = try driver.rounds(a, &m3_cold, .{ .level = .release }, null);
        try t.expectEqual(m3_cold.functions.items.len, m3_inc.functions.items.len);
        for (m3_cold.functions.items, m3_inc.functions.items) |*want, *got| {
            try t.expectEqual(want.absent(), got.absent());
            if (!want.absent()) try t.expect(sameFunction(want, got));
        }
    }
}

test "cross_round prunes Clean_inside under saturated specialization and catches postorder inversion" {
    const t = std.testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();

    const buildMid = struct {
        fn build(alloc: Allocator, m: *Module, name: []const u8, next_id: ?ssa.FnId, salt: u64) !void {
            var b = try ssa.SsaBuilder.init(alloc, name, &.{.u64}, .u64);
            defer b.deinit();
            const entry = try b.createBlock();
            const hot = try b.createBlock();
            const done = try b.createBlock();
            b.switchToBlock(entry);
            const p = try b.param(0);
            const cond = try b.cmp(.cmp_ne, p, try b.constU64(0));
            try b.branch(cond, hot, done);
            b.switchToBlock(hot);
            var acc = p;
            for (0..145) |k| {
                const c = try b.constU64(salt +% @as(u64, k) *% 0x9e3779b97f4a7c15 +% 1);
                acc = try b.bitXor(acc, c);
                acc = try b.mul(acc, try b.constU64(0xbf58476d1ce4e5b9));
            }
            if (next_id) |nid| {
                const r1 = try b.call(nid, .u64, &.{acc});
                const r2 = try b.call(nid, .u64, &.{r1});
                acc = try b.add(acc, r2);
            }
            try b.ret(acc);
            b.switchToBlock(done);
            try b.ret(try b.add(p, try b.constU64(salt +% 7)));
            _ = try m.addFunction(alloc, try b.finish());
        }
    }.build;

    // Layout:
    //   f0: Dirty root (calls f1; when `pull_blocked` is true, also calls f23, pulling f23 ahead of f22!)
    //   f1: Clean_inside calling f2 (inlined)
    //   f2: Clean_inside calling f3 (non-inlined; f3..f19 form a 17-fn non-inlined chain)
    //   f20: spec_target (never-inline, 2-block branch on param 0 -> qualifies for 2 specialization clones)
    //   f21: creator_1 calling f20(1)
    //   f22: creator_2 calling f20(2) (saturates per-target 2-variant limit on f20!)
    //   f23: blocked_caller calling f20(3) (blocked by f22 in Build 1; steals clone slot 1 if pulled earlier!)
    //   f24: pin_uses calling f3..f19 and f21, f22, f23
    const makeSpecMod = struct {
        fn build(alloc: Allocator, tag: u64, pull_blocked: bool) !Module {
            var m: Module = .{};
            // f0
            {
                var b = try ssa.SsaBuilder.init(alloc, "root", &.{.u64}, .u64);
                defer b.deinit();
                b.switchToBlock(try b.createBlock());
                const p = try b.param(0);
                var r = try b.call(1, .u64, &.{try b.add(p, try b.constU64(tag))});
                if (pull_blocked) {
                    const rb = try b.call(23, .u64, &.{p});
                    r = try b.add(r, rb);
                }
                try b.ret(r);
                _ = try m.addFunction(alloc, try b.finish());
            }
            // f1
            {
                var b = try ssa.SsaBuilder.init(alloc, "mid_in", &.{.u64}, .u64);
                defer b.deinit();
                b.switchToBlock(try b.createBlock());
                const r = try b.call(2, .u64, &.{try b.param(0)});
                try b.ret(try b.add(r, try b.constU64(1)));
                _ = try m.addFunction(alloc, try b.finish());
            }
            // f2
            {
                var b = try ssa.SsaBuilder.init(alloc, "leaf_in", &.{.u64}, .u64);
                defer b.deinit();
                b.switchToBlock(try b.createBlock());
                const p = try b.param(0);
                const r1 = try b.call(3, .u64, &.{p});
                const r2 = try b.call(3, .u64, &.{r1});
                try b.ret(try b.add(r1, r2));
                _ = try m.addFunction(alloc, try b.finish());
            }
            // f3..f19
            for (3..20) |fid| {
                const next_id: ?ssa.FnId = if (fid + 1 < 20) @intCast(fid + 1) else null;
                try buildMid(alloc, &m, "", next_id, @as(u64, fid) * 19);
            }
            // f20: specialization target (marked `.never` so it goes through `variants.redirect`)
            {
                var b = try ssa.SsaBuilder.init(alloc, "spec_target", &.{ .u64, .u64 }, .u64);
                defer b.deinit();
                const entry = try b.createBlock();
                const yes = try b.createBlock();
                const no = try b.createBlock();
                b.switchToBlock(entry);
                const p0 = try b.param(0);
                const p1 = try b.param(1);
                try b.branch(try b.cmp(.cmp_eq, p0, try b.constU64(3)), yes, no);
                b.switchToBlock(yes);
                try b.ret(try b.add(p1, try b.constU64(100)));
                b.switchToBlock(no);
                try b.ret(try b.add(p1, p0));
                var f = try b.finish();
                f.attrs.inlining = .never;
                _ = try m.addFunction(alloc, f);
            }
            // f21, f22, f23: specialization callers passing 1, 2, 3
            for ([_]u64{ 1, 2, 3 }) |k| {
                var b = try ssa.SsaBuilder.init(alloc, "", &.{.u64}, .u64);
                defer b.deinit();
                b.switchToBlock(try b.createBlock());
                const p = try b.param(0);
                try b.ret(try b.call(20, .u64, &.{ try b.constU64(k), p }));
                _ = try m.addFunction(alloc, try b.finish());
            }
            // f24: pins uses >= 2 on f3..f19 and keeps f21..f23 reachable
            {
                var b = try ssa.SsaBuilder.init(alloc, "pin_all", &.{.u64}, .u64);
                defer b.deinit();
                b.switchToBlock(try b.createBlock());
                var acc = try b.param(0);
                for (3..20) |fid| {
                    const r = try b.call(@intCast(fid), .u64, &.{acc});
                    acc = try b.add(acc, r);
                }
                for ([_]ssa.FnId{ 21, 22, 23 }) |fid| {
                    const r = try b.call(fid, .u64, &.{acc});
                    acc = try b.add(acc, r);
                }
                try b.ret(acc);
                _ = try m.addFunction(alloc, try b.finish());
            }
            m.entries = try alloc.dupe(ssa.FnId, &.{ 0, 24 });
            return m;
        }
    }.build;

    const MemStore = struct {
        alloc: Allocator,
        bytes: ?[]const u8 = null,
        restored: usize = 0,

        fn load(ctx: *anyopaque, alloc: Allocator, _: *const Module, _: ?*ssa.jobs.Team) anyerror!?[]const u8 {
            const self: *@This() = @ptrCast(@alignCast(ctx));
            return if (self.bytes) |b| try alloc.dupe(u8, b) else null;
        }

        fn save(ctx: *anyopaque, _: *const Module, data: []const u8, _: ?*ssa.jobs.Team) anyerror!void {
            const self: *@This() = @ptrCast(@alignCast(ctx));
            self.bytes = try self.alloc.dupe(u8, data);
        }

        fn report(ctx: *anyopaque, restored: usize, _: usize) void {
            const self: *@This() = @ptrCast(@alignCast(ctx));
            self.restored = restored;
        }

        fn noopOpen(
            _: *anyopaque,
            _: driver.Kept.Stage,
            _: *const Module,
            _: ssa.CalleeFacts,
            _: []const u64,
            _: bool,
            _: ?[]const bool,
            _: ?*ssa.jobs.Team,
        ) anyerror!void {}

        fn noopTake(
            _: *anyopaque,
            _: Allocator,
            _: Allocator,
            _: usize,
            _: *Function,
            _: bool,
        ) anyerror!driver.Kept.Hit {
            return .miss;
        }

        fn noopClose(_: *anyopaque, _: *const Module, _: []const bool) anyerror!void {}

        fn kept(self: *@This()) driver.Kept {
            return .{
                .context = self,
                .calls = &.{ .open = noopOpen, .take = noopTake, .close = noopClose },
                .cross_round = .{
                    .context = self,
                    .calls = &.{ .load = load, .save = save, .report = report },
                },
            };
        }
    };

    var store: MemStore = .{ .alloc = a };
    {
        var m1 = try makeSpecMod(a, 1, false);
        _ = try driver.rounds(a, &m1, .{ .level = .release, .kept = store.kept() }, null);
    }
    const snap = try decodeSnapshot(a, store.bytes.?);
    try t.expectEqual(@as(u8, 2), snap.clone_count);
    try t.expectEqual(@as(usize, 1), snap.blocked_specs.len);
    try t.expectEqual(@as(u32, 23), snap.blocked_specs[0].caller);
    try t.expectEqual(@as(u8, 1), snap.blocked_specs[0].blocker_clone_idx);
    try t.expectEqual(true, canPruneCleanEdges(&snap));

    // 1. Order-preserving leaf edit (`tag = 2`, `pull_blocked = false`):
    //    `f3..f19` stay pruned out of `Cone(Dirty)` despite per-target clone saturation,
    //    `cross_round` hits cleanly, and output matches cold `rounds()` bit-for-bit!
    {
        var m2_match = try makeSpecMod(a, 2, false);
        const pre2 = try buildPreIndex(a, &m2_match, null);
        const matched = try matchAndClose(a, &m2_match, &snap, &pre2, &.{}, &.{}) orelse
            return error.TestUnexpectedResult;
        try t.expectEqual(@as(usize, 3), matched.cone_count);
        for (3..20) |fid| try t.expectEqual(false, matched.in_cone[fid]);

        store.restored = 0;
        var m2_inc = try makeSpecMod(a, 2, false);
        _ = try driver.rounds(a, &m2_inc, .{ .level = .release, .kept = store.kept() }, null);
        try t.expect(store.restored >= 17);

        var m2_cold = try makeSpecMod(a, 2, false);
        _ = try driver.rounds(a, &m2_cold, .{ .level = .release }, null);
        try t.expectEqual(m2_cold.functions.items.len, m2_inc.functions.items.len);
        for (m2_cold.functions.items, m2_inc.functions.items) |*want, *got| {
            try t.expectEqual(want.absent(), got.absent());
            if (!want.absent()) try t.expect(sameFunction(want, got));
        }
    }

    // 2. Adversarial postorder inversion (`pull_blocked = true`): `f0` calls `f23` (the blocked caller),
    //    pulling `f23` ahead of `f22` in round-0 postorder so `f23` steals clone slot 1 in full Build 2.
    //    `verifyReplaySpecOrder` MUST reject replay and fall back cleanly to bit-exact cold output!
    {
        store.restored = 0;
        var m3_inc = try makeSpecMod(a, 1, true);
        _ = try driver.rounds(a, &m3_inc, .{ .level = .release, .kept = store.kept() }, null);
        try t.expectEqual(@as(usize, 0), store.restored);

        var m3_cold = try makeSpecMod(a, 1, true);
        _ = try driver.rounds(a, &m3_cold, .{ .level = .release }, null);
        try t.expectEqual(m3_cold.functions.items.len, m3_inc.functions.items.len);
        for (m3_cold.functions.items, m3_inc.functions.items) |*want, *got| {
            try t.expectEqual(want.absent(), got.absent());
            if (!want.absent()) try t.expect(sameFunction(want, got));
        }
    }
}

const BarrierTestStore = struct {
    alloc: Allocator,
    bytes: ?[]const u8 = null,
    restored: usize = 0,

    fn load(ctx: *anyopaque, alloc: Allocator, _: *const Module, _: ?*ssa.jobs.Team) anyerror!?[]const u8 {
        const self: *@This() = @ptrCast(@alignCast(ctx));
        return if (self.bytes) |b| try alloc.dupe(u8, b) else null;
    }

    fn save(ctx: *anyopaque, _: *const Module, data: []const u8, _: ?*ssa.jobs.Team) anyerror!void {
        const self: *@This() = @ptrCast(@alignCast(ctx));
        self.bytes = try self.alloc.dupe(u8, data);
    }

    fn report(ctx: *anyopaque, restored: usize, _: usize) void {
        const self: *@This() = @ptrCast(@alignCast(ctx));
        self.restored = restored;
    }

    fn noopOpen(
        _: *anyopaque,
        _: driver.Kept.Stage,
        _: *const Module,
        _: ssa.CalleeFacts,
        _: []const u64,
        _: bool,
        _: ?[]const bool,
        _: ?*ssa.jobs.Team,
    ) anyerror!void {}

    fn noopTake(_: *anyopaque, _: Allocator, _: Allocator, _: usize, _: *Function, _: bool) anyerror!driver.Kept.Hit {
        return .miss;
    }

    fn noopClose(_: *anyopaque, _: *const Module, _: []const bool) anyerror!void {}

    fn kept(self: *@This()) driver.Kept {
        return .{
            .context = self,
            .calls = &.{ .open = noopOpen, .take = noopTake, .close = noopClose },
            .cross_round = .{
                .context = self,
                .calls = &.{ .load = load, .save = save, .report = report },
            },
        };
    }
};

fn expectBitExactParity(want_mod: *const Module, got_mod: *const Module) !void {
    const t = std.testing;
    try t.expectEqualSlices(u8, want_mod.rodata.items, got_mod.rodata.items);
    try t.expectEqualSlices(u8, want_mod.globals.items, got_mod.globals.items);
    try t.expectEqual(want_mod.functions.items.len, got_mod.functions.items.len);
    for (want_mod.functions.items, got_mod.functions.items) |*want, *got| {
        try t.expectEqual(want.absent(), got.absent());
        try t.expectEqual(want.profile_count, got.profile_count);
        try t.expectEqual(want.profile_cold, got.profile_cold);
        try t.expectEqual(want.machine != null, got.machine != null);
        if (!want.absent()) try t.expect(sameFunction(want, got));
    }
}

test "cross_round opaque full barrier hit and fallback controls" {
    const t = std.testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();

    // f0 -> f1 -> ... -> f19 (clean chain, 20 functions) -> f20 (non-inlinable opaque barrier, empty name) -> f21
    // (leaf). f22 pins f1..f20 so none is sole-use.
    const makeMod = struct {
        fn build(alloc: Allocator, barrier_tag: u64, leaf_tag: u64, barrier_writes_global: bool) !Module {
            var m: Module = .{};
            try m.globals.appendSlice(alloc, &.{ 0, 0, 0, 0, 0, 0, 0, 0 });
            for (0..20) |fid| {
                var b = try ssa.SsaBuilder.init(alloc, if (fid == 0) "root" else "", &.{.u64}, .u64);
                defer b.deinit();
                b.switchToBlock(try b.createBlock());
                const p = try b.param(0);
                const r = try b.call(@intCast(fid + 1), .u64, &.{p});
                try b.ret(try b.add(r, try b.constU64(@as(u64, fid) + 7)));
                var f = try b.finish();
                f.attrs.inlining = .never;
                _ = try m.addFunction(alloc, f);
            }
            // f20: empty-name opaque barrier calling inlinable leaf f21 and non-inlinable helper f23
            // (so `silentBody` stays `false` even after `f21` inlines into `f20`, while Case C drops the
            // global store to change `r0_effects`).
            {
                var b = try ssa.SsaBuilder.init(alloc, "", &.{.u64}, .u64);
                defer b.deinit();
                b.switchToBlock(try b.createBlock());
                const p = try b.param(0);
                var out = try b.call(21, .u64, &.{p});
                out = try b.add(out, try b.call(23, .u64, &.{out}));
                out = try b.add(out, try b.constU64(barrier_tag));
                for (0..10) |k| {
                    out = try b.add(try b.mul(out, out), try b.constU64(@as(u64, k) + 3));
                }
                if (!barrier_writes_global) {
                    try b.store64(try b.globalAddr(0), out, 0);
                }
                try b.ret(out);
                var f = try b.finish();
                f.attrs.inlining = .never;
                _ = try m.addFunction(alloc, f);
            }
            // f21: small inlinable leaf under opaque barrier f20
            {
                var b = try ssa.SsaBuilder.init(alloc, "leaf", &.{.u64}, .u64);
                defer b.deinit();
                b.switchToBlock(try b.createBlock());
                const p = try b.param(0);
                try b.ret(try b.add(p, try b.constU64(leaf_tag)));
                _ = try m.addFunction(alloc, try b.finish());
            }
            // f22: secondary caller pinning f1..f20
            {
                var b = try ssa.SsaBuilder.init(alloc, "pin", &.{.u64}, .u64);
                defer b.deinit();
                b.switchToBlock(try b.createBlock());
                var acc = try b.param(0);
                for (1..21) |fid| {
                    acc = try b.add(acc, try b.call(@intCast(fid), .u64, &.{acc}));
                }
                try b.ret(acc);
                _ = try m.addFunction(alloc, try b.finish());
            }
            // f23: clean non-inlinable helper called by f20 so `silentBody(f20)` stays `false`
            {
                var b = try ssa.SsaBuilder.init(alloc, "aux_keep", &.{.u64}, .u64);
                defer b.deinit();
                b.switchToBlock(try b.createBlock());
                const p = try b.param(0);
                try b.ret(try b.add(p, try b.constU64(42)));
                var f = try b.finish();
                f.attrs.inlining = .never;
                _ = try m.addFunction(alloc, f);
            }
            m.entries = try alloc.dupe(ssa.FnId, &.{ 0, 22 });
            return m;
        }
    }.build;

    var store: BarrierTestStore = .{ .alloc = a };
    {
        var m1 = try makeMod(a, 100, 1, false);
        _ = try driver.rounds(a, &m1, .{ .level = .release, .kept = store.kept() }, null);
    }
    const snap = try decodeSnapshot(a, store.bytes.?);

    // Case A: Edit leaf f21 under unmodified opaque barrier f20 -> f20 stops dirty propagation (`bk=2`).
    {
        var m2_match = try makeMod(a, 100, 2, false);
        const pre2 = try buildPreIndex(a, &m2_match, null);
        const matched = try matchAndClose(a, &m2_match, &snap, &pre2, &.{}, &.{}) orelse
            return error.TestUnexpectedResult;
        try t.expectEqual(@as(u8, 2), matched.barrier_kind[20]);
        try t.expectEqual(@as(usize, 1), matched.barrier_count);
        try t.expect(matched.cone_count <= 2);
        for (0..20) |fid| try t.expectEqual(false, matched.in_cone[fid]);

        store.restored = 0;
        var m2_inc = try makeMod(a, 100, 2, false);
        _ = try driver.rounds(a, &m2_inc, .{ .level = .release, .kept = store.kept() }, null);
        try t.expect(store.restored >= 19);

        var m2_cold = try makeMod(a, 100, 2, false);
        _ = try driver.rounds(a, &m2_cold, .{ .level = .release }, null);
        try expectBitExactParity(&m2_cold, &m2_inc);
    }

    // Case B: Directly edit empty-name barrier f20 -> caller reference-slot consensus seeds `bk=2` barrier.
    {
        var m3_match = try makeMod(a, 200, 1, false);
        const pre3 = try buildPreIndex(a, &m3_match, null);
        const matched = try matchAndClose(a, &m3_match, &snap, &pre3, &.{}, &.{}) orelse
            return error.TestUnexpectedResult;
        try t.expectEqual(@as(u8, 2), matched.barrier_kind[20]);
        try t.expectEqual(@as(usize, 1), matched.barrier_count);
        for (0..20) |fid| try t.expectEqual(false, matched.in_cone[fid]);

        store.restored = 0;
        var m3_inc = try makeMod(a, 200, 1, false);
        _ = try driver.rounds(a, &m3_inc, .{ .level = .release, .kept = store.kept() }, null);
        try t.expect(store.restored >= 19);

        var m3_cold = try makeMod(a, 200, 1, false);
        _ = try driver.rounds(a, &m3_cold, .{ .level = .release }, null);
        try expectBitExactParity(&m3_cold, &m3_inc);
    }

    // Case C: Barrier gains a global store (changes `r0_effects`) -> replay must reject and match cold parity.
    {
        store.restored = 0;
        var m4_inc = try makeMod(a, 100, 1, true);
        _ = try driver.rounds(a, &m4_inc, .{ .level = .release, .kept = store.kept() }, null);
        try t.expectEqual(@as(usize, 0), store.restored);

        var m4_cold = try makeMod(a, 100, 1, true);
        _ = try driver.rounds(a, &m4_cold, .{ .level = .release }, null);
        try expectBitExactParity(&m4_cold, &m4_inc);
    }
}

test "cross_round fn_ptr-only barrier hit and devirt exclusion" {
    const t = std.testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();

    // f0..f19 clean chain; f19 takes `fn_ptr(20)` and calls it indirectly (never a direct call).
    // f20 is a small normal-inlining callee that grows past `inline_max_insts` (155) in Build 2.
    const makeMod = struct {
        fn build(alloc: Allocator, extra_adds: usize, add_devirt: bool) !Module {
            var m: Module = .{};
            try m.globals.appendSlice(alloc, &.{ 0, 0, 0, 0, 0, 0, 0, 0 });
            for (0..19) |fid| {
                var b = try ssa.SsaBuilder.init(alloc, if (fid == 0) "entry" else "", &.{.u64}, .u64);
                defer b.deinit();
                b.switchToBlock(try b.createBlock());
                const p = try b.param(0);
                const r = try b.call(@intCast(fid + 1), .u64, &.{p});
                try b.ret(try b.add(r, try b.constU64(@as(u64, fid) + 3)));
                var f = try b.finish();
                f.attrs.inlining = .never;
                _ = try m.addFunction(alloc, f);
            }
            // f19: stores `fn_ptr(20)` into global slot (genuine fn_ptr-only reference, never direct-called)
            {
                var b = try ssa.SsaBuilder.init(alloc, "dispatch", &.{.u64}, .u64);
                defer b.deinit();
                b.switchToBlock(try b.createBlock());
                const p = try b.param(0);
                try b.store64(try b.globalAddr(0), try b.fnPtr(20), 0);
                try b.ret(try b.add(p, try b.constU64(19)));
                var f = try b.finish();
                f.attrs.inlining = .never;
                _ = try m.addFunction(alloc, f);
            }
            // f20: small inlinable fn_ptr target (empty name, grows past 155 insts when `extra_adds > 0`)
            {
                var b = try ssa.SsaBuilder.init(alloc, "", &.{.u64}, .u64);
                defer b.deinit();
                b.switchToBlock(try b.createBlock());
                var acc = try b.param(0);
                acc = try b.add(acc, try b.constU64(11));
                for (0..extra_adds) |k| {
                    acc = try b.add(try b.mul(acc, acc), try b.constU64(@as(u64, k) + 1));
                }
                try b.ret(acc);
                _ = try m.addFunction(alloc, try b.finish());
            }
            // f21: pins f1..f19 and invokes the stored function pointer indirectly
            {
                var b = try ssa.SsaBuilder.init(alloc, "pin", &.{.u64}, .u64);
                defer b.deinit();
                b.switchToBlock(try b.createBlock());
                var acc = try b.param(0);
                for (1..20) |fid| {
                    acc = try b.add(acc, try b.call(@intCast(fid), .u64, &.{acc}));
                }
                const fp = try b.load64(try b.globalAddr(0), 0);
                const r = try b.callIndirect(fp, .u64, &.{acc});
                try b.ret(try b.add(acc, r));
                _ = try m.addFunction(alloc, try b.finish());
            }
            m.entries = try alloc.dupe(ssa.FnId, &.{ 0, 21 });
            if (add_devirt) {
                m.devirt.targets = try alloc.dupe(ssa.Devirt.Target, &.{.{
                    .vtable_offset = 0,
                    .span_offset = 0,
                    .span_len = 0,
                    .callee = 20,
                    .type_digest = 1,
                    .impl_crate = 0,
                }});
            }
            return m;
        }
    }.build;

    var store: BarrierTestStore = .{ .alloc = a };
    {
        var m1 = try makeMod(a, 0, false);
        _ = try driver.rounds(a, &m1, .{ .level = .release, .kept = store.kept() }, null);
    }
    const snap = try decodeSnapshot(a, store.bytes.?);

    // 1. Growing `f20` past 155 insts still hits `bk=1` (`fn_ptr`-only) barrier with bit-exact parity.
    {
        var m2_match = try makeMod(a, 120, false);
        const pre2 = try buildPreIndex(a, &m2_match, null);
        const matched = try matchAndClose(a, &m2_match, &snap, &pre2, &.{}, &.{}) orelse
            return error.TestUnexpectedResult;
        try t.expectEqual(@as(u8, 1), matched.barrier_kind[20]);
        try t.expectEqual(@as(usize, 1), matched.barrier_count);
        for (0..20) |fid| try t.expectEqual(false, matched.in_cone[fid]);

        store.restored = 0;
        var m2_inc = try makeMod(a, 120, false);
        _ = try driver.rounds(a, &m2_inc, .{ .level = .release, .kept = store.kept() }, null);
        try t.expect(store.restored >= 19);

        var m2_cold = try makeMod(a, 120, false);
        _ = try driver.rounds(a, &m2_cold, .{ .level = .release }, null);
        try expectBitExactParity(&m2_cold, &m2_inc);
    }

    // 2. Shrinking `f20` from >155 insts down to <=155 insts must abort `bk=1` replay (could newly enable
    //    speculative devirtualization in a `Clean_outside` caller) and match cold parity.
    {
        var shrink_store: BarrierTestStore = .{ .alloc = a };
        var m_big = try makeMod(a, 120, false);
        _ = try driver.rounds(a, &m_big, .{ .level = .release, .kept = shrink_store.kept() }, null);

        shrink_store.restored = 0;
        var m_small_inc = try makeMod(a, 0, false);
        _ = try driver.rounds(a, &m_small_inc, .{ .level = .release, .kept = shrink_store.kept() }, null);
        try t.expectEqual(@as(usize, 0), shrink_store.restored);

        var m_small_cold = try makeMod(a, 0, false);
        _ = try driver.rounds(a, &m_small_cold, .{ .level = .release }, null);
        try expectBitExactParity(&m_small_cold, &m_small_inc);
    }

    // 3. If `f20` is in `module.devirt.targets`, `bk=1` must reject it (`barrier_kind[20] == 0`).
    {
        var m3_match = try makeMod(a, 120, true);
        const pre3 = try buildPreIndex(a, &m3_match, null);
        const matched = try matchAndClose(a, &m3_match, &snap, &pre3, &.{}, &.{}) orelse
            return error.TestUnexpectedResult;
        try t.expectEqual(@as(u8, 0), matched.barrier_kind[20]);
    }
}

test "cross_round cyclic clean_inside SCC preserves per-round DFS entry" {
    const t = std.testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();

    // f0 (`Clean_outside` driver, FnId 0) calls `f2` first, making `f2` the Build-1 DFS entry of cyclic
    // SCC `{f1, f2}` (with `root = 0`). `f20` (`Dirty` caller, FnId 20 > 0) calls `f1`, pulling `{f1, f2}`
    // into `Cone(Dirty)` as `Clean_inside` (`!is_dirty[1]`, `!is_dirty[2]`, `!in_cone[0]`).
    // Without `scc_entries` / `effects_scc_entries`, replay without `f0` enters `{f1, f2}` at `f1`.
    // f3..f19 provide clean-outside bulk so cone stays well under 50%.
    const makeMod = struct {
        fn build(alloc: Allocator, dirty_tag: u64) !Module {
            var m: Module = .{};
            // f0: Clean_outside driver (FnId 0) entering SCC `{f1, f2}` at `f2`
            {
                var b = try ssa.SsaBuilder.init(alloc, "driver_entry", &.{.u64}, .u64);
                defer b.deinit();
                b.switchToBlock(try b.createBlock());
                const p = try b.param(0);
                var acc = try b.call(2, .u64, &.{p});
                for (3..20) |fid| {
                    acc = try b.add(acc, try b.call(@intCast(fid), .u64, &.{acc}));
                }
                try b.ret(acc);
                var f = try b.finish();
                f.attrs.inlining = .never;
                _ = try m.addFunction(alloc, f);
            }
            // f1: Clean_inside SCC member A (lower FnId than f2) calling f2
            {
                var b = try ssa.SsaBuilder.init(alloc, "scc_a", &.{.u64}, .u64);
                defer b.deinit();
                const entry = try b.createBlock();
                const rec = try b.createBlock();
                const base = try b.createBlock();
                b.switchToBlock(entry);
                const p = try b.param(0);
                try b.branch(try b.cmp(.cmp_ult, try b.constU64(0), p), rec, base);
                b.switchToBlock(rec);
                const d = try b.sub(p, try b.constU64(1));
                const r = try b.call(2, .u64, &.{d});
                try b.ret(try b.add(r, try b.constU64(5)));
                b.switchToBlock(base);
                try b.ret(try b.add(p, try b.constU64(7)));
                _ = try m.addFunction(alloc, try b.finish());
            }
            // f2: Clean_inside SCC member B (higher FnId, Build-1 DFS entry via f0) calling f1
            {
                var b = try ssa.SsaBuilder.init(alloc, "scc_b", &.{.u64}, .u64);
                defer b.deinit();
                const entry = try b.createBlock();
                const rec = try b.createBlock();
                const base = try b.createBlock();
                b.switchToBlock(entry);
                const p = try b.param(0);
                try b.branch(try b.cmp(.cmp_ult, try b.constU64(1), p), rec, base);
                b.switchToBlock(rec);
                const d = try b.sub(p, try b.constU64(1));
                const r = try b.call(1, .u64, &.{d});
                try b.ret(try b.add(r, try b.constU64(9)));
                b.switchToBlock(base);
                try b.ret(try b.add(p, try b.constU64(13)));
                _ = try m.addFunction(alloc, try b.finish());
            }
            // f3..f19: clean-outside helpers
            for (3..20) |fid| {
                var b = try ssa.SsaBuilder.init(alloc, "", &.{.u64}, .u64);
                defer b.deinit();
                b.switchToBlock(try b.createBlock());
                try b.ret(try b.add(try b.param(0), try b.constU64(@as(u64, fid) * 17)));
                var f = try b.finish();
                f.attrs.inlining = .never;
                _ = try m.addFunction(alloc, f);
            }
            // f20: Dirty entry (FnId 20 > 0) calling `f1`, pulling `{f1, f2}` into `Cone(Dirty)` as `Clean_inside`
            {
                var b = try ssa.SsaBuilder.init(alloc, "dirty_caller", &.{.u64}, .u64);
                defer b.deinit();
                b.switchToBlock(try b.createBlock());
                const p = try b.param(0);
                const r = try b.call(1, .u64, &.{p});
                try b.ret(try b.add(r, try b.constU64(dirty_tag)));
                var f = try b.finish();
                f.attrs.inlining = .never;
                _ = try m.addFunction(alloc, f);
            }
            m.entries = try alloc.dupe(ssa.FnId, &.{ 0, 20 });
            return m;
        }
    }.build;

    var store: BarrierTestStore = .{ .alloc = a };
    {
        var m1 = try makeMod(a, 1);
        _ = try driver.rounds(a, &m1, .{ .level = .release, .kept = store.kept() }, null);
    }
    const snap = try decodeSnapshot(a, store.bytes.?);
    try t.expect(snap.scc_entries.len >= 1);
    try t.expect(snap.effects_scc_entries.len >= 1);
    try t.expectEqual(@as(u32, 2), snap.scc_entries[0].entry);
    try t.expectEqual(@as(u32, 0), snap.scc_entries[0].root);

    // Edit f20: verify `{f1, f2}` are `Clean_inside`, `f0` is `Clean_outside`, replay hits with bit-exact parity.
    {
        var m2_match = try makeMod(a, 2);
        const pre2 = try buildPreIndex(a, &m2_match, null);
        const matched = try matchAndClose(a, &m2_match, &snap, &pre2, &.{}, &.{}) orelse
            return error.TestUnexpectedResult;
        try t.expectEqual(false, matched.in_cone[0]);
        try t.expectEqual(true, matched.in_cone[1]);
        try t.expectEqual(true, matched.in_cone[2]);
        try t.expectEqual(false, matched.is_dirty[1]);
        try t.expectEqual(false, matched.is_dirty[2]);
        try t.expectEqual(true, matched.is_dirty[20]);
    }
    store.restored = 0;
    var m2_inc = try makeMod(a, 2);
    _ = try driver.rounds(a, &m2_inc, .{ .level = .release, .kept = store.kept() }, null);
    try t.expect(store.restored >= 18);

    var m2_cold = try makeMod(a, 2);
    _ = try driver.rounds(a, &m2_cold, .{ .level = .release }, null);
    try expectBitExactParity(&m2_cold, &m2_inc);

    // Corrupt `scc_entries` (out-of-range entry, bad round, duplicate entry) must be rejected with `error.OutOfStep`.
    for ([_][]const inliner.InlineHook.SccEntry{
        &.{.{ .round = 0, .entry = snap.n_pre + snap.clone_count + 5, .root = 0 }},
        &.{.{ .round = snap.num_rounds, .entry = 2, .root = 0 }},
        &.{ .{ .round = 0, .entry = 2, .root = 0 }, .{ .round = 0, .entry = 2, .root = 0 } },
    }) |bad_entries| {
        var bad_snap = snap;
        bad_snap.scc_entries = bad_entries;
        var out: squeeze.Writer = .{ .by = {}, .a = a };
        try encodeSnapshot(&out, &bad_snap);
        try t.expectError(error.OutOfStep, decodeSnapshot(a, out.bytes.items));
    }
}

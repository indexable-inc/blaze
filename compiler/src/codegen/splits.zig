//! A word that found no register for its whole life gets one where it is read often.
//!
//! The allocator gives a web one place. A value that lives through a part of the function where every register is taken
//! is then in memory everywhere. Here a web is cut by blocks: on some sides it is in a register, elsewhere in memory.
//!
//! First a web in memory takes registers that are free anyway, where its blocks run often. Then it may take one from
//! webs that need it less there: those go to memory around these blocks, such as a value that lives across a loop which
//! does not read it. Each step is judged by what it saves and what it costs, and every other web keeps its place.
//!
//! What was made while in memory never changes, so its slot holds it for good and only the ways into a register load
//! it. What was made in a register is also stored on the ways out of it.
//!
//! The cut is made in the function, with copies and phis, before anything else looks at it. So both back ends and the
//! check of the allocation know nothing of it. `splits_check.zig` proves that the new function does the same. It is
//! kept only if the whole function costs less.
const std = @import("std");
const Allocator = std.mem.Allocator;
const ssa = @import("../ir/ssa/mod.zig");
const Function = ssa.Function;
const Id = ssa.ValueId;
const NONE = ssa.NONE;
const alive_ = @import("alive.zig");
const Span = alive_.Span;
const webs_ = @import("webs.zig");
const Given = webs_.Given;
const splits_check = @import("splits_check.zig");
const ArrayList = std.ArrayList;
const mem = std.mem;
const heap = std.heap;
const assert = std.debug.assert;
const math = std.math;

/// For tests: a split stays though it costs more, so that random programs have many.
pub threadlocal var always_in_test = false;

/// Blocks times cuts of one function.
const most_places = 1 << 22;
const most_limits = 16;
const most_parts: u16 = 1024;
/// Webs that give way for one.
const most_victims = 16;
/// Deterministic caps on evaluations per function / per web to keep compile time near-linear.
const most_call_split_steps: u32 = 8192;
const per_web_call_steps: u32 = 64;
const most_fill_steps: u32 = 32768;
const per_web_fill_steps: u32 = 256;
const most_take_steps: u32 = 16384;
const per_web_take_steps: u32 = 128;
const max_prune_steps: u32 = 4096;
const max_split_depth: u32 = 16;
/// Deterministic caps for intra-block live-range splitting.
const max_intra_insts: usize = 16384;
const max_intra_splits: usize = 512;
const max_intra_candidates: usize = 1024;
const max_intra_steps: u32 = 32768;

pub fn For(comptime Ra: type) type {
    return struct {
        pub const Plan = Ra.Plan;

        pub const Result = struct {
            /// `plan.func` is the function that it is for: the one that was given, or one in `a`.
            plan: *const Plan,
            /// Where each instruction of the old function is, empty if there is no new one.
            map: []const Id = &.{},
        };

        /// `a` is an arena, and keeps all that is made here.
        pub fn run(a: Allocator, f: *const Function, mode: anytype, masks: ?[]const u32) !Result {
            return runWithFp(a, heap.smp_allocator, f, mode, masks, null);
        }

        pub fn runFp(
            a: Allocator,
            f: *const Function,
            mode: anytype,
            masks: ?[]const u32,
            fp_masks: ?[]const u16,
        ) !Result {
            return runWithFp(a, heap.smp_allocator, f, mode, masks, fp_masks);
        }

        /// Runs block-level and intra-block splitting, allocating surviving results from `out`
        /// and releasing all search/edit/verification scratch via `tmp_backing` between phases.
        pub fn runWith(
            out: Allocator,
            tmp_backing: Allocator,
            f: *const Function,
            mode: anytype,
            masks: ?[]const u32,
        ) !Result {
            return runWithFp(out, tmp_backing, f, mode, masks, null);
        }

        pub fn runWithFp(
            out: Allocator,
            tmp_backing: Allocator,
            f: *const Function,
            mode: anytype,
            masks: ?[]const u32,
            fp_masks: ?[]const u16,
        ) !Result {
            const plan = try out.create(Plan);
            plan.* = try Plan.initWithFp(out, f, mode, masks, fp_masks, &.{});
            const whole: Result = .{ .plan = plan };
            if (!plan.placing.native or !@import("../ir/opt.zig").passes.runs(.splits)) return whole;
            var best_plan: *const Plan = plan;
            var best_map: []const Id = &.{};
            // Block-level splitting requires multiple blocks and an entry without predecessors.
            if (f.blocks.items.len >= 2 and f.predsOf(0).len == 0) {
                var search_arena = heap.ArenaAllocator.init(tmp_backing);
                defer search_arena.deinit();
                const tmp = search_arena.allocator();
                const used = plan.placing.used;
                defer plan.placing.used = used;
                const saved_taken = try tmp.dupe(u64, plan.placing.taken);
                defer @memcpy(plan.placing.taken, saved_taken);
                if (try Search.init(tmp, plan)) |init_search| {
                    var search = init_search;
                    for (search.call_saving) |w| try search.splitCalls(w);
                    search.steps = 0;
                    for (search.waiting) |w| try search.fill(w);
                    const free_cuts = search.cuts.items.len;
                    // Give eviction its own budget so large functions cannot starve `take` during `fill`.
                    search.steps = 0;
                    for (search.waiting) |w| try search.take(w);
                    if (search.cuts.items.len != 0) {
                        var edit: Edit = .{ .s = &search, .row = try tmp.alloc(u32, f.insts.len) };
                        const parted = try edit.make(out);
                        const now = try out.create(Plan);
                        now.* = try Plan.initWithFp(out, parted.func, mode, masks, fp_masks, parted.given);
                        plan.placing.used = used;
                        if ((@import("builtin").is_test and always_in_test) or now.cost() < plan.cost()) {
                            try splits_check.prove(tmp, f, parted.func, parted.map);
                            best_plan = now;
                            best_map = parted.map;
                        } else if (free_cuts != 0 and search.took_any) {
                            // If eviction overshot after zero-eviction splits already succeeded, retry
                            // `splitCalls` + `fill` alone so clean wins are never discarded.
                            plan.placing.used = used;
                            @memcpy(plan.placing.taken, saved_taken);
                            if (try Search.init(tmp, plan)) |init_fill| {
                                var fill_search = init_fill;
                                for (fill_search.call_saving) |w| try fill_search.splitCalls(w);
                                fill_search.steps = 0;
                                for (fill_search.waiting) |w| try fill_search.fill(w);
                                if (fill_search.cuts.items.len != 0) {
                                    var fill_edit: Edit = .{
                                        .s = &fill_search,
                                        .row = try tmp.alloc(u32, f.insts.len),
                                    };
                                    const fill_parted = try fill_edit.make(out);
                                    const fill_now = try out.create(Plan);
                                    fill_now.* = try Plan.initWithFp(
                                        out,
                                        fill_parted.func,
                                        mode,
                                        masks,
                                        fp_masks,
                                        fill_parted.given,
                                    );
                                    plan.placing.used = used;
                                    if (fill_now.cost() < plan.cost()) {
                                        try splits_check.prove(tmp, f, fill_parted.func, fill_parted.map);
                                        best_plan = fill_now;
                                        best_map = fill_parted.map;
                                    }
                                }
                            }
                        }
                    }
                }
            }
            if (best_plan.placing.slots.items.len != 0 and best_plan.func.insts.len <= max_intra_insts) {
                var intra_arena = heap.ArenaAllocator.init(tmp_backing);
                defer intra_arena.deinit();
                const tmp = intra_arena.allocator();
                if (try Intra.run(out, tmp, best_plan, mode, masks, fp_masks)) |intra| {
                    const final_map = if (best_map.len == 0) intra.map else blk: {
                        assert(best_map.len == f.insts.len);
                        const composed = try out.alloc(Id, f.insts.len);
                        for (composed, best_map) |*dst, mid| {
                            assert(mid < intra.map.len);
                            dst.* = intra.map[mid];
                        }
                        break :blk composed;
                    };
                    try splits_check.prove(tmp, f, intra.plan.func, final_map);
                    return .{ .plan = intra.plan, .map = final_map };
                }
            }
            return .{ .plan = best_plan, .map = best_map };
        }

        /// Side 0 of a cut is memory, side `k` is the register `registers[k - 1]`.
        const Cut = struct {
            web: Id,
            /// For each block.
            side: []u16,
            registers: []const u5,
            /// Active register spans of a single-register victim cut, with reusable buffer capacity.
            active: []Span = &.{},
            active_cap: usize = 0,
        };

        /// What a web does in the blocks where it lives.
        const Life = struct {
            blocks: []const u32,
            /// What its reads and writes in each of them cost in memory.
            inside: []const u64,
            edges: []const Edge,

            const Edge = struct {
                from: u32,
                to: u32,
                often: u64,
                /// Of the value that goes this way.
                home: u32,
                /// Whether `to` defines a coalesced `.phi` in this web (always needs a store on reg -> mem).
                phi: bool,
            };
        };

        const Search = struct {
            a: Allocator,
            f: *const Function,
            plan: *Plan,
            /// Webs in memory, those with the most to win first.
            waiting: []const Id,
            /// Caller-saved register webs with significant call-save traffic, heaviest first.
            call_saving: []const Id,
            cuts: ArrayList(Cut) = .empty,
            /// The cut of each web, or NONE.
            of: []u32,
            /// Constants used at literal-required or shift-count operand positions (never evicted).
            pinned_const: []const bool,
            /// The values of each web are `members[first[w]..first[w + 1]]`.
            first: []u32,
            members: []Id,
            /// The reads of each value, as a list from `heads`.
            heads: []u32,
            reads: []const Read,
            lives: []?*const Life,
            // While one web is looked at, by block.
            place: []u32,
            side: []u16,
            best_side: []u16,
            scratch_side: []u16,
            work: []u32,
            /// Natural-loop forest borrowed from `Plan` (with `loop_head` capped to depth `<= max_split_depth`).
            loop_head: []const u32,
            loop_parent: []const u32,
            max_depth: u32,
            /// Chunk-indexed linked lists of register owners: head at `r * chunks + chunk`, or `NONE`.
            chunk_owner_head: []u32,
            chunk_owners: ArrayList(ChunkOwner) = .empty,
            /// Stamp per web to deduplicate owners seen across multiple chunks in `theftWithSpans`.
            owner_seen: []u32,
            owner_stamp: u32 = 0,
            /// Reusable scratch buffers for candidate evaluation, span bucketing, and victim pruning.
            stolen: []u64,
            span_buf: ArrayList(Span) = .empty,
            extra: ArrayList(Span) = .empty,
            merged_buf: ArrayList(Span) = .empty,
            comp_raw: ArrayList(CompSpan) = .empty,
            comp_spans: ArrayList(Span) = .empty,
            prune_is_home: ArrayList(bool) = .empty,
            prune_queued: ArrayList(bool) = .empty,
            prune_edge_first: ArrayList(u32) = .empty,
            prune_adj: ArrayList(u32) = .empty,
            steps: u32 = 0,
            took_any: bool = false,

            const Read = struct { block: u32, often: u32, next: u32 };
            const ChunkOwner = struct { web: Id, bits: u64, next: u32 };
            const CompSpan = struct { side: u16, span: Span };

            fn capLoopHeads(a: Allocator, plan: *const Plan, work: []u32) ![]const u32 {
                if (plan.max_depth <= max_split_depth) return plan.loop_head;
                const nb = plan.func.blocks.items.len;
                const unseen_head: u32 = NONE - 1;
                assert(nb < unseen_head);
                const ch = try a.alloc(u32, nb);
                @memset(ch, unseen_head);
                // Memoized ancestor compression: each header visits its parent chain at most once -> O(nb).
                for (0..nb) |bi| {
                    const h0 = plan.loop_head[bi];
                    if (h0 == NONE) {
                        ch[bi] = NONE;
                        continue;
                    }
                    if (plan.depth[h0] <= max_split_depth) {
                        ch[bi] = h0;
                        continue;
                    }
                    if (ch[h0] != unseen_head) {
                        ch[bi] = ch[h0];
                        continue;
                    }
                    var top: usize = 0;
                    var cur = h0;
                    var resolved: u32 = NONE;
                    while (cur != NONE and top < nb) {
                        if (plan.depth[cur] <= max_split_depth) {
                            resolved = cur;
                            break;
                        }
                        if (ch[cur] != unseen_head) {
                            resolved = ch[cur];
                            break;
                        }
                        work[top] = cur;
                        top += 1;
                        cur = plan.loop_parent[cur];
                    }
                    for (work[0..top]) |node| ch[node] = resolved;
                    ch[bi] = resolved;
                }
                return ch;
            }

            /// Discovers caller-saved register webs that incur call-save traffic in O(|plan.saves|)
            /// discovery plus O(k log k) sorting via `chunk_owner_head` (zero per-web `crossed()`
            /// scans and zero O(n) buffers), sorted heaviest save cost first.
            fn collectCallSaving(s: *Search, min_split_worth: u64) ![]const Id {
                const plan = s.plan;
                if (plan.saves.len == 0) return &.{};
                const p = &plan.placing;
                var pool_mask: u32 = 0;
                for (p.pool) |r| pool_mask |= @as(u32, 1) << r;
                const Entry = struct { web: Id, cost: u64 };
                var touched: ArrayList(Entry) = .empty;
                defer for (touched.items) |it| {
                    s.of[it.web] = NONE;
                };
                for (plan.saves) |sv| {
                    if (sv.register >= Ra.MAX_REGS or sv.place.tag == .remat) continue;
                    const r: u5 = @intCast(sv.register);
                    if ((pool_mask >> r) & 1 == 0) continue;
                    const ops: u64 = @as(u64, @intFromBool(sv.store)) + @as(u64, @intFromBool(sv.load));
                    const here = plan.often[plan.alive.home[sv.at]];
                    const add = ops *| here;
                    if (add == 0) continue;
                    assert(sv.store or sv.at > 0);
                    const moment = if (sv.store) alive_.reads(sv.at) else alive_.reads(sv.at - 1);
                    const chunk = moment / 64;
                    const bit = @as(u64, 1) << @intCast(moment % 64);
                    var node_idx = s.chunk_owner_head[@as(usize, r) * p.chunks + chunk];
                    var owner: Id = NONE;
                    while (node_idx != NONE) {
                        const node = s.chunk_owners.items[node_idx];
                        node_idx = node.next;
                        if (node.bits & bit != 0) {
                            owner = node.web;
                            break;
                        }
                    }
                    if (owner == NONE or plan.folded[owner] or p.isRematWeb(owner)) continue;
                    const slot = s.of[owner];
                    if (slot == NONE) {
                        s.of[owner] = @intCast(touched.items.len);
                        try touched.append(s.a, .{ .web = owner, .cost = add });
                    } else {
                        touched.items[slot].cost +|= add;
                    }
                }
                if (touched.items.len == 0) return &.{};
                var kept: ArrayList(Entry) = .empty;
                for (touched.items) |it| {
                    if (it.cost >= min_split_worth) try kept.append(s.a, it);
                }
                mem.sort(Entry, kept.items, {}, struct {
                    fn before(_: void, x: Entry, y: Entry) bool {
                        return if (x.cost != y.cost) x.cost > y.cost else x.web < y.web;
                    }
                }.before);
                const out = try s.a.alloc(Id, kept.items.len);
                for (kept.items, 0..) |it, idx| out[idx] = it.web;
                return out;
            }

            fn init(a: Allocator, plan: *Plan) !?Search {
                const f = plan.func;
                const n = f.insts.len;
                const webs = plan.placing.webs;
                const min_split_worth: u64 = 2 * @as(u64, ssa.frequency.cold_weight) + 1;
                var waiting: ArrayList(Id) = .empty;
                for (0..n) |v| {
                    const w: Id = @intCast(v);
                    if (webs.find(w) == w and plan.alive.of(v).len != 0 and plan.at(w).tag == .spill and
                        !plan.folded[w] and webs.web[w].worth >= min_split_worth)
                    {
                        try waiting.append(a, w);
                    }
                }
                if (waiting.items.len == 0 and plan.saves.len == 0) return null;
                mem.sort(Id, waiting.items, plan, struct {
                    fn before(p: *Plan, x: Id, y: Id) bool {
                        const l = p.placing.webs.web[x].worth;
                        const r = p.placing.webs.web[y].worth;
                        return if (l != r) l > r else x < y;
                    }
                }.before);
                const first = try a.alloc(u32, n + 2);
                @memset(first, 0);
                for (0..n) |v| first[webs.find(@intCast(v)) + 2] += 1;
                for (1..first.len) |i| first[i] += first[i - 1];
                const members = try a.alloc(Id, n);
                for (0..n) |v| {
                    const w = webs.find(@intCast(v));
                    members[first[w + 1]] = @intCast(v);
                    first[w + 1] += 1;
                }
                const pinned_const = try a.alloc(bool, n);
                @memset(pinned_const, false);
                const ops = f.insts.items(.op);
                const rhss = f.insts.items(.rhs);
                for (ops, 0..) |op, i| {
                    switch (op) {
                        .shl, .lsr, .asr, .ror, .ror32 => {
                            const cnt = rhss[i];
                            if (cnt < n and ops[cnt] == .const_u64) pinned_const[cnt] = true;
                        },
                        .vector => {
                            var inputs = f.operands(i);
                            while (inputs.next()) |x| {
                                if (x.value < n and ops[x.value] == .const_u64) pinned_const[x.value] = true;
                            }
                        },
                        else => {},
                    }
                }
                const nb = f.blocks.items.len;
                const work = try a.alloc(u32, nb);
                const chunk_owner_head = try a.alloc(u32, Ra.MAX_REGS * plan.placing.chunks);
                @memset(chunk_owner_head, NONE);
                const owner_seen = try a.alloc(u32, n);
                @memset(owner_seen, 0);
                var self: Search = .{
                    .a = a,
                    .f = f,
                    .plan = plan,
                    .waiting = waiting.items,
                    .call_saving = &.{},
                    .of = try a.alloc(u32, n),
                    .pinned_const = pinned_const,
                    .first = first,
                    .members = members,
                    .heads = try a.alloc(u32, n),
                    .reads = &.{},
                    .lives = try a.alloc(?*const Life, n),
                    .place = try a.alloc(u32, nb),
                    .side = try a.alloc(u16, nb),
                    .best_side = try a.alloc(u16, nb),
                    .scratch_side = try a.alloc(u16, nb),
                    .work = work,
                    .loop_head = try capLoopHeads(a, plan, work),
                    .loop_parent = plan.loop_parent,
                    .max_depth = @min(plan.max_depth, max_split_depth),
                    .chunk_owner_head = chunk_owner_head,
                    .owner_seen = owner_seen,
                    .stolen = try a.alloc(u64, plan.placing.chunks),
                };
                @memset(self.of, NONE);
                @memset(self.lives, null);
                @memset(self.place, NONE);
                @memset(self.side, 0);
                @memset(self.scratch_side, 0);
                // Register initial register-resident webs in reverse id order so chunk buckets
                // iterate deterministically in ascending web-id order.
                var vi: usize = n;
                while (vi > 0) {
                    vi -= 1;
                    const loc = plan.placing.where[vi];
                    if (loc.tag != .reg or loc.val >= Ra.MAX_REGS or webs.of[vi] != vi) continue;
                    const sp = webs.web[vi].spans;
                    if (sp.len == 0) continue;
                    try self.addOwnerBits(@intCast(vi), @intCast(loc.val), sp);
                }
                self.call_saving = try self.collectCallSaving(min_split_worth);
                if (self.waiting.len == 0 and self.call_saving.len == 0) return null;
                try self.readAll();
                return self;
            }

            /// Every read but those of a phi or copy in the same web, which is no move.
            fn readAll(s: *Search) !void {
                const f = s.f;
                const often = s.plan.often;
                const webs = s.plan.placing.webs;
                @memset(s.heads, NONE);
                var all: ArrayList(Read) = .empty;
                for (f.blocks.items, 0..) |block, b| {
                    for (block.inst_start..block.inst_end) |i| {
                        const op = f.insts.items(.op)[i];
                        const phi = op == .phi;
                        const copy = op == .copy;
                        if ((phi or copy) and s.plan.alive.of(i).len == 0) continue;
                        var inputs = f.operands(i);
                        while (inputs.next()) |x| {
                            if ((phi or copy) and webs.find(x.value) == webs.find(@intCast(i))) continue;
                            const from = x.block orelse @as(u32, @intCast(b));
                            try all.append(s.a, .{
                                .block = from,
                                .often = if (phi) s.plan.edgeOften(from, @intCast(b)) else often[b],
                                .next = s.heads[x.value],
                            });
                            s.heads[x.value] = @intCast(all.items.len - 1);
                        }
                    }
                }
                s.reads = all.items;
            }

            fn webOf(s: *const Search, w: Id) []const Id {
                return s.members[s.first[w]..s.first[w + 1]];
            }

            /// Whether `w` holds nothing but words that a copy can move.
            /// Parameters whose SSA instruction sits outside block 0 are live from entry, so exclude
            /// them from block-granular splitting to keep SSA dominance intact.
            /// `allow_remat` is false for spilled-web candidates (remat values never spill) and true
            /// for register-resident victims so a loop-invariant constant can yield its register to hotter state.
            fn words(s: *const Search, w: Id, allow_remat: bool) bool {
                const ops = s.f.insts.items(.op);
                const tys = s.f.insts.items(.ty);
                const home = s.plan.alive.home;
                for (s.webOf(w)) |v| {
                    if (!tys[v].isIntOrPtr()) return false;
                    if (s.pinned_const[v]) return false;
                    if (!allow_remat and s.plan.placing.isRematWeb(v)) return false;
                    if (ops[v] == .param and home[v] != 0) return false;
                }
                return (s.cuts.items.len + 1) * s.f.blocks.items.len <= most_places;
            }

            fn lifeOf(s: *Search, w: Id) !*const Life {
                if (s.lives[w]) |known| return known;
                const f = s.f;
                const alive = s.plan.alive;
                const often = s.plan.often;
                const spans = s.plan.placing.webs.web[w].spans;
                var blocks: ArrayList(u32) = .empty;
                for (spans) |span| {
                    const from = 32 * @as(usize, span.chunk);
                    var bits = span.bits;
                    while (bits != 0) {
                        const i = from + @ctz(bits) / 2;
                        const b = alive.home[@min(i, alive.home.len - 1)];
                        const end = f.blocks.items[b].inst_end - from;
                        bits = if (end >= 32) 0 else bits & @as(u64, math.maxInt(u64)) << @intCast(2 * end);
                        if (s.place[b] != NONE) continue;
                        s.place[b] = @intCast(blocks.items.len);
                        try blocks.append(s.a, b);
                    }
                }
                const inside = try s.a.alloc(u64, blocks.items.len);
                @memset(inside, 0);
                for (s.webOf(w)) |v| {
                    const home = alive.home[v];
                    if (alive.of(v).len == 0) continue;
                    const home_idx = s.place[home];
                    if (home_idx != NONE) {
                        if (s.plan.folded[v]) {
                            inside[home_idx] += ssa.frequency.cold_weight;
                            continue;
                        }
                        const op = f.insts.items(.op)[v];
                        if (op == .phi) {
                            for (f.phiArgsOf(v)) |inc| {
                                if (s.plan.placing.webs.find(inc.value) != w) {
                                    inside[home_idx] += s.plan.edgeOften(inc.block, home);
                                }
                            }
                        } else if (op == .copy) {
                            const src = f.insts.items(.lhs)[v];
                            if (src >= f.insts.len or s.plan.placing.webs.find(src) != w) {
                                inside[home_idx] += often[home];
                            }
                        } else inside[home_idx] += often[home];
                    } else if (s.plan.folded[v]) continue;
                    var k = s.heads[v];
                    while (k != NONE) : (k = s.reads[k].next) {
                        // A read in a block that no way leads to.
                        if (s.place[s.reads[k].block] != NONE) inside[s.place[s.reads[k].block]] += s.reads[k].often;
                    }
                }
                var edges: ArrayList(Life.Edge) = .empty;
                for (blocks.items) |b| {
                    const start = alive_.reads(f.blocks.items[b].inst_start);
                    if (b == 0 or !alive_.holds(spans, start)) continue;
                    const v = for (s.webOf(w)) |v| {
                        if (alive_.holds(alive.of(v), start)) break v;
                    } else unreachable;
                    const is_phi = f.insts.items(.op)[v] == .phi and alive.home[v] == b;
                    for (f.predsOf(b)) |p| {
                        if (s.place[p] == NONE or
                            !alive_.holds(spans, alive_.reads(f.blocks.items[p].inst_end - 1) + 1))
                        {
                            continue;
                        }
                        try edges.append(s.a, .{
                            .from = p,
                            .to = b,
                            .often = s.plan.edgeOften(p, b),
                            .home = alive.home[v],
                            .phi = is_phi,
                        });
                    }
                }
                for (blocks.items) |b| s.place[b] = NONE;
                const life = try s.a.create(Life);
                life.* = .{ .blocks = blocks.items, .inside = inside, .edges = edges.items };
                s.lives[w] = life;
                return life;
            }

            /// Whether `w` crosses at least one call in block `b` that clobbers register `r`.
            fn crossesClobberIn(s: *const Search, w: Id, b: u32, r: u5) bool {
                const p = &s.plan.placing;
                const block = s.f.blocks.items[b];
                const first_chunk = block.inst_start / 32;
                const last_chunk = (block.inst_end - 1) / 32;
                const start = p.first_call[first_chunk];
                const stop = p.first_call[last_chunk + 1];
                if (start == stop) return false;
                const spans = p.webs.web[w].spans;
                for (p.calls[start..stop]) |c| {
                    if (c.at < block.inst_start or c.at >= block.inst_end) continue;
                    if ((c.lost >> @intCast(r)) & 1 == 0) continue;
                    if (p.webs.find(c.at) == w) continue;
                    const before = alive_.reads(c.at);
                    if (alive_.holds(spans, before) and alive_.holds(spans, before + 2)) return true;
                }
                return false;
            }

            /// Whether `w` crosses at least one clobbering call in block `b`.
            fn crossesCallIn(s: *const Search, w: Id, b: u32) bool {
                const p = &s.plan.placing;
                const block = s.f.blocks.items[b];
                const first_chunk = block.inst_start / 32;
                const last_chunk = (block.inst_end - 1) / 32;
                const start = p.first_call[first_chunk];
                const stop = p.first_call[last_chunk + 1];
                if (start == stop) return false;
                const spans = p.webs.web[w].spans;
                for (p.calls[start..stop]) |c| {
                    if (c.at < block.inst_start or c.at >= block.inst_end or c.lost == 0) continue;
                    if (p.webs.find(c.at) == w) continue;
                    const before = alive_.reads(c.at);
                    if (alive_.holds(spans, before) and alive_.holds(spans, before + 2)) return true;
                }
                return false;
            }

            /// Leaves in `side` a number for each part of the life of `w` that hangs together and runs at least as
            /// often as `limit`. A landing pad goes with its call, as nothing can stand on the way into it.
            /// When `skip_calls` is set, blocks where `w` crosses a clobbering call stay in memory so call-free
            /// regions can use caller-saved registers without call-save traffic.
            fn parts(s: *Search, w: Id, life: *const Life, limit: u32, skip_calls: bool) !u16 {
                const f = s.f;
                var count: u16 = 0;
                const unseen = math.maxInt(u16);
                for (life.blocks) |b| {
                    const host = s.callOf(b);
                    const keep = s.plan.often[host] >= limit and (!skip_calls or !s.crossesCallIn(w, host));
                    s.side[b] = if (keep) unseen else 0;
                }
                for (life.blocks) |b| {
                    if (s.side[b] != unseen) continue;
                    if (count == most_parts) {
                        for (life.blocks) |rem| {
                            if (s.side[rem] == unseen) s.side[rem] = 0;
                        }
                        break;
                    }
                    count += 1;
                    var len: usize = 1;
                    s.work[0] = b;
                    s.side[b] = count;
                    while (len != 0) {
                        len -= 1;
                        const x = s.work[len];
                        for ([_][]const u32{ f.predsOf(x), &f.terminator(x).edges() }) |list| {
                            for (list) |y| {
                                if (y == NONE or s.side[y] != unseen) continue;
                                s.side[y] = count;
                                s.work[len] = y;
                                len += 1;
                            }
                        }
                    }
                }
                for (life.blocks) |b| assert(s.side[b] <= count);
                return count;
            }

            /// Returns the natural loop header at nesting depth `d` (`1 <= d <= s.max_depth`) containing `b`,
            /// or `NONE` if `b` is not inside any loop of depth `>= d`. `s.loop_head[b]` is pre-capped to
            /// depth `<= max_split_depth`, so each lookup walks at most `max_split_depth` steps.
            fn loopAtDepth(s: *const Search, b: u32, d: u32) u32 {
                assert(d >= 1);
                assert(d <= s.max_depth);
                if (s.plan.depth[b] < d) return NONE;
                var h = s.loop_head[b];
                assert(h == NONE or s.plan.depth[h] <= max_split_depth);
                var steps: u32 = max_split_depth;
                while (h != NONE and s.plan.depth[h] > d and steps != 0) : (steps -= 1) {
                    h = s.loop_parent[h];
                }
                return if (h != NONE and s.plan.depth[h] == d) h else NONE;
            }

            /// Maximum natural loop depth present in `life`, capped by `s.max_depth`.
            fn lifeMaxDepth(s: *const Search, life: *const Life) u32 {
                var depth: u32 = 0;
                for (life.blocks) |b| {
                    const d = s.plan.depth[s.callOf(b)];
                    if (d > depth) depth = d;
                    if (depth >= s.max_depth) return s.max_depth;
                }
                return depth;
            }

            /// Partitions uncovered non-cold blocks of `life` inside natural loops at nesting depth `d`
            /// into independent connected components (one per natural loop, or per call-free piece when
            /// `skip_calls` is set). Precomputes `s.place[b] = loopAtDepth(host, d)` once per block so
            /// BFS edge checks are O(1) without repeated parent-chain walks.
            fn loopParts(
                s: *Search,
                w: Id,
                life: *const Life,
                d: u32,
                skip_calls: bool,
                existing_side: ?[]const u16,
            ) u16 {
                const f = s.f;
                const unseen = math.maxInt(u16);
                defer for (life.blocks) |b| {
                    s.place[b] = NONE;
                };
                for (life.blocks) |b| {
                    const host = s.callOf(b);
                    const target = s.loopAtDepth(host, d);
                    s.place[b] = target;
                    const keep = target != NONE and
                        !s.plan.cold[host] and
                        (existing_side == null or existing_side.?[b] == 0) and
                        (!skip_calls or !s.crossesCallIn(w, host));
                    s.side[b] = if (keep) unseen else 0;
                }
                // Preserve `Edit.name`'s `kept` invariant: if an existing cut already promoted a value `v`
                // while its defining block `home` stayed in memory (`existing_side[home] == 0`), never flip
                // `home` from memory to register in a subsequent pass. `life.edges` already maps every
                // live-in block `e.to` to its defining block `e.home`, so a single edge pass suffices.
                if (existing_side) |ex| {
                    var cleared_any = false;
                    for (life.edges) |e| {
                        if (ex[e.to] != 0 and s.side[e.home] == unseen) {
                            s.side[e.home] = 0;
                            cleared_any = true;
                        }
                    }
                    if (cleared_any) {
                        for (life.blocks) |b| {
                            if (s.side[b] == unseen and s.side[s.callOf(b)] == 0) s.side[b] = 0;
                        }
                    }
                }
                var count: u16 = 0;
                for (life.blocks) |b| {
                    if (s.side[b] != unseen) continue;
                    if (count == most_parts) {
                        for (life.blocks) |rem| {
                            if (s.side[rem] == unseen) s.side[rem] = 0;
                        }
                        break;
                    }
                    const target_loop = s.place[b];
                    assert(target_loop != NONE);
                    count += 1;
                    var len: usize = 1;
                    s.work[0] = b;
                    s.side[b] = count;
                    while (len != 0) {
                        len -= 1;
                        const x = s.work[len];
                        for ([_][]const u32{ f.predsOf(x), &f.terminator(x).edges() }) |list| {
                            for (list) |y| {
                                if (y == NONE or s.side[y] != unseen) continue;
                                if (s.place[y] != target_loop) continue;
                                s.side[y] = count;
                                s.work[len] = y;
                                len += 1;
                            }
                        }
                    }
                }
                for (life.blocks) |b| assert(s.side[b] <= count);
                return count;
            }

            fn callOf(s: *const Search, b: u32) u32 {
                const from = s.f.predsOf(b);
                return if (from.len == 1 and s.f.terminator(from[0]).op == .unwind and s.f.terminator(from[0]).rhs == b)
                    from[0]
                else
                    b;
            }

            fn clear(s: *Search, life: *const Life) void {
                for (life.blocks) |b| s.side[b] = 0;
            }

            /// What each side saves against memory.
            fn gains(s: *const Search, life: *const Life, count: u16, buf: *[most_parts + 1]i64) []i64 {
                return s.gainsFor(life, count, null, buf);
            }

            fn isCriticalEdge(f: *const Function, from: u32, to: u32) bool {
                if (f.predsOf(to).len <= 1) return false;
                const term = f.terminator(from);
                return term.op == .branch and term.rhs != term.aux;
            }

            /// Heuristic trampoline penalty in half-`Plan.cost()` units (matching `gainsFor` and
            /// `edgeTransitionCost`; multiply by 2 when pricing directly in full `Plan.cost()` units):
            /// accounts for the out-of-line trampoline `mov + jmp` on a critical branch edge, plus an
            /// inner-loop I-cache penalty when the branch exits a strictly deeper loop into a shallower join.
            fn criticalEdgePenalty(s: *const Search, from: u32, to: u32, edge_often: u64) i64 {
                if (!isCriticalEdge(s.f, from, to)) return 0;
                var pen: i64 = @intCast(@min((edge_often +| 1) / 2, @as(u64, math.maxInt(i64))));
                if (s.plan.depth[from] > s.plan.depth[to]) {
                    pen +|= @intCast(s.plan.often[from] / 4);
                }
                return pen;
            }

            /// What each candidate side `1..count` in `s.side` saves against memory, accounting for any
            /// already-committed sides in `existing_side`. Components with a single-predecessor edge
            /// crossing to/from another non-zero side are invalidated (`sums[k] = 0`) so `Edit.build`
            /// never emits single-predecessor register-to-register copies.
            fn gainsFor(
                s: *const Search,
                life: *const Life,
                count: u16,
                existing_side: ?[]const u16,
                buf: *[most_parts + 1]i64,
            ) []i64 {
                assert(count <= most_parts);
                const sums = buf[0 .. count + 1];
                @memset(sums, 0);
                var invalid: [most_parts + 1]bool = @splat(false);
                for (life.blocks, life.inside) |b, cost| {
                    sums[s.side[b]] +|= @intCast(@min(cost, @as(u64, math.maxInt(i64))));
                }
                for (life.edges) |e| {
                    const from = s.side[e.from];
                    const to = s.side[e.to];
                    const ex_from: u16 = if (existing_side) |ex| ex[e.from] else 0;
                    const ex_to: u16 = if (existing_side) |ex| ex[e.to] else 0;
                    if (from == to and ex_from == ex_to) continue;
                    const single_pred = s.f.predsOf(e.to).len == 1;
                    // Reg-to-reg join phi move weighs 1x in `Plan.cost()` (half of 2x memory traffic).
                    const reg_move: i64 = @intCast(@min((e.often +| 1) / 2, @as(u64, math.maxInt(i64))));
                    const edge_i64: i64 = @intCast(@min(e.often, @as(u64, math.maxInt(i64))));
                    const crit_pen = s.criticalEdgePenalty(e.from, e.to, e.often);
                    if (from != 0 and to != 0 and from != to) {
                        if (single_pred) {
                            invalid[from] = true;
                            invalid[to] = true;
                        } else {
                            sums[to] -|= reg_move +| crit_pen;
                        }
                        continue;
                    }
                    if (from != 0 and ex_to != 0) {
                        if (single_pred) {
                            invalid[from] = true;
                        } else {
                            sums[from] -|= reg_move +| crit_pen;
                        }
                        continue;
                    }
                    if (ex_from != 0 and to != 0) {
                        if (single_pred) {
                            invalid[to] = true;
                        } else {
                            sums[to] -|= reg_move +| crit_pen;
                        }
                        continue;
                    }
                    if (to != 0) {
                        assert(from == 0 and ex_from == 0);
                        sums[to] -|= edge_i64 +| crit_pen;
                    } else if (from != 0) {
                        assert(to == 0 and ex_to == 0);
                        const home_in_reg = s.side[e.home] != 0 or
                            (existing_side != null and existing_side.?[e.home] != 0);
                        if (e.phi or home_in_reg) sums[from] -|= edge_i64 +| crit_pen;
                    }
                }
                for (1..count + 1) |k| {
                    if (invalid[k]) sums[k] = 0;
                }
                return sums;
            }

            const CompSlices = struct {
                first: [most_parts + 2]u32,
                len: [most_parts + 1]u32,
                data: []const Span,

                fn of(self: *const CompSlices, side: u16) []const Span {
                    const start = self.first[side];
                    return self.data[start .. start + self.len[side]];
                }
            };

            /// Whether edge `e` emits a single-predecessor store copy at `e.to` that keeps side
            /// `side`'s register alive across `e.to`'s header instructions.
            fn needsExitStoreHeader(s: *const Search, e: Life.Edge, side: u16, existing_side: ?[]const u16) bool {
                if (s.side[e.from] != side or s.side[e.to] == side or e.phi or s.f.predsOf(e.to).len != 1) {
                    return false;
                }
                return s.side[e.home] != 0 or (existing_side != null and existing_side.?[e.home] != 0);
            }

            fn sortAndMergeSpans(slice: []Span) u32 {
                mem.sort(Span, slice, {}, struct {
                    fn before(_: void, x: Span, y: Span) bool {
                        return x.chunk < y.chunk;
                    }
                }.before);
                var merged: u32 = 0;
                for (slice) |sp| {
                    if (merged > 0 and slice[merged - 1].chunk == sp.chunk) {
                        slice[merged - 1].bits |= sp.bits;
                    } else {
                        slice[merged] = sp;
                        merged += 1;
                    }
                }
                return merged;
            }

            /// Partitions `w`'s spans (plus single-predecessor exit store headers) across all candidate
            /// sides `1..count` in a single linear pass over `web.spans` and `life.edges`.
            fn collectSpans(
                s: *Search,
                w: Id,
                life: *const Life,
                count: u16,
                existing_side: ?[]const u16,
            ) !CompSlices {
                assert(count <= most_parts);
                const f = s.f;
                const home = s.plan.alive.home;
                s.comp_raw.items.len = 0;
                var counts: [most_parts + 2]u32 = @splat(0);
                var has_extra: [most_parts + 1]bool = @splat(false);

                for (s.plan.placing.webs.web[w].spans) |span| {
                    const first_i = 32 * @as(usize, span.chunk);
                    const last_i = @min(first_i + 31, home.len - 1);
                    if (home[@min(first_i, last_i)] == home[last_i]) {
                        const k = s.side[home[last_i]];
                        if (k != 0) {
                            try s.comp_raw.append(s.a, .{ .side = k, .span = span });
                            counts[k + 1] += 1;
                        }
                        continue;
                    }
                    var touched_sides: [32]u16 = undefined;
                    var touched_bits: [32]u64 = undefined;
                    var touched_len: usize = 0;
                    var bits = span.bits;
                    while (bits != 0) : (bits &= bits - 1) {
                        const i = first_i + @ctz(bits) / 2;
                        const k = s.side[home[@min(i, home.len - 1)]];
                        if (k == 0) continue;
                        const bit = bits & (~bits + 1);
                        for (touched_sides[0..touched_len], 0..) |ts, ti| {
                            if (ts == k) {
                                touched_bits[ti] |= bit;
                                break;
                            }
                        } else {
                            touched_sides[touched_len] = k;
                            touched_bits[touched_len] = bit;
                            touched_len += 1;
                        }
                    }
                    for (touched_sides[0..touched_len], touched_bits[0..touched_len]) |k, kb| {
                        try s.comp_raw.append(s.a, .{ .side = k, .span = .{ .chunk = span.chunk, .bits = kb } });
                        counts[k + 1] += 1;
                    }
                }
                for (life.edges) |e| {
                    const from = s.side[e.from];
                    if (from == 0 or !s.needsExitStoreHeader(e, from, existing_side)) continue;
                    const start_i = f.blocks.items[e.to].inst_start;
                    const stop_i = f.bodyOf(e.to);
                    if (start_i < stop_i) has_extra[from] = true;
                    for (start_i..stop_i) |i| {
                        try s.comp_raw.append(s.a, .{
                            .side = from,
                            .span = .{
                                .chunk = @intCast(i / 32),
                                .bits = @as(u64, 3) << @intCast(2 * (i % 32)),
                            },
                        });
                        counts[from + 1] += 1;
                    }
                }

                var out: CompSlices = .{
                    .first = @splat(0),
                    .len = @splat(0),
                    .data = &.{},
                };
                var total: u32 = 0;
                for (1..count + 1) |k| {
                    out.first[k] = total;
                    out.len[k] = counts[k + 1];
                    total += counts[k + 1];
                }
                out.first[count + 1] = total;
                try s.comp_spans.resize(s.a, total);
                var cursor = out.first;
                for (s.comp_raw.items) |entry| {
                    s.comp_spans.items[cursor[entry.side]] = entry.span;
                    cursor[entry.side] += 1;
                }
                for (1..count + 1) |k| {
                    if (!has_extra[k] or out.len[k] <= 1) continue;
                    const slice = s.comp_spans.items[out.first[k] .. out.first[k] + out.len[k]];
                    out.len[k] = sortAndMergeSpans(slice);
                }
                out.data = s.comp_spans.items;
                return out;
            }

            /// The moments of `w` on `side`, and those at which the ways out of it store.
            /// Returns a slice backed by reusable scratch buffers; callers that persist it must dupe.
            fn spansOf(s: *Search, w: Id, life: *const Life, side: u16) ![]const Span {
                assert(side != 0);
                const f = s.f;
                const home = s.plan.alive.home;
                s.span_buf.items.len = 0;
                for (s.plan.placing.webs.web[w].spans) |span| {
                    var bits = span.bits;
                    var kept: u64 = 0;
                    while (bits != 0) : (bits &= bits - 1) {
                        const i = 32 * @as(usize, span.chunk) + @ctz(bits) / 2;
                        if (s.side[home[@min(i, home.len - 1)]] == side) kept |= bits & (~bits + 1);
                    }
                    if (kept != 0) try s.span_buf.append(s.a, .{ .chunk = span.chunk, .bits = kept });
                }
                s.extra.items.len = 0;
                for (life.edges) |e| {
                    if (!s.needsExitStoreHeader(e, side, null)) continue;
                    for (f.blocks.items[e.to].inst_start..f.bodyOf(e.to)) |i| {
                        try s.extra.append(s.a, .{
                            .chunk = @intCast(i / 32),
                            .bits = @as(u64, 3) << @intCast(2 * (i % 32)),
                        });
                    }
                }
                if (s.extra.items.len == 0) return s.span_buf.items;
                const merged = sortAndMergeSpans(s.extra.items);
                const x = s.span_buf.items;
                const y = s.extra.items[0..merged];
                s.merged_buf.items.len = 0;
                try s.merged_buf.ensureTotalCapacity(s.a, x.len + y.len);
                var i: usize = 0;
                var k: usize = 0;
                while (i < x.len or k < y.len) {
                    if (k == y.len or (i < x.len and x[i].chunk < y[k].chunk)) {
                        s.merged_buf.appendAssumeCapacity(x[i]);
                        i += 1;
                    } else if (i == x.len or y[k].chunk < x[i].chunk) {
                        s.merged_buf.appendAssumeCapacity(y[k]);
                        k += 1;
                    } else {
                        s.merged_buf.appendAssumeCapacity(.{ .chunk = x[i].chunk, .bits = x[i].bits | y[k].bits });
                        i += 1;
                        k += 1;
                    }
                }
                return s.merged_buf.items;
            }

            /// Different numbers of runs of the blocks that read or write, the highest first.
            /// Always includes `cold_weight + 1` when `life` spans both normal and cold blocks so
            /// splitting cold panic/trap exits away from hot regions is never crowded out.
            fn limitsOf(s: *const Search, life: *const Life, limits: *[most_limits]u32) []const u32 {
                var n: usize = 0;
                var has_hot = false;
                var has_cold = false;
                for (life.blocks, life.inside) |b, cost| {
                    if (s.plan.cold[b]) has_cold = true else has_hot = true;
                    const x = s.plan.often[b];
                    if (cost == 0 or mem.findScalar(u32, limits[0..n], x) != null) continue;
                    if (n < limits.len) {
                        limits[n] = x;
                        n += 1;
                    } else if (x > limits[n - 1]) limits[n - 1] = x else continue;
                    mem.sort(u32, limits[0..n], {}, std.sort.desc(u32));
                }
                const non_cold = ssa.frequency.cold_weight + 1;
                if (has_hot and has_cold and mem.findScalar(u32, limits[0..n], non_cold) == null) {
                    if (n < limits.len) {
                        limits[n] = non_cold;
                        n += 1;
                    } else {
                        limits[n - 1] = non_cold;
                    }
                    mem.sort(u32, limits[0..n], {}, std.sort.desc(u32));
                }
                return limits[0..n];
            }

            /// The register of `v` in block `b`, or NONE.
            fn registerOf(s: *const Search, v: Id, b: u32) u32 {
                const web = s.plan.placing.webs.find(v);
                const cut = s.of[web];
                if (cut != NONE) {
                    const side = s.cuts.items[cut].side[b];
                    return if (side == 0) NONE else s.cuts.items[cut].registers[side - 1];
                }
                const loc = s.plan.at(v);
                return if (loc.tag == .reg) loc.val else NONE;
            }

            /// For each register, how often `w` is moved to or from another one on side `k` if it is in that one.
            /// When `v_cut` is non-null, restrict to blocks where `w` is still register-resident in `v_cut`.
            fn moves(s: *const Search, w: Id, k: u16, v_cut: ?*const Cut) [Ra.MAX_REGS]i64 {
                const p = &s.plan.placing;
                var saved: [Ra.MAX_REGS]i64 = @splat(0);
                var all: i64 = 0;
                for (p.wishes[p.first_wish[w]..p.first_wish[w + 1]]) |x| {
                    if (s.side[x.at] != k) continue;
                    if (v_cut) |cut| if (cut.side[x.at] == 0) continue;
                    const r = if (x.other >= webs_.Wish.fixed)
                        x.other - webs_.Wish.fixed
                    else
                        s.registerOf(x.other, x.other_at);
                    if (r >= Ra.MAX_REGS) continue;
                    const often: i64 = x.often;
                    all += often;
                    saved[r] += often;
                }
                for (&saved) |*x| x.* = all - x.*;
                return saved;
            }

            const Offer = struct { net: i64, register: u5 };

            /// The register that is free for `spans` and costs least (2x weight for memory vs 1x for reg-reg moves,
            /// matching `Plan.cost()`).
            fn offer(s: *const Search, w: Id, k: u16, spans: []const Span, gain: i64) ?Offer {
                const p = &s.plan.placing;
                const costs = p.prices(w, spans);
                const moved = s.moves(w, k, null);
                var best: ?Offer = null;
                for ([_][]const u5{ p.pool, p.kept }) |pool| {
                    for (pool) |r| {
                        if (costs[r] >= gain) continue;
                        const net = 2 * (gain - costs[r]) - moved[r];
                        if (net <= (if (best) |b| b.net else 0) or !p.free(r, spans)) continue;
                        best = .{ .net = net, .register = r };
                    }
                }
                return best;
            }

            fn limitCrossesCall(s: *const Search, w: Id, life: *const Life, limit: u32) bool {
                for (life.blocks) |b| {
                    const host = s.callOf(b);
                    if (s.plan.often[host] >= limit and s.crossesCallIn(w, host)) return true;
                }
                return false;
            }

            /// Sorted component indices `1..count` with strictly positive gain, highest gain first.
            fn positiveOrder(sums: []const i64, order_buf: *[most_parts]u16) []const u16 {
                var n: usize = 0;
                for (1..sums.len) |k| {
                    if (sums[k] > 0) {
                        order_buf[n] = @intCast(k);
                        n += 1;
                    }
                }
                mem.sort(u16, order_buf[0..n], sums, struct {
                    fn before(g: []const i64, x: u16, y: u16) bool {
                        return if (g[x] != g[y]) g[x] > g[y] else x < y;
                    }
                }.before);
                return order_buf[0..n];
            }

            /// Augments `acc_side` / `acc_regs` with free registers for uncovered natural loops of `w`,
            /// walking outer-to-inner (`d = 1..max_depth`) so sibling loops promote independently
            /// regardless of static frequency decay across match arms or branches.
            fn fillLoops(
                s: *Search,
                w: Id,
                life: *const Life,
                has_calls: bool,
                step_limit: u32,
                acc_side: []u16,
                acc_regs: *[most_parts]u5,
                acc_regs_len: *u16,
                acc_net: *i64,
            ) !void {
                const p = &s.plan.placing;
                const saved_used = p.used;
                defer p.used = saved_used;
                for (acc_regs[0..acc_regs_len.*]) |r| p.used |= @as(u32, 1) << r;
                var sums_buf: [most_parts + 1]i64 = undefined;
                var order_buf: [most_parts]u16 = undefined;
                const max_d = s.lifeMaxDepth(life);
                if (max_d == 0) return;
                for ([_]bool{ false, true }) |skip_calls| {
                    if (skip_calls and !has_calls) continue;
                    var d: u32 = 1;
                    while (d <= max_d and s.steps < step_limit and acc_regs_len.* < most_parts) : (d += 1) {
                        s.steps += 1;
                        defer s.clear(life);
                        const existing: ?[]const u16 = if (acc_regs_len.* != 0) acc_side else null;
                        const count = s.loopParts(w, life, d, skip_calls, existing);
                        if (count == 0) continue;
                        const sums = s.gainsFor(life, count, existing, &sums_buf);
                        const order = positiveOrder(sums, &order_buf);
                        if (order.len == 0) continue;
                        const comp_spans = try s.collectSpans(w, life, count, existing);
                        var remap: [most_parts + 1]u16 = @splat(0);
                        var added = false;
                        for (order) |k| {
                            if (s.steps >= step_limit or acc_regs_len.* >= most_parts) break;
                            const spans = comp_spans.of(k);
                            if (spans.len == 0) continue;
                            s.steps += 1;
                            const x = s.offer(w, k, spans, sums[k]) orelse continue;
                            acc_regs[acc_regs_len.*] = x.register;
                            acc_regs_len.* += 1;
                            remap[k] = acc_regs_len.*;
                            p.used |= @as(u32, 1) << x.register;
                            acc_net.* += x.net;
                            added = true;
                        }
                        if (added) {
                            for (life.blocks) |b| {
                                const new_id = remap[s.side[b]];
                                if (new_id != 0) acc_side[b] = new_id;
                            }
                        }
                    }
                }
            }

            /// Checks whether register `r` is completely free across block `b`'s header instructions
            /// `[inst_start .. bodyOf(b))`, where single-predecessor split copies keep the outgoing
            /// register alive until `bodyOf(b)`.
            fn isHeaderFree(s: *const Search, r: u5, b: u32) bool {
                const p = &s.plan.placing;
                const row = p.taken[@as(usize, r) * p.chunks ..][0..p.chunks];
                const start_i = s.f.blocks.items[b].inst_start;
                const stop_i = s.f.bodyOf(b);
                for (start_i..stop_i) |i| {
                    const mask = @as(u64, 3) << @intCast(2 * (i % 32));
                    if (row[i / 32] & mask != 0) return false;
                }
                return true;
            }

            /// Accumulates per-block call-save cost for `w` while residing in caller-saved register `r_orig`,
            /// indexed by `life.blocks` order.
            fn callSavesByBlock(s: *Search, w: Id, life: *const Life, r_orig: u5) ![]u64 {
                const p = &s.plan.placing;
                const spans = p.webs.web[w].spans;
                const block_saves = try s.a.alloc(u64, life.blocks.len);
                @memset(block_saves, 0);
                for (life.blocks, 0..) |b, idx| s.place[b] = @intCast(idx);
                defer for (life.blocks) |b| {
                    s.place[b] = NONE;
                };
                var calls = p.crossed(w);
                while (calls.next()) |c| {
                    if ((c.lost >> @intCast(r_orig)) & 1 == 0) continue;
                    const cb = s.plan.alive.home[c.at];
                    const idx = s.place[cb];
                    if (idx == NONE) continue;
                    const price = p.savePrice(w, spans, c);
                    if (price > 0) block_saves[idx] +|= @intCast(price);
                }
                return block_saves;
            }

            /// Evaluates promoting call-heavy connected components of `w` from caller-saved `r_orig`
            /// into a free callee-saved register `r_callee`.
            fn evalCallCallee(
                s: *Search,
                w: Id,
                life: *const Life,
                r_orig: u5,
                r_callee: u5,
                block_saves: []const u64,
            ) FreeEval {
                var out: FreeEval = .{ .net = 0, .kept_mask = @splat(false) };
                _ = s.markFreeBlocks(w, life, r_callee, null);
                const has_saves = for (life.blocks, block_saves) |b, sv| {
                    if (sv != 0 and s.side[b] != 0) break true;
                } else false;
                if (!has_saves) return out;

                const count = s.freeComponents(w, life, r_callee, false);
                if (count == 0) return out;

                var comp_saves: [most_parts + 1]u64 = @splat(0);
                for (life.blocks, block_saves) |b, sv| comp_saves[s.side[b]] +|= sv;

                var edge_cost: [most_parts + 1]i64 = @splat(0);
                var invalid: [most_parts + 1]bool = @splat(false);
                for (life.edges) |e| {
                    const from = s.side[e.from];
                    const to = s.side[e.to];
                    if (from == to) continue;
                    // Full `Plan.cost()` units: reg-reg move (1x) + 2x half-unit critical-edge penalty.
                    const edge_i64: i64 = @intCast(@min(e.often, @as(u64, math.maxInt(i64))));
                    const boundary_cost: i64 = edge_i64 +| (2 *| s.criticalEdgePenalty(e.from, e.to, e.often));
                    if (from != 0) {
                        edge_cost[from] +|= boundary_cost;
                        if (!e.phi and s.f.predsOf(e.to).len == 1 and !s.isHeaderFree(r_callee, e.to)) {
                            invalid[from] = true;
                        }
                    }
                    if (to != 0) edge_cost[to] +|= boundary_cost;
                }

                var total: i64 = 0;
                var picked: usize = 0;
                for (1..count + 1) |k_us| {
                    const k: u16 = @intCast(k_us);
                    if (invalid[k] or comp_saves[k] == 0) continue;
                    const moved = s.moves(w, k, null);
                    const wish_delta = moved[r_callee] -| moved[r_orig];
                    const saves2: i64 = @intCast(@min(2 *| comp_saves[k], @as(u64, Ra.Placing.never - 1)));
                    const comp_net = saves2 -| edge_cost[k] -| wish_delta;
                    if (comp_net <= 0) continue;
                    out.kept_mask[k] = true;
                    total +|= comp_net;
                    picked += 1;
                }
                if (picked == 0) return out;
                if (((s.plan.placing.used >> r_callee) & 1) == 0) total -|= 2 *| @as(i64, Ra.kept_price);
                if (total <= 0) {
                    out.kept_mask = @splat(false);
                    return out;
                }
                out.net = total;
                return out;
            }

            /// Evaluates demoting call-heavy connected components of `w` from caller-saved `r_orig`
            /// to memory. When `include_dormant` is true, zero-use pass-through blocks (`cost == 0`,
            /// such as loop headers/latches, branch diamonds, and dormant unwind pads) bridge adjacent
            /// call blocks; BFS seeds only from `sv > 0` blocks so call-free dormant regions never
            /// consume `most_parts` capacity.
            fn evalCallDemoteWith(
                s: *Search,
                w: Id,
                life: *const Life,
                r_orig: u5,
                block_saves: []const u64,
                include_dormant: bool,
            ) FreeEval {
                var out: FreeEval = .{ .net = 0, .kept_mask = @splat(false) };
                assert(s.of[w] == NONE);
                const unseen = math.maxInt(u16);
                var any_cand = false;
                for (life.blocks, life.inside, block_saves) |b, cost, sv| {
                    const demote = sv > cost or (include_dormant and cost == 0);
                    s.side[b] = if (demote) unseen else 0;
                    if (sv > cost) any_cand = true;
                }
                if (!any_cand) {
                    s.clear(life);
                    return out;
                }
                // Propagate landing-pad mismatches to a fixed point so chained unwind pads stay coupled.
                // Terminates in at most `life.blocks.len` passes because each flip clears a non-zero `s.side` entry.
                var changed = true;
                while (changed) {
                    changed = false;
                    for (life.blocks) |b| {
                        const host = s.callOf(b);
                        if (host != b and (s.side[b] == 0) != (s.side[host] == 0)) {
                            s.side[b] = 0;
                            s.side[host] = 0;
                            changed = true;
                        }
                    }
                }
                var count: u16 = 0;
                for (life.blocks, block_saves) |b, sv| {
                    if (sv == 0 or s.side[b] != unseen) continue;
                    if (count == most_parts) break;
                    count += 1;
                    var len: usize = 1;
                    s.work[0] = b;
                    s.side[b] = count;
                    while (len != 0) {
                        len -= 1;
                        const x = s.work[len];
                        for ([_][]const u32{ s.f.predsOf(x), &s.f.terminator(x).edges() }) |list| {
                            for (list) |y| {
                                if (y == NONE or s.side[y] != unseen) continue;
                                s.side[y] = count;
                                s.work[len] = y;
                                len += 1;
                            }
                        }
                    }
                }
                for (life.blocks) |b| {
                    if (s.side[b] == unseen) s.side[b] = 0;
                    assert(s.side[b] <= count);
                }
                if (count == 0) return out;

                var comp_sum: [most_parts + 1]i64 = @splat(0);
                var comp_saves: [most_parts + 1]u64 = @splat(0);
                for (life.blocks, life.inside, block_saves) |b, cost, sv| {
                    const k = s.side[b];
                    if (k == 0) continue;
                    comp_sum[k] +|= @intCast(@min(cost, @as(u64, math.maxInt(i64))));
                    comp_saves[k] +|= sv;
                }
                for (life.edges) |e| {
                    const from = s.side[e.from];
                    const to = s.side[e.to];
                    if (from == to) continue;
                    if (from != 0) comp_sum[from] +|= s.edgeTransitionCost(e, false, true, s.side[e.home] != from);
                    if (to != 0) comp_sum[to] +|= s.edgeTransitionCost(e, true, false, s.side[e.home] != to);
                }
                const p = &s.plan.placing;
                var comp_move: [most_parts + 1]i64 = @splat(0);
                for (p.wishes[p.first_wish[w]..p.first_wish[w + 1]]) |x| {
                    const k = s.side[x.at];
                    if (k == 0) continue;
                    const r = if (x.other >= webs_.Wish.fixed)
                        x.other - webs_.Wish.fixed
                    else
                        s.registerOf(x.other, x.other_at);
                    if (r >= Ra.MAX_REGS or r == r_orig) continue;
                    comp_move[k] +|= x.often;
                }

                var total: i64 = 0;
                for (1..count + 1) |k_us| {
                    const k: u16 = @intCast(k_us);
                    if (comp_saves[k] == 0) continue;
                    const saves_i64: i64 = @intCast(@min(comp_saves[k], @as(u64, math.maxInt(i64))));
                    const net_k = (2 *| (saves_i64 -| comp_sum[k])) +| comp_move[k];
                    if (net_k <= 0) continue;
                    out.kept_mask[k] = true;
                    total +|= net_k;
                }
                out.net = total;
                return out;
            }

            /// Evaluates demoting dormant call-heavy connected components of `w` from caller-saved
            /// `r_orig` to memory, choosing the higher-net cut between tight call blocks (`sv > cost`)
            /// and dormant-bridged regions (`sv > cost or cost == 0`), leaving `s.side` populated for
            /// the winning cut when `net > 0`.
            fn evalCallDemote(
                s: *Search,
                w: Id,
                life: *const Life,
                r_orig: u5,
                block_saves: []const u64,
            ) FreeEval {
                const tight = s.evalCallDemoteWith(w, life, r_orig, block_saves, false);
                s.clear(life);
                const bridged = s.evalCallDemoteWith(w, life, r_orig, block_saves, true);
                if (bridged.net > tight.net) return bridged;
                s.clear(life);
                if (tight.net <= 0) return tight;
                return s.evalCallDemoteWith(w, life, r_orig, block_saves, false);
            }

            fn commitCallSplit(
                s: *Search,
                w: Id,
                life: *const Life,
                r_orig: u5,
                r_callee: ?u5,
                block_saves: []const u64,
            ) !void {
                const p = &s.plan.placing;
                const side = try s.a.alloc(u16, s.f.blocks.items.len);
                @memset(side, 0);
                defer s.clear(life);
                if (r_callee) |rc| {
                    const eval = s.evalCallCallee(w, life, r_orig, rc, block_saves);
                    assert(eval.net > 0);
                    var any_orig = false;
                    var any_callee = false;
                    for (life.blocks) |b| {
                        const k = s.side[b];
                        if (k != 0 and eval.kept_mask[k]) {
                            side[b] = 2;
                            any_callee = true;
                        } else {
                            side[b] = 1;
                            any_orig = true;
                        }
                    }
                    assert(any_callee);
                    s.clearOwnerBits(w, r_orig, p.webs.web[w].spans);
                    if (!any_orig) {
                        for (life.blocks) |b| side[b] = 1;
                        try s.commit(.{ .web = w, .side = side, .registers = try s.a.dupe(u5, &.{rc}) });
                    } else {
                        try s.commit(.{ .web = w, .side = side, .registers = try s.a.dupe(u5, &.{ r_orig, rc }) });
                    }
                } else {
                    const eval = s.evalCallDemote(w, life, r_orig, block_saves);
                    assert(eval.net > 0);
                    for (life.blocks) |b| {
                        const k = s.side[b];
                        side[b] = if (k != 0 and eval.kept_mask[k]) 0 else 1;
                    }
                    s.clearOwnerBits(w, r_orig, p.webs.web[w].spans);
                    try s.commit(.{ .web = w, .side = side, .registers = try s.a.dupe(u5, &.{r_orig}) });
                }
            }

            /// Splits a caller-saved register web with heavy call-save traffic, choosing the better of:
            /// 1. Promoting call-heavy sub-regions into a free callee-saved register (2-register cut), or
            /// 2. Demoting dormant multi-call sub-regions to memory (1-register cut),
            /// vacating `r_orig` in those sub-regions so subsequent `fill` passes can reuse it.
            fn splitCalls(s: *Search, w: Id) !void {
                if (s.steps >= most_call_split_steps or s.of[w] != NONE or !s.words(w, false)) return;
                const p = &s.plan.placing;
                const loc = s.plan.at(w);
                assert(loc.tag == .reg);
                assert(loc.val < Ra.MAX_REGS);
                const r_orig: u5 = @intCast(loc.val);
                const life = try s.lifeOf(w);
                const block_saves = try s.callSavesByBlock(w, life, r_orig);
                const step_limit = @min(most_call_split_steps, s.steps +| per_web_call_steps);

                var best_callee: ?u5 = null;
                var best_callee_net: i64 = 0;
                for (p.kept) |r_callee| {
                    if (s.steps >= step_limit) break;
                    if (!p.allowed(r_callee)) continue;
                    s.steps += 1;
                    defer s.clear(life);
                    const eval = s.evalCallCallee(w, life, r_orig, r_callee, block_saves);
                    if (eval.net > best_callee_net) {
                        best_callee_net = eval.net;
                        best_callee = r_callee;
                    }
                }

                var demote_net: i64 = 0;
                if (s.steps < step_limit) {
                    s.steps += 1;
                    defer s.clear(life);
                    const demote_eval = s.evalCallDemote(w, life, r_orig, block_saves);
                    demote_net = demote_eval.net;
                }

                if (best_callee_net <= 0 and demote_net <= 0) return;
                const chosen_callee: ?u5 = if (best_callee_net >= demote_net) best_callee else null;
                try s.commitCallSplit(w, life, r_orig, chosen_callee, block_saves);
            }

            const max_free_rounds: usize = 4;

            /// Populates `s.side` with `unseen` for uncovered blocks of `life` where register `r`
            /// has zero interference with `w`'s spans, coupling unwind landing pads with their call
            /// blocks and preserving `Edit.name`'s `kept` invariant against `existing_side`.
            /// Returns whether at least one block with `life.inside > 0` remains.
            fn markFreeBlocks(
                s: *Search,
                w: Id,
                life: *const Life,
                r: u5,
                existing_side: ?[]const u16,
            ) bool {
                const unseen = math.maxInt(u16);
                const p = &s.plan.placing;
                const f = s.f;
                const home = s.plan.alive.home;
                const row = p.taken[@as(usize, r) * p.chunks ..][0..p.chunks];
                for (life.blocks) |b| {
                    const host = s.callOf(b);
                    const keep = !s.plan.cold[host] and (existing_side == null or existing_side.?[b] == 0);
                    s.side[b] = if (keep) unseen else 0;
                }
                for (p.webs.web[w].spans) |sp| {
                    var clash = sp.bits & row[sp.chunk];
                    if (clash == 0) continue;
                    const from = 32 * @as(usize, sp.chunk);
                    while (clash != 0) {
                        const i = from + @ctz(clash) / 2;
                        const b = home[@min(i, home.len - 1)];
                        s.side[b] = 0;
                        const end = f.blocks.items[b].inst_end - from;
                        clash = if (end >= 32) 0 else clash & (@as(u64, math.maxInt(u64)) << @intCast(2 * end));
                    }
                }
                // Propagate landing-pad mismatches to a fixed point so chained unwind pads stay coupled.
                // Terminates in at most `life.blocks.len` passes because each flip clears a non-zero `s.side` entry.
                var changed = true;
                while (changed) {
                    changed = false;
                    for (life.blocks) |b| {
                        const host = s.callOf(b);
                        if (host != b and (s.side[b] == 0) != (s.side[host] == 0)) {
                            s.side[b] = 0;
                            s.side[host] = 0;
                            changed = true;
                        }
                    }
                }
                if (existing_side) |ex| {
                    var cleared_any = false;
                    for (life.edges) |e| {
                        if (ex[e.to] != 0 and s.side[e.home] == unseen) {
                            s.side[e.home] = 0;
                            cleared_any = true;
                        }
                    }
                    if (cleared_any) {
                        for (life.blocks) |b| {
                            if (s.side[b] == unseen and s.side[s.callOf(b)] == 0) s.side[b] = 0;
                        }
                    }
                }
                for (life.blocks, life.inside) |b, cost| {
                    if (cost != 0 and s.side[b] == unseen) return true;
                }
                return false;
            }

            /// Connected-component BFS over blocks currently marked `unseen` in `s.side`, optionally
            /// excluding blocks where `w` crosses a call that clobbers `r`.
            fn freeComponents(s: *Search, w: Id, life: *const Life, r: u5, skip_clobber: bool) u16 {
                const f = s.f;
                const unseen = math.maxInt(u16);
                if (skip_clobber) {
                    for (life.blocks) |b| {
                        if (s.side[b] == unseen and s.crossesClobberIn(w, s.callOf(b), r)) s.side[b] = 0;
                    }
                }
                var count: u16 = 0;
                for (life.blocks) |b| {
                    if (s.side[b] != unseen) continue;
                    if (count == most_parts) {
                        for (life.blocks) |rem| {
                            if (s.side[rem] == unseen) s.side[rem] = 0;
                        }
                        break;
                    }
                    count += 1;
                    var len: usize = 1;
                    s.work[0] = b;
                    s.side[b] = count;
                    while (len != 0) {
                        len -= 1;
                        const x = s.work[len];
                        for ([_][]const u32{ f.predsOf(x), &f.terminator(x).edges() }) |list| {
                            for (list) |y| {
                                if (y == NONE or s.side[y] != unseen) continue;
                                s.side[y] = count;
                                s.work[len] = y;
                                len += 1;
                            }
                        }
                    }
                }
                for (life.blocks) |b| assert(s.side[b] <= count);
                return count;
            }

            const FreeEval = struct {
                net: i64,
                kept_mask: [most_parts + 1]bool,
            };

            const FreePick = struct {
                reg: u5,
                skip_clobber: bool,
                is_kept: bool,
                net: i64,
            };

            /// Evaluates all free connected components of `s.side` for register `r`, amortizing any
            /// one-time callee-saved opening cost (`kept_price`) across all profitable components.
            fn evalFreeReg(
                s: *Search,
                w: Id,
                life: *const Life,
                r: u5,
                is_kept: bool,
                count: u16,
                existing_side: ?[]const u16,
                max_new_parts: usize,
            ) !FreeEval {
                var out: FreeEval = .{ .net = 0, .kept_mask = @splat(false) };
                if (count == 0 or max_new_parts == 0) return out;
                const p = &s.plan.placing;
                var sums_buf: [most_parts + 1]i64 = undefined;
                var order_buf: [most_parts]u16 = undefined;
                const sums = s.gainsFor(life, count, existing_side, &sums_buf);
                const order = positiveOrder(sums, &order_buf);
                if (order.len == 0) return out;
                const comp_spans = try s.collectSpans(w, life, count, existing_side);
                const needs_open = is_kept and ((p.used >> r) & 1) == 0;
                const saved_used = p.used;
                // Temporarily treat `r` as open so `prices()` returns call-save cost alone;
                // we subtract the one-time callee-saved opening price once across all kept components.
                if (needs_open) p.used |= @as(u32, 1) << r;
                defer p.used = saved_used;

                var total: i64 = 0;
                var picked: usize = 0;
                for (order) |k| {
                    if (picked >= max_new_parts) break;
                    const spans = comp_spans.of(k);
                    if (spans.len == 0 or !p.free(r, spans)) continue;
                    const costs = p.prices(w, spans);
                    if (costs[r] >= sums[k]) continue;
                    const moved = s.moves(w, k, null);
                    const net = (2 *| (sums[k] -| costs[r])) -| moved[r];
                    if (net <= 0) continue;
                    out.kept_mask[k] = true;
                    total +|= net;
                    picked += 1;
                }
                if (picked == 0) return out;
                if (needs_open) total -|= 2 *| @as(i64, Ra.kept_price);
                if (total <= 0) {
                    out.kept_mask = @splat(false);
                    return out;
                }
                out.net = total;
                return out;
            }

            fn bestFreeReg(
                s: *Search,
                w: Id,
                life: *const Life,
                has_calls: bool,
                step_limit: u32,
                existing: ?[]const u16,
                tried_regs: u32,
                max_new: usize,
            ) !?FreePick {
                const p = &s.plan.placing;
                var best: ?FreePick = null;
                for ([_][]const u5{ p.pool, p.kept }, 0..) |pool, pool_idx| {
                    const is_kept = pool_idx == 1;
                    for (pool) |r| {
                        if (s.steps >= step_limit) break;
                        if (!p.allowed(r) or (tried_regs >> r) & 1 != 0) continue;
                        s.steps += 1;
                        defer s.clear(life);
                        if (!s.markFreeBlocks(w, life, r, existing)) continue;
                        const has_r_clobber = !is_kept and has_calls and blk: {
                            for (life.blocks) |b| {
                                if (s.side[b] != 0 and s.crossesClobberIn(w, s.callOf(b), r)) break :blk true;
                            }
                            break :blk false;
                        };
                        const count0 = s.freeComponents(w, life, r, false);
                        const eval0 = try s.evalFreeReg(w, life, r, is_kept, count0, existing, max_new);
                        if (eval0.net > (if (best) |b| b.net else 0)) {
                            best = .{ .reg = r, .skip_clobber = false, .is_kept = is_kept, .net = eval0.net };
                        }
                        if (has_r_clobber and s.steps < step_limit) {
                            s.steps += 1;
                            s.clear(life);
                            if (s.markFreeBlocks(w, life, r, existing)) {
                                const count1 = s.freeComponents(w, life, r, true);
                                const eval1 = try s.evalFreeReg(w, life, r, is_kept, count1, existing, max_new);
                                if (eval1.net > (if (best) |b| b.net else 0)) {
                                    best = .{ .reg = r, .skip_clobber = true, .is_kept = is_kept, .net = eval1.net };
                                }
                            }
                        }
                    }
                }
                return best;
            }

            /// Augments `acc_side` / `acc_regs` with per-register free-block connected components.
            /// Unlike frequency thresholds (`parts`) and whole-loop slices (`loopParts`), this finds
            /// hot sub-regions (e.g., fast paths around busy sibling arms or IPRA-preserving call-free
            /// regions) where a specific register `r` is already completely free.
            fn fillFree(
                s: *Search,
                w: Id,
                life: *const Life,
                has_calls: bool,
                step_limit: u32,
                acc_side: []u16,
                acc_regs: *[most_parts]u5,
                acc_regs_len: *u16,
                acc_net: *i64,
            ) !void {
                const p = &s.plan.placing;
                const saved_used = p.used;
                defer p.used = saved_used;
                for (acc_regs[0..acc_regs_len.*]) |r| p.used |= @as(u32, 1) << r;

                var tried_regs: u32 = 0;
                for (0..max_free_rounds) |_| {
                    if (s.steps >= step_limit or acc_regs_len.* >= most_parts) break;
                    const existing: ?[]const u16 = if (acc_regs_len.* != 0) acc_side else null;
                    const has_uncovered = for (life.blocks, life.inside) |b, cost| {
                        if (cost != 0 and !s.plan.cold[b] and (existing == null or existing.?[b] == 0)) break true;
                    } else false;
                    if (!has_uncovered) break;

                    const max_new = most_parts - acc_regs_len.*;
                    const pick = try s.bestFreeReg(w, life, has_calls, step_limit, existing, tried_regs, max_new) orelse
                        break;
                    tried_regs |= @as(u32, 1) << pick.reg;
                    defer s.clear(life);
                    const ok = s.markFreeBlocks(w, life, pick.reg, existing);
                    assert(ok);
                    const count = s.freeComponents(w, life, pick.reg, pick.skip_clobber);
                    const eval = try s.evalFreeReg(w, life, pick.reg, pick.is_kept, count, existing, max_new);
                    if (eval.net <= 0) break;
                    var remap: [most_parts + 1]u16 = @splat(0);
                    var added = false;
                    for (1..count + 1) |k| {
                        if (!eval.kept_mask[k]) continue;
                        assert(acc_regs_len.* < most_parts);
                        acc_regs[acc_regs_len.*] = pick.reg;
                        acc_regs_len.* += 1;
                        remap[k] = acc_regs_len.*;
                        added = true;
                    }
                    if (!added) break;
                    p.used |= @as(u32, 1) << pick.reg;
                    acc_net.* +|= eval.net;
                    for (life.blocks) |b| {
                        const new_id = remap[s.side[b]];
                        if (new_id != 0) acc_side[b] = new_id;
                    }
                }
            }

            /// Puts `w` into registers that nobody has, where that saves something.
            fn fill(s: *Search, w: Id) !void {
                if (s.steps >= most_fill_steps or !s.words(w, false)) return;
                const step_limit = @min(most_fill_steps, s.steps +| per_web_fill_steps);
                const life = try s.lifeOf(w);
                var calls = s.plan.placing.crossed(w);
                const has_calls = calls.next() != null;
                var buffer: [most_limits]u32 = undefined;
                const limits = s.limitsOf(life, &buffer);
                var sums_buf: [most_parts + 1]i64 = undefined;
                var order_buf: [most_parts]u16 = undefined;
                var best_regs: [most_parts]u5 = undefined;
                var best_regs_len: u16 = 0;
                var most: i64 = 0;
                const p = &s.plan.placing;
                const saved_used = p.used;
                for ([_]bool{ false, true }) |skip_calls| {
                    if (skip_calls and !has_calls) continue;
                    for (limits) |limit| {
                        if (s.steps >= step_limit) break;
                        if (skip_calls and !s.limitCrossesCall(w, life, limit)) continue;
                        s.steps += 1;
                        defer s.clear(life);
                        defer p.used = saved_used;
                        const count = try s.parts(w, life, limit, skip_calls);
                        if (count == 0) continue;
                        const sums = s.gains(life, count, &sums_buf);
                        const order = positiveOrder(sums, &order_buf);
                        if (order.len == 0) continue;
                        const comp_spans = try s.collectSpans(w, life, count, null);
                        var registers: [most_parts]u5 = undefined;
                        var drop: [most_parts + 1]bool = @splat(true);
                        var net: i64 = 0;
                        for (order) |k| {
                            if (s.steps >= step_limit) break;
                            const spans = comp_spans.of(k);
                            if (spans.len == 0) continue;
                            s.steps += 1;
                            const x = s.offer(w, k, spans, sums[k]) orelse continue;
                            registers[k - 1] = x.register;
                            drop[k] = false;
                            p.used |= @as(u32, 1) << x.register;
                            net += x.net;
                        }
                        if (net <= most) continue;
                        most = net;
                        // Compact accepted components so `commit()` only scans kept sides.
                        var remap: [most_parts + 1]u16 = undefined;
                        remap[0] = 0;
                        var kept_count: u16 = 0;
                        for (1..count + 1) |k| {
                            if (drop[k]) {
                                remap[k] = 0;
                            } else {
                                best_regs[kept_count] = registers[k - 1];
                                kept_count += 1;
                                remap[k] = kept_count;
                            }
                        }
                        assert(kept_count > 0);
                        best_regs_len = kept_count;
                        for (life.blocks) |b| s.side[b] = remap[s.side[b]];
                        @memcpy(s.best_side, s.side);
                    }
                }
                if (s.max_depth > 0 and s.steps < step_limit) {
                    const had_global = best_regs_len != 0;
                    if (!had_global) @memset(s.best_side, 0);
                    try s.fillLoops(w, life, has_calls, step_limit, s.best_side, &best_regs, &best_regs_len, &most);
                    if (had_global and s.steps < step_limit) {
                        var loop_regs: [most_parts]u5 = undefined;
                        var loop_regs_len: u16 = 0;
                        var loop_net: i64 = 0;
                        try s.fillLoops(
                            w,
                            life,
                            has_calls,
                            step_limit,
                            s.scratch_side,
                            &loop_regs,
                            &loop_regs_len,
                            &loop_net,
                        );
                        if (loop_net > most) {
                            most = loop_net;
                            best_regs_len = loop_regs_len;
                            @memcpy(best_regs[0..loop_regs_len], loop_regs[0..loop_regs_len]);
                            @memcpy(s.best_side, s.scratch_side);
                        }
                        for (life.blocks) |b| s.scratch_side[b] = 0;
                    }
                }
                if (s.steps < step_limit) {
                    const had_prior = best_regs_len != 0;
                    if (!had_prior) @memset(s.best_side, 0);
                    try s.fillFree(w, life, has_calls, step_limit, s.best_side, &best_regs, &best_regs_len, &most);
                    if (had_prior and s.steps < step_limit) {
                        var free_regs: [most_parts]u5 = undefined;
                        var free_regs_len: u16 = 0;
                        var free_net: i64 = 0;
                        try s.fillFree(
                            w,
                            life,
                            has_calls,
                            step_limit,
                            s.scratch_side,
                            &free_regs,
                            &free_regs_len,
                            &free_net,
                        );
                        if (free_net > most) {
                            most = free_net;
                            best_regs_len = free_regs_len;
                            @memcpy(best_regs[0..free_regs_len], free_regs[0..free_regs_len]);
                            @memcpy(s.best_side, s.scratch_side);
                        }
                        for (life.blocks) |b| s.scratch_side[b] = 0;
                    }
                }
                if (best_regs_len == 0) return;
                try s.commit(.{
                    .web = w,
                    .side = try s.a.dupe(u16, s.best_side),
                    .registers = try s.a.dupe(u5, best_regs[0..best_regs_len]),
                });
            }

            /// Re-evaluates `cut` under the current `p.used` mask so `take()` compares candidate thefts
            /// apples-to-apples against an existing `fill()` cut without stale callee-save opening cost.
            fn cutNet(s: *Search, cut: *const Cut, life: *const Life) !i64 {
                @memcpy(s.side, cut.side);
                defer @memset(s.side, 0);
                const prev_used = s.plan.placing.used;
                defer s.plan.placing.used = prev_used;
                var sums_buf: [most_parts + 1]i64 = undefined;
                const sums = s.gains(life, @intCast(cut.registers.len), &sums_buf);
                var total: i64 = 0;
                for (cut.registers, 1..) |r, k| {
                    const spans = try s.spansOf(cut.web, life, @intCast(k));
                    const costs = s.plan.placing.prices(cut.web, spans);
                    const moved = s.moves(cut.web, @intCast(k), null);
                    total += 2 * (sums[k] - costs[r]) - moved[r];
                    s.plan.placing.used |= @as(u32, 1) << r;
                }
                return total;
            }

            /// Drops zero-use register blocks from an evicted victim's cut whenever moving them to memory
            /// strictly reduces transition traffic (for example, an unused bridge block between two evicted
            /// regions that would otherwise reload on entry and immediately store back on exit).
            /// Indexed by incident edges and bounded by `max_prune_steps` so worst-case work stays linear.
            fn pruneVictimSide(s: *Search, side: []u16, life: *const Life) !void {
                const nb = life.blocks.len;
                const ne = life.edges.len;
                if (nb == 0 or ne == 0) return;
                for (life.blocks, 0..) |b, idx| s.place[b] = @intCast(idx);
                defer for (life.blocks) |b| {
                    s.place[b] = NONE;
                };
                try s.prune_is_home.resize(s.a, nb);
                const is_home = s.prune_is_home.items;
                @memset(is_home, false);
                try s.prune_edge_first.resize(s.a, nb + 2);
                const edge_first = s.prune_edge_first.items;
                @memset(edge_first, 0);
                for (life.edges) |e| {
                    if (s.place[e.home] != NONE) is_home[s.place[e.home]] = true;
                    edge_first[s.place[e.from] + 2] += 1;
                    if (e.to != e.from) edge_first[s.place[e.to] + 2] += 1;
                }
                for (1..edge_first.len) |i| edge_first[i] += edge_first[i - 1];
                try s.prune_adj.resize(s.a, edge_first[nb + 1]);
                const adj = s.prune_adj.items;
                for (life.edges, 0..) |e, ei| {
                    const fi = s.place[e.from];
                    adj[edge_first[fi + 1]] = @intCast(ei);
                    edge_first[fi + 1] += 1;
                    if (e.to != e.from) {
                        const ti = s.place[e.to];
                        adj[edge_first[ti + 1]] = @intCast(ei);
                        edge_first[ti + 1] += 1;
                    }
                }
                try s.prune_queued.resize(s.a, nb);
                const queued = s.prune_queued.items;
                @memset(queued, false);
                var work_len: usize = 0;
                for (life.blocks, life.inside, 0..) |b, cost, idx| {
                    if (side[b] == 0 or cost != 0 or is_home[idx]) continue;
                    if (s.callOf(b) != b or s.f.terminator(b).op == .unwind) continue;
                    queued[idx] = true;
                    s.work[work_len] = @intCast(idx);
                    work_len += 1;
                }
                var prune_steps: u32 = 0;
                while (work_len != 0 and prune_steps < max_prune_steps) {
                    prune_steps += 1;
                    work_len -= 1;
                    const idx = s.work[work_len];
                    queued[idx] = false;
                    const b = life.blocks[idx];
                    if (side[b] == 0) continue;
                    var delta: i64 = 0;
                    const inc = adj[edge_first[idx]..edge_first[idx + 1]];
                    for (inc) |ei| {
                        const e = life.edges[ei];
                        const from0 = side[e.from] != 0;
                        const to0 = side[e.to] != 0;
                        const home = side[e.home] != 0;
                        const from1 = from0 and e.from != b;
                        const to1 = to0 and e.to != b;
                        delta += s.edgeTransitionCost(e, from1, to1, home) -
                            s.edgeTransitionCost(e, from0, to0, home);
                    }
                    if (delta >= 0) continue;
                    side[b] = 0;
                    for (inc) |ei| {
                        const e = life.edges[ei];
                        const other = if (e.from == b) e.to else e.from;
                        const oidx = s.place[other];
                        if (side[other] == 0 or life.inside[oidx] != 0 or is_home[oidx] or queued[oidx]) continue;
                        if (s.callOf(other) != other or s.f.terminator(other).op == .unwind) continue;
                        queued[oidx] = true;
                        s.work[work_len] = oidx;
                        work_len += 1;
                    }
                }
            }

            fn toggleCut(s: *Search, cut: *const Cut, life: *const Life, set: bool) !void {
                @memcpy(s.side, cut.side);
                defer @memset(s.side, 0);
                for (cut.registers, 1..) |r, k| {
                    const spans = try s.spansOf(cut.web, life, @intCast(k));
                    if (set) {
                        try s.addOwnerBits(cut.web, r, spans);
                    } else {
                        s.clearOwnerBits(cut.web, r, spans);
                    }
                }
            }

            /// Records `spans` as occupied by `web` in register `reg` and marks `p.taken`. Maintains
            /// at most one `ChunkOwner` node per `(reg, chunk, web)` so repeated updates never duplicate nodes.
            fn addOwnerBits(s: *Search, web: Id, reg: u5, spans: []const Span) !void {
                assert(reg < Ra.MAX_REGS);
                const p = &s.plan.placing;
                const chunks = p.chunks;
                const base = @as(usize, reg) * chunks;
                for (spans) |sp| {
                    assert(sp.chunk < chunks);
                    p.taken[base + sp.chunk] |= sp.bits;
                    var cur = s.chunk_owner_head[base + sp.chunk];
                    while (cur != NONE) {
                        const node = &s.chunk_owners.items[cur];
                        if (node.web == web) {
                            node.bits |= sp.bits;
                            break;
                        }
                        cur = node.next;
                    } else {
                        const idx: u32 = @intCast(s.chunk_owners.items.len);
                        try s.chunk_owners.append(s.a, .{
                            .web = web,
                            .bits = sp.bits,
                            .next = s.chunk_owner_head[base + sp.chunk],
                        });
                        s.chunk_owner_head[base + sp.chunk] = idx;
                    }
                }
            }

            /// Clears `web`'s bits in `(reg, sp.chunk)` and recomputes `p.taken[base + sp.chunk]` from
            /// all remaining owners in that chunk bucket so shared transition header bits are never lost.
            fn clearOwnerBits(s: *Search, web: Id, reg: u5, spans: []const Span) void {
                assert(reg < Ra.MAX_REGS);
                const p = &s.plan.placing;
                const chunks = p.chunks;
                const base = @as(usize, reg) * chunks;
                for (spans) |sp| {
                    assert(sp.chunk < chunks);
                    var union_bits: u64 = 0;
                    var cur = s.chunk_owner_head[base + sp.chunk];
                    while (cur != NONE) {
                        const node = &s.chunk_owners.items[cur];
                        if (node.web == web) node.bits = 0;
                        union_bits |= node.bits;
                        cur = node.next;
                    }
                    p.taken[base + sp.chunk] = union_bits;
                }
            }

            fn commit(s: *Search, cut: Cut) !void {
                assert(s.of[cut.web] == NONE);
                assert((s.cuts.items.len + 1) * s.f.blocks.items.len <= most_places);
                const life = try s.lifeOf(cut.web);
                const p = &s.plan.placing;
                @memcpy(s.side, cut.side);
                defer @memset(s.side, 0);
                var stored = cut;
                for (cut.registers, 1..) |r, k| {
                    const spans = try s.spansOf(cut.web, life, @intCast(k));
                    if (spans.len == 0) continue;
                    if (cut.registers.len == 1) {
                        stored.active = try s.a.dupe(Span, spans);
                        stored.active_cap = stored.active.len;
                    }
                    p.used |= @as(u32, 1) << r;
                    try s.addOwnerBits(stored.web, r, spans);
                }
                s.of[cut.web] = @intCast(s.cuts.items.len);
                try s.cuts.append(s.a, stored);
            }

            /// Evicts all victims in `x` from the blocks marked non-zero in `s.best_side`.
            fn evictVictims(s: *Search, x: Theft) !void {
                const p = &s.plan.placing;
                assert(p.allowed(x.register));
                for (x.victims[0..x.count]) |v| {
                    const theirs = try s.lifeOf(v);
                    if (s.of[v] != NONE) {
                        const cut = &s.cuts.items[s.of[v]];
                        assert(cut.registers.len == 1);
                        assert(cut.registers[0] == x.register);
                        s.clearOwnerBits(v, x.register, cut.active);
                        for (theirs.blocks) |b| {
                            if (s.best_side[b] != 0) cut.side[b] = 0;
                        }
                        try s.pruneVictimSide(cut.side, theirs);
                        @memcpy(s.side, cut.side);
                        defer @memset(s.side, 0);
                        const spans = try s.spansOf(v, theirs, 1);
                        if (spans.len <= cut.active_cap) {
                            const buf = cut.active.ptr[0..spans.len];
                            @memcpy(buf, spans);
                            cut.active = buf;
                        } else {
                            cut.active = try s.a.dupe(Span, spans);
                            cut.active_cap = cut.active.len;
                        }
                        try s.addOwnerBits(v, x.register, cut.active);
                    } else {
                        const side = try s.a.alloc(u16, s.f.blocks.items.len);
                        @memset(side, 0);
                        for (theirs.blocks) |b| side[b] = @intFromBool(s.best_side[b] == 0);
                        try s.pruneVictimSide(side, theirs);
                        s.clearOwnerBits(v, x.register, p.webs.web[v].spans);
                        try s.commit(.{ .web = v, .side = side, .registers = try s.a.dupe(u5, &.{x.register}) });
                    }
                }
            }

            /// Appends a newly stolen loop component (marked in `s.best_side`) to `w`'s cut,
            /// creating a new cut if `w` does not have one yet. Uses the already-validated `spans`
            /// slice directly so `p.taken` stays exact even if another component in the same pass
            /// promotes `w`'s defining block.
            fn appendToCut(s: *Search, w: Id, life: *const Life, spans: []const Span, reg: u5) !void {
                const p = &s.plan.placing;
                if (s.of[w] == NONE) {
                    assert((s.cuts.items.len + 1) * s.f.blocks.items.len <= most_places);
                    const active = try s.a.dupe(Span, spans);
                    s.of[w] = @intCast(s.cuts.items.len);
                    try s.cuts.append(s.a, .{
                        .web = w,
                        .side = try s.a.dupe(u16, s.best_side),
                        .registers = try s.a.dupe(u5, &.{reg}),
                        .active = active,
                        .active_cap = active.len,
                    });
                    p.used |= @as(u32, 1) << reg;
                    try s.addOwnerBits(w, reg, active);
                    return;
                }
                const cut = &s.cuts.items[s.of[w]];
                assert(cut.registers.len < most_parts);
                const new_id: u16 = @intCast(cut.registers.len + 1);
                const new_regs = try s.a.alloc(u5, new_id);
                @memcpy(new_regs[0..cut.registers.len], cut.registers);
                new_regs[cut.registers.len] = reg;
                cut.registers = new_regs;
                cut.active = &.{};
                cut.active_cap = 0;
                for (life.blocks) |b| {
                    if (s.best_side[b] != 0) cut.side[b] = new_id;
                }
                p.used |= @as(u32, 1) << reg;
                try s.addOwnerBits(w, reg, spans);
            }

            /// Augments `w` by independently evicting dormant occupants in each remaining uncovered
            /// natural loop (`d = 1..max_depth`), keeping all previously promoted sibling loops intact.
            fn takeLoops(s: *Search, w: Id, life: *const Life, has_calls: bool, step_limit: u32) !void {
                const has_uncovered_loop = blk: {
                    const ex: ?[]const u16 = if (s.of[w] != NONE) s.cuts.items[s.of[w]].side else null;
                    for (life.blocks, life.inside) |b, cost| {
                        if (cost != 0 and !s.plan.cold[b] and s.plan.depth[b] != 0 and
                            (ex == null or ex.?[b] == 0))
                        {
                            break :blk true;
                        }
                    }
                    break :blk false;
                };
                if (!has_uncovered_loop) return;
                const max_d = s.lifeMaxDepth(life);
                if (max_d == 0) return;
                var sums_buf: [most_parts + 1]i64 = undefined;
                var order_buf: [most_parts]u16 = undefined;
                for ([_]bool{ false, true }) |skip_calls| {
                    if (skip_calls and !has_calls) continue;
                    var d: u32 = 1;
                    while (d <= max_d and s.steps < step_limit) : (d += 1) {
                        if (s.of[w] != NONE and s.cuts.items[s.of[w]].registers.len >= most_parts) return;
                        s.steps += 1;
                        defer s.clear(life);
                        const existing: ?[]const u16 = if (s.of[w] != NONE) s.cuts.items[s.of[w]].side else null;
                        const count = s.loopParts(w, life, d, skip_calls, existing);
                        if (count == 0) continue;
                        const sums = s.gainsFor(life, count, existing, &sums_buf);
                        const order = positiveOrder(sums, &order_buf);
                        if (order.len == 0) continue;
                        const comp_spans = try s.collectSpans(w, life, count, existing);
                        for (life.blocks) |b| s.scratch_side[b] = s.side[b];
                        defer for (life.blocks) |b| {
                            s.scratch_side[b] = 0;
                        };
                        for (order) |k| {
                            if (s.steps >= step_limit) break;
                            if (s.of[w] != NONE and s.cuts.items[s.of[w]].registers.len >= most_parts) break;
                            if (s.of[w] == NONE and !s.words(w, false)) break;
                            const spans = comp_spans.of(k);
                            if (spans.len == 0) continue;
                            s.steps += 1;
                            const found = try s.theftWithSpans(w, k, spans, sums[k], 0, false) orelse continue;
                            for (s.best_side, s.scratch_side) |*to, from| to.* = @intFromBool(from == k);
                            try s.evictVictims(found);
                            try s.appendToCut(w, life, spans, found.register);
                            s.took_any = true;
                            for (life.blocks) |b| s.side[b] = s.scratch_side[b];
                        }
                    }
                }
            }

            /// Takes registers from dormant occupants for uncovered natural loops first (so sibling and
            /// sequential loops each pick their own cheapest victim), then falls back to `takeGlobal`
            /// when `takeLoops` did not evict victims for `w` (non-loop regions or single-component
            /// `fill()` cuts that can expand outward).
            fn take(s: *Search, w: Id) !void {
                if (s.steps >= most_take_steps or !s.words(w, false)) return;
                const life = try s.lifeOf(w);
                var calls = s.plan.placing.crossed(w);
                const has_calls = calls.next() != null;
                const prev_cut = s.of[w];
                const prev_regs_len: usize = if (prev_cut != NONE) s.cuts.items[prev_cut].registers.len else 0;
                if (s.max_depth > 0) {
                    const loop_limit = @min(most_take_steps, s.steps +| per_web_take_steps);
                    try s.takeLoops(w, life, has_calls, loop_limit);
                }
                const cur_cut = s.of[w];
                const loops_added = (cur_cut != prev_cut) or
                    (cur_cut != NONE and s.cuts.items[cur_cut].registers.len != prev_regs_len);
                if (!loops_added and s.steps < most_take_steps and
                    (cur_cut == NONE or s.cuts.items[cur_cut].registers.len == 1))
                {
                    const global_limit = @min(most_take_steps, s.steps +| (per_web_take_steps / 2));
                    try s.takeGlobal(w, life, has_calls, global_limit);
                }
            }

            fn takeGlobal(s: *Search, w: Id, life: *const Life, has_calls: bool, step_limit: u32) !void {
                const prev_cut = s.of[w];
                const saved_used = s.plan.placing.used;
                const min_net: i64 = if (prev_cut != NONE) blk: {
                    const cut = &s.cuts.items[prev_cut];
                    const has_uncovered = for (life.blocks, life.inside) |b, cost| {
                        if (cost != 0 and !s.plan.cold[b] and cut.side[b] == 0) break true;
                    } else false;
                    if (!has_uncovered) return;
                    try s.toggleCut(cut, life, false);
                    // Clear `used` bits for registers left completely empty after removing `cut`,
                    // so `cutNet` and `theft` price callee-saved opening symmetrically.
                    const p = &s.plan.placing;
                    for (cut.registers) |r| {
                        const row = p.taken[@as(usize, r) * p.chunks ..][0..p.chunks];
                        const any_busy = for (row) |bits| {
                            if (bits != 0) break true;
                        } else false;
                        if (!any_busy) p.used &= ~(@as(u32, 1) << r);
                    }
                    s.of[w] = NONE;
                    const base_net = try s.cutNet(cut, life);
                    break :blk @max(0, base_net);
                } else 0;
                defer if (prev_cut != NONE) {
                    s.of[w] = prev_cut;
                };
                var buffer: [most_limits]u32 = undefined;
                const limits = s.limitsOf(life, &buffer);
                var sums_buf: [most_parts + 1]i64 = undefined;
                var order_buf: [most_parts]u16 = undefined;
                var best: ?Theft = null;
                for ([_]bool{ false, true }) |skip_calls| {
                    if (skip_calls and !has_calls) continue;
                    for (limits) |limit| {
                        if (s.steps >= step_limit) break;
                        if (skip_calls and !s.limitCrossesCall(w, life, limit)) continue;
                        s.steps += 1;
                        defer s.clear(life);
                        const count = try s.parts(w, life, limit, skip_calls);
                        if (count == 0) continue;
                        const sums = s.gains(life, count, &sums_buf);
                        const order = positiveOrder(sums, &order_buf);
                        if (order.len == 0) continue;
                        const comp_spans = try s.collectSpans(w, life, count, null);
                        for (order) |k| {
                            if (s.steps >= step_limit) break;
                            const spans = comp_spans.of(k);
                            if (spans.len == 0) continue;
                            s.steps += 1;
                            const net = if (best) |b| b.net else min_net;
                            const found = try s.theftWithSpans(w, k, spans, sums[k], net, true) orelse continue;
                            best = found;
                        }
                    }
                }
                const x = best orelse {
                    if (prev_cut != NONE) {
                        s.plan.placing.used = saved_used;
                        try s.toggleCut(&s.cuts.items[prev_cut], life, true);
                    }
                    return;
                };
                try s.evictVictims(x);
                s.took_any = true;
                const p = &s.plan.placing;
                if (prev_cut != NONE) {
                    const cut = &s.cuts.items[prev_cut];
                    cut.side = try s.a.dupe(u16, s.best_side);
                    cut.registers = try s.a.dupe(u5, &.{x.register});
                    @memcpy(s.side, cut.side);
                    defer @memset(s.side, 0);
                    const spans = try s.spansOf(w, life, 1);
                    cut.active = try s.a.dupe(Span, spans);
                    cut.active_cap = cut.active.len;
                    p.used |= @as(u32, 1) << x.register;
                    try s.addOwnerBits(w, x.register, cut.active);
                } else {
                    try s.commit(.{
                        .web = w,
                        .side = try s.a.dupe(u16, s.best_side),
                        .registers = try s.a.dupe(u5, &.{x.register}),
                    });
                }
            }

            const Theft = struct { net: i64, register: u5, victims: [most_victims]Id, count: usize };

            fn theftWithSpans(
                s: *Search,
                w: Id,
                k: u16,
                spans: []const Span,
                gain: i64,
                least: i64,
                write_best_side: bool,
            ) !?Theft {
                assert(spans.len != 0);
                const p = &s.plan.placing;
                const costs = p.prices(w, spans);
                const moved = s.moves(w, k, null);
                var best: ?Theft = null;
                for ([_][]const u5{ p.pool, p.kept }) |pool| {
                    for (pool) |r| {
                        if (!p.allowed(r) or costs[r] >= Ra.Placing.never) continue;
                        const bound = if (best) |b| b.net else least;
                        var x: Theft = .{
                            .net = 2 * (gain - costs[r]) - moved[r],
                            .register = r,
                            .victims = undefined,
                            .count = 0,
                        };
                        const base = @as(usize, r) * p.chunks;
                        const stolen = s.stolen[0..spans.len];
                        var any_stolen = false;
                        for (spans, stolen) |span, *left| {
                            left.* = span.bits & p.taken[base + span.chunk];
                            if (left.* != 0) any_stolen = true;
                        }
                        if (!any_stolen) {
                            if (x.net > bound) best = x;
                            continue;
                        }
                        if (s.owner_stamp == math.maxInt(u32)) {
                            @memset(s.owner_seen, 0);
                            s.owner_stamp = 1;
                        } else {
                            s.owner_stamp += 1;
                        }
                        const stamp = s.owner_stamp;
                        var new_cuts: usize = 1;
                        var aborted = false;
                        for (spans) |span| {
                            if (span.bits & p.taken[base + span.chunk] == 0) continue;
                            var node_idx = s.chunk_owner_head[base + span.chunk];
                            while (node_idx != NONE) {
                                const node = s.chunk_owners.items[node_idx];
                                node_idx = node.next;
                                const v = node.web;
                                if (v == w or s.owner_seen[v] == stamp) continue;
                                if (node.bits & span.bits == 0) continue;
                                s.owner_seen[v] = stamp;
                                const theirs = if (s.of[v] != NONE) blk: {
                                    const cut = &s.cuts.items[s.of[v]];
                                    if (cut.registers.len != 1 or cut.registers[0] != r) continue;
                                    break :blk cut.active;
                                } else if (p.where[v].tag == .reg and p.where[v].val == r)
                                    p.webs.web[v].spans
                                else
                                    continue;
                                if (!alive_.meet(theirs, spans)) continue;
                                if (x.count == most_victims or !s.words(v, true)) {
                                    aborted = true;
                                    break;
                                }
                                if (s.of[v] == NONE) {
                                    new_cuts += 1;
                                    if ((s.cuts.items.len + new_cuts) * s.f.blocks.items.len > most_places) {
                                        aborted = true;
                                        break;
                                    }
                                }
                                if (try s.conflict(w, v, theirs, spans, k)) {
                                    aborted = true;
                                    break;
                                }
                                x.net -= try s.loss(v, k, r);
                                x.victims[x.count] = v;
                                x.count += 1;
                                var at: usize = 0;
                                for (spans, stolen) |sp, *left| {
                                    while (at < theirs.len and theirs[at].chunk < sp.chunk) at += 1;
                                    if (at < theirs.len and theirs[at].chunk == sp.chunk) left.* &= ~theirs[at].bits;
                                }
                            }
                            if (aborted) break;
                        }
                        // What is still there is a piece of a web that was cut, or lies where this one only stores.
                        if (!aborted and x.net > bound) {
                            for (stolen) |left| {
                                if (left != 0) break;
                            } else best = x;
                        }
                    }
                }
                if (best != null and write_best_side) {
                    for (s.best_side, s.side) |*to, from| to.* = @intFromBool(from == k);
                }
                return best;
            }

            fn definesHeader(s: *const Search, web: Id, b: u32) bool {
                const webs = s.plan.placing.webs;
                for (s.f.blocks.items[b].inst_start + 1..s.f.bodyOf(b)) |i| {
                    if (webs.find(@intCast(i)) == web) return true;
                }
                return false;
            }

            /// Whether evicting `v` from side `k` conflicts with `w` at a single-predecessor transition block.
            /// On exit from side `k`, `Edit.build` places `w`'s store before `v`'s reload; on entry into side `k`,
            /// `v`'s store precedes `w`'s reload. Only a header definition (`.phi`/`.caught`) or a live-in mismatch
            /// violates that ordering.
            fn conflict(s: *Search, w: Id, v: Id, v_active: []const Span, spans: []const Span, k: u16) !bool {
                const f = s.f;
                const home = s.plan.alive.home;
                const v_spans = s.plan.placing.webs.web[v].spans;
                const v_cut: ?*const Cut = if (s.of[v] != NONE) &s.cuts.items[s.of[v]] else null;
                for (spans) |span| {
                    var bits = span.bits;
                    while (bits != 0) : (bits &= bits - 1) {
                        const i = 32 * @as(usize, span.chunk) + @ctz(bits) / 2;
                        const b = home[@min(i, home.len - 1)];
                        if (s.side[b] == k) continue;
                        if (!alive_.holds(v_active, 64 * span.chunk + @ctz(bits))) continue;
                        if (v_cut) |cut| if (cut.side[b] == 0) continue;
                        const preds = f.predsOf(b);
                        if (preds.len != 1 or s.side[preds[0]] != k) return true;
                        const end_pred = alive_.reads(f.blocks.items[preds[0]].inst_end - 1) + 1;
                        if (!alive_.holds(v_spans, end_pred) or s.definesHeader(v, b)) return true;
                    }
                }
                const v_life = try s.lifeOf(v);
                for (v_life.edges) |e| {
                    const from_in_reg = if (v_cut) |cut| cut.side[e.from] != 0 else true;
                    const home_in_reg = if (v_cut) |cut| cut.side[e.home] != 0 else true;
                    if (!from_in_reg or !home_in_reg or s.side[e.from] == k or s.side[e.to] != k or
                        s.side[e.home] == k or f.predsOf(e.to).len != 1)
                    {
                        continue;
                    }
                    if (s.definesHeader(w, e.to)) return true;
                }
                return false;
            }

            fn edgeCost(from: bool, to: bool, home: bool, is_phi: bool, often: u64) i64 {
                if (!from and to) return @intCast(often);
                if (from and !to and (home or is_phi)) return @intCast(often);
                return 0;
            }

            /// Memory-transition cost in half-`Plan.cost()` units (reg-to-reg transitions are priced
            /// separately in `gainsFor` and `evalCallCallee`).
            fn edgeTransitionCost(s: *const Search, e: Life.Edge, from: bool, to: bool, home: bool) i64 {
                const base = edgeCost(from, to, home, e.phi, e.often);
                if (base == 0) return 0;
                return base +| s.criticalEdgePenalty(e.from, e.to, e.often);
            }

            /// What it costs `v` to be in memory in the blocks of side `k`, and not in register `r`.
            fn loss(s: *Search, v: Id, k: u16, r: u5) !i64 {
                const life = try s.lifeOf(v);
                const v_cut: ?*const Cut = if (s.of[v] != NONE) &s.cuts.items[s.of[v]] else null;
                var sum: i64 = 0;
                for (life.blocks, life.inside) |b, cost| {
                    const in_reg = if (v_cut) |cut| cut.side[b] != 0 else true;
                    if (in_reg and s.side[b] == k) sum += @intCast(cost);
                }
                for (life.edges) |e| {
                    const from0 = if (v_cut) |cut| cut.side[e.from] != 0 else true;
                    const to0 = if (v_cut) |cut| cut.side[e.to] != 0 else true;
                    const home0 = if (v_cut) |cut| cut.side[e.home] != 0 else true;
                    const from1 = from0 and s.side[e.from] != k;
                    const to1 = to0 and s.side[e.to] != k;
                    const home1 = home0 and s.side[e.home] != k;
                    sum += s.edgeTransitionCost(e, from1, to1, home1) - s.edgeTransitionCost(e, from0, to0, home0);
                }
                const p = &s.plan.placing;
                var saves: i64 = 0;
                if (mem.findScalar(u5, p.pool, r) != null) {
                    const v_spans = p.webs.web[v].spans;
                    var calls = p.crossed(v);
                    while (calls.next()) |c| {
                        const cb = s.plan.alive.home[c.at];
                        const in_reg = if (v_cut) |cut| cut.side[cb] != 0 else true;
                        if (in_reg and c.lost >> @intCast(r) & 1 != 0 and s.side[cb] == k) {
                            saves += p.savePrice(v, v_spans, c);
                        }
                    }
                }
                return 2 * (sum - saves) - s.moves(v, k, v_cut)[r];
            }
        };

        /// One new function. A value is named by its number in the old one, a new value by the numbers behind those.
        const Edit = struct {
            s: *const Search,
            /// Of each value that is cut, its cut row in `names`.
            row: []u32,
            /// What a cut web's live-in value is called where each block begins: one row of all blocks per cut
            /// (members of one web are pairwise disjoint, so at most one is live at any block entry).
            names: []Id = &.{},
            fresh: ArrayList(Fresh) = .empty,
            /// Reusable per-value scratch for dominating memory-copy reuse when a value is defined in a register.
            v_live: []bool = &.{},
            stored_in: []bool = &.{},
            stored_out: []bool = &.{},
            mem_root: []u32 = &.{},

            const Fresh = struct { block: u32, value: Id, given: Given };

            fn sideOf(e: *const Edit, cut: u32, b: u32) u16 {
                return e.s.cuts.items[cut].side[b];
            }

            fn placeOf(e: *const Edit, cut: u32, side: u16) Given {
                // Behind the numbers of the webs that stay whole.
                const web: u32 = @intCast(e.s.f.insts.len + cut);
                return .{
                    .web = web,
                    .place = if (side == 0) Given.memory else e.s.cuts.items[cut].registers[side - 1],
                };
            }

            fn make(e: *Edit, out_a: Allocator) !Parted {
                const n = e.s.f.blocks.items.len;
                assert(e.s.cuts.items.len * n <= most_places);
                e.names = try e.s.a.alloc(Id, e.s.cuts.items.len * n);
                @memset(e.names, NONE);
                @memset(e.row, NONE);
                e.v_live = try e.s.a.alloc(bool, n);
                e.stored_in = try e.s.a.alloc(bool, n);
                e.stored_out = try e.s.a.alloc(bool, n);
                e.mem_root = try e.s.a.alloc(u32, n);
                @memset(e.v_live, false);
                for (e.s.cuts.items, 0..) |cut, k| {
                    for (e.s.webOf(cut.web)) |v| {
                        if (e.s.plan.alive.of(v).len != 0) try e.name(@intCast(k), v);
                    }
                }
                return e.build(out_a);
            }

            fn atEnd(e: *const Edit, v: Id, b: u32) Id {
                const row = e.row[v];
                if (row == NONE or e.s.plan.alive.home[v] == b) return v;
                const name_ = e.names[row * e.s.f.blocks.items.len + b];
                return if (name_ == NONE) v else name_;
            }

            /// Computes, for a register-defined value `v`, whether every path from `home` to each
            /// live-in block `b` already stored `v` to memory (`stored_in[b]`), and when so, whether a
            /// single dominating store-root block `r < n` (`mem_root[b] == r`) already holds `v` in the
            /// cut's memory slot so later memory blocks reuse `line[r]` instead of emitting redundant stores.
            fn computeDomMemRoot(e: *Edit, cut: u32, v: Id, home: u32, blocks: []const u32) void {
                const f = e.s.f;
                const alive = e.s.plan.alive;
                const bot = NONE - 1;
                e.stored_out[home] = false;
                e.mem_root[home] = bot;
                for (blocks) |b| {
                    if (b == home) continue;
                    if (alive_.holds(alive.of(v), alive_.reads(f.blocks.items[b].inst_start))) {
                        e.v_live[b] = true;
                        e.stored_in[b] = true;
                        e.stored_out[b] = true;
                    }
                }
                var changed = true;
                while (changed) {
                    changed = false;
                    for (blocks) |b| {
                        if (!e.v_live[b]) continue;
                        var all_stored = true;
                        var saw_pred = false;
                        for (f.predsOf(b)) |p| {
                            if (p != home and !e.v_live[p]) continue;
                            saw_pred = true;
                            if (!e.stored_out[p]) {
                                all_stored = false;
                                break;
                            }
                        }
                        if (!saw_pred) all_stored = false;
                        const next_out = all_stored or e.sideOf(cut, b) == 0;
                        if (all_stored != e.stored_in[b] or next_out != e.stored_out[b]) {
                            e.stored_in[b] = all_stored;
                            e.stored_out[b] = next_out;
                            changed = true;
                        }
                    }
                }
                for (blocks) |b| {
                    if (!e.v_live[b]) continue;
                    var has_pred = false;
                    for (f.predsOf(b)) |p| {
                        if (p == home or e.v_live[p]) {
                            has_pred = true;
                            break;
                        }
                    }
                    e.mem_root[b] = if (!has_pred)
                        bot
                    else if (e.sideOf(cut, b) == 0 and !e.stored_in[b])
                        b
                    else
                        NONE;
                }
                changed = true;
                while (changed) {
                    changed = false;
                    for (blocks) |b| {
                        if (!e.v_live[b]) continue;
                        if (e.mem_root[b] == b or e.mem_root[b] == bot) continue;
                        var in_val: u32 = NONE;
                        for (f.predsOf(b)) |p| {
                            if (p != home and !e.v_live[p]) continue;
                            const x = e.mem_root[p];
                            if (x == NONE) continue;
                            if (x == bot) {
                                in_val = bot;
                                break;
                            }
                            if (in_val == NONE) {
                                in_val = x;
                            } else if (in_val != x) {
                                in_val = bot;
                                break;
                            }
                        }
                        if (in_val != e.mem_root[b]) {
                            e.mem_root[b] = in_val;
                            changed = true;
                        }
                    }
                }
            }

            /// A block has a name of its own where the side changes on some way into it, or where the ways bring
            /// different ones.
            fn name(e: *Edit, cut: u32, v: Id) !void {
                const f = e.s.f;
                const n = f.blocks.items.len;
                const alive = e.s.plan.alive;
                const home = alive.home[v];
                const kept = e.sideOf(cut, home) == 0;
                const life = e.s.lives[e.s.cuts.items[cut].web].?;
                e.row[v] = cut;
                if (!kept) e.computeDomMemRoot(cut, v, home, life.blocks);
                defer if (!kept) {
                    for (life.blocks) |b| e.v_live[b] = false;
                };
                const line = e.names[@as(usize, cut) * n ..][0..n];
                var changed = true;
                while (changed) {
                    changed = false;
                    for (life.blocks) |b| {
                        if (b == home) continue;
                        if (!alive_.holds(alive.of(v), alive_.reads(f.blocks.items[b].inst_start))) continue;
                        const here = &line[b];
                        const own = here.* != NONE and
                            here.* >= f.insts.len and
                            e.fresh.items[here.* - f.insts.len].block == b;
                        if (own) continue;
                        const side = e.sideOf(cut, b);
                        const several = NONE - 1;
                        // The slot of a value that was made in memory holds it for good; likewise, once a
                        // register-defined value has been stored at a single dominating store-root block `r`,
                        // later memory blocks reuse `line[r]` instead of emitting redundant store-backs.
                        const old = kept and side == 0;
                        var brought = if (old) v else NONE;
                        if (!old and side == 0 and e.stored_in[b] and e.mem_root[b] < n) {
                            const r = e.mem_root[b];
                            assert(r != b);
                            if (line[r] == NONE) continue;
                            assert(line[r] >= f.insts.len and
                                e.fresh.items[line[r] - f.insts.len].block == r and
                                e.fresh.items[line[r] - f.insts.len].value == v and
                                e.fresh.items[line[r] - f.insts.len].given.place == Given.memory);
                            brought = line[r];
                        } else if (!old) {
                            for (f.predsOf(b)) |p| {
                                const x = if (e.sideOf(cut, p) != side) several else if (p == home) v else line[p];
                                // A way that was not looked at yet is a way back. It counts once it has a name.
                                if (x == NONE or x == brought) continue;
                                brought = if (brought == NONE) x else several;
                                if (brought == several) break;
                            }
                        }
                        if (brought == NONE or brought == here.*) continue;
                        if (brought == several) {
                            brought = @intCast(f.insts.len + e.fresh.items.len);
                            try e.fresh.append(e.s.a, .{ .block = b, .value = v, .given = e.placeOf(cut, side) });
                        }
                        here.* = brought;
                        changed = true;
                    }
                }
            }

            const Parted = struct {
                func: *const Function,
                /// For `Plan.init`.
                given: []const Given,
                map: []const Id,
            };

            fn build(e: *Edit, out_a: Allocator) !Parted {
                const tmp = e.s.a;
                const f = e.s.f;
                const n = f.insts.len;
                const out = try out_a.create(Function);
                out.* = f.emptyBody();
                try out.blocks.appendSlice(out_a, f.blocks.items);
                try out.block_preds.appendSlice(out_a, f.block_preds.items);
                try out.phi_incomings.appendSlice(out_a, f.phi_incomings.items);
                try out.call_args.appendSlice(out_a, f.call_args.items);
                try out.insts.ensureTotalCapacity(out_a, n + e.fresh.items.len);
                const map = try out_a.alloc(Id, n + e.fresh.items.len);
                const given = try tmp.alloc(Given, map.len);
                const by_block = try tmp.alloc(u32, e.fresh.items.len);
                for (by_block, 0..) |*x, i| x.* = @intCast(i);
                mem.sort(u32, by_block, e.fresh.items, struct {
                    fn before(all: []const Fresh, x: u32, y: u32) bool {
                        if (all[x].block != all[y].block) return all[x].block < all[y].block;
                        // One leaves the register that another takes, so what goes to memory goes first.
                        const left = all[x].given.place == Given.memory;
                        return if (left != (all[y].given.place == Given.memory)) left else x < y;
                    }
                }.before);
                var next: usize = 0;
                for (f.blocks.items, out.blocks.items, 0..) |block, *to, b| {
                    const start = next;
                    while (next < by_block.len and e.fresh.items[by_block[next]].block == b) next += 1;
                    const joins = f.predsOf(@intCast(b)).len > 1;
                    to.inst_start = @intCast(out.insts.len);
                    for (block.inst_start..block.inst_end) |i| {
                        const here = if (joins) block.inst_start + 1 else f.bodyOf(@intCast(b));
                        if (i == here) {
                            for (by_block[start..next]) |k| {
                                const x = e.fresh.items[k];
                                map[n + k] = @intCast(out.insts.len);
                                given[out.insts.len] = x.given;
                                out.insts.appendAssumeCapacity(try e.enters(out_a, out, x, joins));
                            }
                        }
                        map[i] = @intCast(out.insts.len);
                        given[out.insts.len] = e.givenTo(@intCast(i));
                        out.insts.appendAssumeCapacity(try e.renamed(out, @intCast(i), @intCast(b)));
                    }
                    to.inst_end = @intCast(out.insts.len);
                }
                assert(next == by_block.len and out.insts.len == map.len);
                ssa.remap.values(out, map);
                return .{ .func = out, .given = given, .map = map[0..n] };
            }

            fn givenTo(e: *const Edit, v: Id) Given {
                const web = e.s.plan.placing.webs.find(v);
                const cut = e.s.of[web];
                if (cut != NONE and e.row[v] != NONE) return e.placeOf(cut, e.sideOf(cut, e.s.plan.alive.home[v]));
                const loc = e.s.plan.at(v);
                return .{ .web = web, .place = if (loc.tag == .reg) @intCast(loc.val) else Given.memory };
            }

            fn enters(e: *const Edit, out_a: Allocator, out: *Function, x: Fresh, joins: bool) !ssa.Inst {
                const ty = e.s.f.insts.items(.ty)[x.value];
                const from = e.s.f.predsOf(x.block);
                if (!joins) return .{ .op = .copy, .ty = ty, .lhs = e.atEnd(x.value, from[0]) };
                const start: u32 = @intCast(out.phi_incomings.items.len);
                for (from) |p| try out.phi_incomings.append(out_a, .{ .block = p, .value = e.atEnd(x.value, p) });
                return .{ .op = .phi, .ty = ty, .lhs = start, .rhs = @intCast(from.len), .aux = x.block };
            }

            /// Instruction `i` with the names that its operands have there.
            fn renamed(e: *const Edit, out: *Function, i: Id, b: u32) !ssa.Inst {
                var inst = e.s.f.insts.get(i);
                if (inst.op == .phi) {
                    for (out.phi_incomings.items[inst.lhs..][0..inst.rhs]) |*inc| {
                        inc.value = e.atEnd(inc.value, inc.block);
                    }
                    return inst;
                }
                if (inst.op.operands() == .arguments or inst.op.operands() == .indirect) {
                    for (out.call_args.items[inst.lhs..][0..inst.rhs], e.s.f.callArgsOf(i)) |*arg, v| {
                        arg.* = e.atEnd(v, b);
                    }
                }
                var uses = inst.directOperands();
                while (uses.next()) |use| use.setDirect(&inst, if (use.value == NONE) NONE else e.atEnd(use.value, b));
                return inst;
            }
        };

        /// Intra-block live-range splitting for high-pressure straight-line and loop bodies.
        ///
        /// Splits spilled values around dormant gaps inside a single basic block via SSA `.copy`:
        /// 1. Def-Split: keeps a value in a free register from its definition through its early
        ///    use cluster, spilling once via `v_mem = copy v` for later/cross-block uses.
        /// 2. Cluster-Reload: reloads a spilled value into a free register across dense clusters
        ///    of `>= 2` reads.
        /// 3. Belady dormant-victim stealing: when a high-value cluster (`>= 4` reads) has no
        ///    completely free register, evicts a single register occupant that is dormant across
        ///    the cluster (choosing the furthest-next-use occupant) and restores it afterward.
        const Intra = struct {
            a: Allocator,
            f: *const Function,
            plan: *const Plan,
            chunks: usize,
            taken: []u64,
            split_taken: []u64,
            used: u32,
            kept_mask: u32,
            allowed_mask: u32,
            web_size: []u32,
            use_first: []u32,
            use_sites: []const UseSite,
            has_other_blocks: []bool,
            reg_owners: [Ra.MAX_REGS]ArrayList(Owner),
            evicted: []bool,
            def_splits: []DefSplit,
            victim_splits: []VictimSplit,
            reloads: ArrayList(Reload),
            inserts: ArrayList(Insert),
            steps: u32 = 0,

            const UseSite = struct {
                block: u32,
                at: u32,
                reads: u32,
                has_phi: bool,
            };

            const Owner = struct {
                web: Id,
                first_chunk: u32,
                last_chunk: u32,
            };

            const DefSplit = struct {
                block: u32 = NONE,
                last_use: u32 = 0,
                spill_pos: u32 = 0,
                mem_id: Id = NONE,
                reg: u5 = 0,
            };

            const VictimSplit = struct {
                block: u32 = NONE,
                cluster_end: u32 = 0,
                after_id: Id = NONE,
            };

            const Reload = struct {
                val: Id,
                block: u32,
                first_use: u32,
                last_use: u32,
                new_id: Id,
            };

            const Insert = struct {
                at: u32,
                /// 0 = victim store (frees reg), 1 = def-split store, 2 = register reload.
                order: u8,
                seq: u32,
                src: Id,
                ty: ssa.IrType,
                given: Given,
            };

            fn isCmpOp(op: ssa.Op) bool {
                return switch (op) {
                    .cmp_eq,
                    .cmp_ne,
                    .cmp_lt,
                    .cmp_le,
                    .cmp_ult,
                    .cmp_ule,
                    .fcmp_eq,
                    .fcmp_ne,
                    .fcmp_lt,
                    .fcmp_le,
                    => true,
                    else => false,
                };
            }

            fn useEnd(ops: []const ssa.Op, u: UseSite) u32 {
                return 2 * u.at + @as(u32, if (!u.has_phi and alive_.readsFirst(ops[u.at], Ra.TWO_ADDRESS)) 1 else 2);
            }

            fn isFreeRange(buf: []const u64, chunks: usize, r: u5, start_m: u32, end_m: u32) bool {
                assert(start_m < end_m);
                const row = buf[@as(usize, r) * chunks ..][0..chunks];
                var at = start_m;
                while (at < end_m) {
                    const chunk = at / 64;
                    const stop = @min(end_m, 64 * (chunk + 1));
                    const bits = (@as(u64, math.maxInt(u64)) >> @intCast(64 - (stop - at))) << @intCast(at % 64);
                    if (row[chunk] & bits != 0) return false;
                    at = stop;
                }
                return true;
            }

            fn markRange(buf: []u64, chunks: usize, r: u5, start_m: u32, end_m: u32) void {
                assert(start_m < end_m);
                const row = buf[@as(usize, r) * chunks ..][0..chunks];
                var at = start_m;
                while (at < end_m) {
                    const chunk = at / 64;
                    const stop = @min(end_m, 64 * (chunk + 1));
                    const bits = (@as(u64, math.maxInt(u64)) >> @intCast(64 - (stop - at))) << @intCast(at % 64);
                    row[chunk] |= bits;
                    at = stop;
                }
            }

            fn spansOverlapRange(spans: []const Span, start_m: u32, end_m: u32) bool {
                assert(start_m < end_m);
                const first_chunk = start_m / 64;
                const last_chunk = (end_m - 1) / 64;
                for (spans) |s| {
                    if (s.chunk < first_chunk) continue;
                    if (s.chunk > last_chunk) break;
                    const lo = @max(start_m, 64 * s.chunk);
                    const hi = @min(end_m, 64 * (s.chunk + 1));
                    const mask = (@as(u64, math.maxInt(u64)) >> @intCast(64 - (hi - lo))) << @intCast(lo % 64);
                    if (s.bits & mask != 0) return true;
                }
                return false;
            }

            fn regCost(self: *const Intra, v: Id, start_m: u32, end_m: u32, r: u5) i64 {
                const p = &self.plan.placing;
                var total: i64 = 0;
                if ((self.kept_mask >> r) & 1 != 0) {
                    if ((self.used >> r) & 1 == 0) total += Ra.kept_price;
                    return total;
                }
                const first_chunk = start_m / 64;
                const last_chunk = (end_m - 1) / 64;
                const c_start = p.first_call[first_chunk];
                const c_stop = p.first_call[last_chunk + 1];
                for (p.calls[c_start..c_stop]) |c| {
                    if (c.at == v) continue;
                    const before = 2 * c.at;
                    if (before < start_m or before + 2 >= end_m) continue;
                    if ((c.lost >> @intCast(r)) & 1 == 0) continue;
                    if (!p.saveable(&c)) return Ra.Placing.never;
                    // Strictly crossed calls inside a block never unwind (unwind terminates the block).
                    total = @min(Ra.Placing.never, total + 2 * @as(i64, c.often));
                }
                return total;
            }

            fn fixedWishPenalty(self: *const Intra, v: Id, r: u5) i64 {
                const p = &self.plan.placing;
                const w = p.webs.find(v);
                var penalty: i64 = 0;
                for (p.wishes[p.first_wish[w]..p.first_wish[w + 1]]) |x| {
                    if (x.value == v and x.other >= webs_.Wish.fixed and x.other - webs_.Wish.fixed != r) {
                        penalty += x.often;
                    }
                }
                return penalty;
            }

            fn safeInsertPos(self: *const Intra, b: u32, pos: u32, min_after: u32) ?u32 {
                const ops = self.f.insts.items(.op);
                const min_pos = if (b == 0) self.f.top() else self.f.bodyOf(b);
                if (pos < min_pos or pos >= self.f.blocks.items[b].inst_end or ops[pos] == .unwind) return null;
                var out = pos;
                if ((ops[out] == .branch or ops[out] == .select) and out > min_pos) {
                    const prev = out - 1;
                    if (isCmpOp(ops[prev]) and
                        self.f.insts.items(.lhs)[out] == prev and
                        ops[prev] != .unwind and
                        prev >= min_after)
                    {
                        out = prev;
                    }
                }
                return out;
            }

            fn init(a: Allocator, plan: *const Plan) !?Intra {
                const f = plan.func;
                const n = f.insts.len;
                const ops = f.insts.items(.op);
                const tys = f.insts.items(.ty);
                const p = &plan.placing;
                const webs = p.webs;

                var kept_mask: u32 = 0;
                var allowed_mask: u32 = 0;
                for (p.pool) |r| {
                    if (p.allowed(r)) {
                        allowed_mask |= @as(u32, 1) << r;
                    }
                }
                for (p.kept) |r| {
                    kept_mask |= @as(u32, 1) << r;
                    if (p.allowed(r)) allowed_mask |= @as(u32, 1) << r;
                }
                if (allowed_mask == 0) return null;

                const web_size = try a.alloc(u32, n);
                @memset(web_size, 0);
                var cand_count: usize = 0;
                for (0..n) |v| {
                    if (plan.alive.of(v).len == 0) continue;
                    web_size[webs.find(@intCast(v))] += 1;
                    if (plan.at(@intCast(v)).tag == .spill and tys[v].isIntOrPtr() and !p.isRematWeb(@intCast(v)) and
                        !(ops[v] == .param and plan.alive.home[v] != 0))
                    {
                        cand_count += 1;
                    }
                }
                if (cand_count == 0) return null;

                const RawUse = struct { val: Id, block: u32, at: u32, is_phi: bool };
                var raw: ArrayList(RawUse) = .empty;
                defer raw.deinit(a);
                for (f.blocks.items, 0..) |block, b_usize| {
                    const b: u32 = @intCast(b_usize);
                    for (block.inst_start..block.inst_end) |i| {
                        const is_phi = ops[i] == .phi;
                        if (is_phi and plan.alive.of(i).len == 0) continue;
                        var inputs = f.operands(i);
                        while (inputs.next()) |x| {
                            if (x.value >= n or plan.alive.of(x.value).len == 0) continue;
                            // Same-web or identical-slot phis never benefit from reloading a spilled incoming
                            // into a register (reloading turns a free transfer into a spill store).
                            if (is_phi and (webs.find(x.value) == webs.find(@intCast(i)) or
                                std.meta.eql(plan.at(x.value), plan.at(@intCast(i))))) continue;
                            const use_blk = x.block orelse b;
                            const use_at: u32 = if (is_phi) f.blocks.items[use_blk].inst_end - 1 else @intCast(i);
                            try raw.append(a, .{ .val = x.value, .block = use_blk, .at = use_at, .is_phi = is_phi });
                        }
                    }
                }
                mem.sort(RawUse, raw.items, {}, struct {
                    fn before(_: void, x: RawUse, y: RawUse) bool {
                        if (x.val != y.val) return x.val < y.val;
                        if (x.block != y.block) return x.block < y.block;
                        return x.at < y.at;
                    }
                }.before);

                const use_first = try a.alloc(u32, n + 1);
                @memset(use_first, 0);
                var sites: ArrayList(UseSite) = .empty;
                const has_other_blocks = try a.alloc(bool, n);
                @memset(has_other_blocks, false);
                var cur_v: usize = 0;
                var ri: usize = 0;
                while (cur_v < n) : (cur_v += 1) {
                    use_first[cur_v] = @intCast(sites.items.len);
                    const home_b = plan.alive.home[cur_v];
                    while (ri < raw.items.len and raw.items[ri].val == cur_v) {
                        const b = raw.items[ri].block;
                        const at = raw.items[ri].at;
                        var reads: u32 = 0;
                        var has_phi = false;
                        while (ri < raw.items.len and
                            raw.items[ri].val == cur_v and
                            raw.items[ri].block == b and
                            raw.items[ri].at == at) : (ri += 1)
                        {
                            reads += 1;
                            if (raw.items[ri].is_phi) has_phi = true;
                        }
                        if (b != home_b) has_other_blocks[cur_v] = true;
                        try sites.append(a, .{ .block = b, .at = at, .reads = reads, .has_phi = has_phi });
                    }
                }
                use_first[n] = @intCast(sites.items.len);

                var reg_owners: [Ra.MAX_REGS]ArrayList(Owner) = @splat(.empty);
                for (0..n) |v| {
                    if (webs.of[v] != v or p.webs.web[v].spans.len == 0) continue;
                    const loc = p.where[v];
                    if (loc.tag != .reg or loc.val >= Ra.MAX_REGS) continue;
                    const sp = p.webs.web[v].spans;
                    try reg_owners[loc.val].append(a, .{
                        .web = @intCast(v),
                        .first_chunk = sp[0].chunk,
                        .last_chunk = sp[sp.len - 1].chunk,
                    });
                }

                const split_taken = try a.alloc(u64, p.taken.len);
                @memset(split_taken, 0);
                const evicted = try a.alloc(bool, n);
                @memset(evicted, false);
                const def_splits = try a.alloc(DefSplit, n);
                @memset(def_splits, .{});
                const victim_splits = try a.alloc(VictimSplit, n);
                @memset(victim_splits, .{});

                return .{
                    .a = a,
                    .f = f,
                    .plan = plan,
                    .chunks = p.chunks,
                    .taken = try a.dupe(u64, p.taken),
                    .split_taken = split_taken,
                    .used = p.used,
                    .kept_mask = kept_mask,
                    .allowed_mask = allowed_mask,
                    .web_size = web_size,
                    .use_first = use_first,
                    .use_sites = sites.items,
                    .has_other_blocks = has_other_blocks,
                    .reg_owners = reg_owners,
                    .evicted = evicted,
                    .def_splits = def_splits,
                    .victim_splits = victim_splits,
                    .reloads = .empty,
                    .inserts = .empty,
                };
            }

            fn usesOf(self: *const Intra, v: Id) []const UseSite {
                return self.use_sites[self.use_first[v]..self.use_first[v + 1]];
            }

            fn addInsert(self: *Intra, ins: Insert) !Id {
                const id: Id = @intCast(self.f.insts.len + self.inserts.items.len);
                try self.inserts.append(self.a, ins);
                return id;
            }

            fn tryDefSplit(self: *Intra, v: Id, b: u32, block_uses: []const UseSite) !usize {
                const ops = self.f.insts.items(.op);
                const op = ops[v];
                const p = &self.plan.placing;
                if (self.plan.alive.home[v] != b or
                    self.web_size[p.webs.find(v)] != 1 or
                    op == .phi or op == .caught or isCmpOp(op) or
                    self.f.unwinds(v) or
                    (op == .param and self.f.predsOf(0).len != 0))
                {
                    return 0;
                }
                const min_pos = if (b == 0) self.f.top() else self.f.bodyOf(b);
                const spill_pos = @max(min_pos, v + 1);
                if (spill_pos >= self.f.blocks.items[b].inst_end or
                    ops[spill_pos] == .unwind or
                    ops[spill_pos] == .reinterpret)
                {
                    return 0;
                }
                const start_m: u32 = if (op == .param) 2 * self.f.blocks.items[0].inst_start else 2 * v + 1;
                const here: i64 = self.plan.often[b];
                if (here == 0) return 0;

                var avail: u32 = 0;
                const first_end = @max(2 * spill_pos + 1, useEnd(ops, block_uses[0]));
                for ([_][]const u5{ p.pool, p.kept }) |pool| {
                    for (pool) |r| {
                        if ((self.allowed_mask >> r) & 1 != 0 and
                            isFreeRange(self.taken, self.chunks, r, start_m, first_end))
                        {
                            avail |= @as(u32, 1) << r;
                        }
                    }
                }
                if (avail == 0) return 0;

                var best_k: usize = 0;
                var best_r: u5 = 0;
                var best_net: i64 = 0;
                var reads_so_far: u64 = 0;
                var prev_end: u32 = start_m;
                for (block_uses, 0..) |u, j| {
                    reads_so_far += u.reads;
                    const end_m = @max(2 * spill_pos + 1, useEnd(ops, u));
                    const needs_mem = (j + 1 < block_uses.len) or self.has_other_blocks[v];
                    if (needs_mem) {
                        var rest = avail;
                        while (rest != 0) : (rest &= rest - 1) {
                            const r: u5 = @intCast(@ctz(rest));
                            if (end_m > prev_end and !isFreeRange(self.taken, self.chunks, r, prev_end, end_m)) {
                                avail &= ~(@as(u32, 1) << r);
                                continue;
                            }
                            const cost = self.regCost(v, start_m, end_m, r);
                            if (cost >= Ra.Placing.never) continue;
                            const net = 2 * (@as(
                                i64,
                                @intCast(reads_so_far),
                            ) * here - cost) - self.fixedWishPenalty(v, r);
                            if (net > best_net) {
                                best_net = net;
                                best_k = j + 1;
                                best_r = r;
                            }
                        }
                    }
                    prev_end = @max(prev_end, end_m);
                    if (avail == 0) break;
                }
                if (best_k == 0) return 0;
                const final_end = @max(2 * spill_pos + 1, useEnd(ops, block_uses[best_k - 1]));
                markRange(self.taken, self.chunks, best_r, start_m, final_end);
                markRange(self.split_taken, self.chunks, best_r, start_m, final_end);
                self.used |= @as(u32, 1) << best_r;
                const mem_id = try self.addInsert(.{
                    .at = spill_pos,
                    .order = 1,
                    .seq = @intCast(self.inserts.items.len),
                    .src = v,
                    .ty = self.f.insts.items(.ty)[v],
                    .given = .{ .web = p.webs.find(v), .place = Given.memory },
                });
                self.def_splits[v] = .{
                    .block = b,
                    .last_use = block_uses[best_k - 1].at,
                    .spill_pos = spill_pos,
                    .mem_id = mem_id,
                    .reg = best_r,
                };
                return best_k;
            }

            const VictimPick = struct {
                reg: u5,
                victim: Id,
                next_use: u32,
                need_back: bool,
                back_pos: u32,
                net: i64,
            };

            fn findDormantVictim(
                self: *const Intra,
                v: Id,
                b: u32,
                reload_pos: u32,
                end_pos: u32,
                start_m: u32,
                end_m: u32,
                reads_saved: u64,
            ) ?VictimPick {
                const ops = self.f.insts.items(.op);
                const tys = self.f.insts.items(.ty);
                const p = &self.plan.placing;
                const here: i64 = self.plan.often[b];
                if (reads_saved < 3 or here == 0) return null;
                const first_chunk = start_m / 64;
                const last_chunk = (end_m - 1) / 64;
                const blk_end = self.f.blocks.items[b].inst_end;

                var best: ?VictimPick = null;
                for ([_][]const u5{ p.pool, p.kept }) |pool| {
                    for (pool) |r| {
                        if ((self.allowed_mask >> r) & 1 == 0) continue;
                        if (!isFreeRange(self.split_taken, self.chunks, r, start_m, end_m)) continue;
                        const v_cost = self.regCost(v, start_m, end_m, r);
                        if (v_cost >= Ra.Placing.never) continue;
                        const net = 2 * ((@as(i64, @intCast(reads_saved)) - 2) * here - v_cost);
                        if (net <= 0) continue;
                        if (best) |cur| if (net < cur.net) continue;

                        var victim: Id = NONE;
                        var multi = false;
                        for (self.reg_owners[r].items) |o| {
                            if (o.last_chunk < first_chunk or o.first_chunk > last_chunk) continue;
                            if (!spansOverlapRange(p.webs.web[o.web].spans, start_m, end_m)) continue;
                            if (victim != NONE) {
                                multi = true;
                                break;
                            }
                            victim = o.web;
                        }
                        if (multi or victim == NONE or self.evicted[victim]) continue;
                        if (self.web_size[victim] != 1 or
                            self.plan.alive.home[victim] != b or
                            victim >= reload_pos or
                            !tys[victim].isIntOrPtr() or
                            p.isRematWeb(victim) or
                            ops[victim] == .phi or
                            ops[victim] == .caught or
                            isCmpOp(ops[victim]) or
                            self.f.unwinds(victim) or
                            (ops[victim] == .param and self.f.predsOf(0).len != 0))
                        {
                            continue;
                        }
                        // Victim must be completely dormant during `[reload_pos .. end_pos]`.
                        var dormant = true;
                        var next_use: u32 = NONE;
                        var rem_reads: u64 = 0;
                        for (self.usesOf(victim)) |uu| {
                            if (uu.block != b) continue;
                            if (uu.at >= reload_pos and uu.at <= end_pos) {
                                dormant = false;
                                break;
                            }
                            if (uu.at > end_pos) {
                                if (next_use == NONE) next_use = uu.at;
                                rem_reads += uu.reads;
                            }
                        }
                        if (!dormant) continue;
                        const other_blks = self.has_other_blocks[victim];
                        if (rem_reads == 0 and !other_blks) continue;
                        const need_back = rem_reads >= 2 or other_blks;
                        var back_pos: u32 = 0;
                        if (need_back) {
                            const raw_back = if (next_use != NONE) next_use else blk_end - 1;
                            if (raw_back <= end_pos) continue;
                            back_pos = self.safeInsertPos(b, raw_back, end_pos + 1) orelse continue;
                            if (back_pos <= end_pos) continue;
                        }
                        const better = if (best) |cur|
                            (net > cur.net or (net == cur.net and next_use > cur.next_use))
                        else
                            true;
                        if (better) {
                            best = .{
                                .reg = r,
                                .victim = victim,
                                .next_use = next_use,
                                .need_back = need_back,
                                .back_pos = back_pos,
                                .net = net,
                            };
                        }
                    }
                }
                return best;
            }

            fn fillClusters(self: *Intra, v: Id, b: u32, block_uses: []const UseSite, start_idx: usize) !void {
                const ops = self.f.insts.items(.op);
                const p = &self.plan.placing;
                const here: i64 = self.plan.often[b];
                if (here == 0) return;
                const src_val: Id = if (self.def_splits[v].mem_id != NONE) self.def_splits[v].mem_id else v;
                const min_after: u32 = if (self.def_splits[v].block == b)
                    self.def_splits[v].spill_pos
                else if (self.plan.alive.home[v] == b)
                    v + 1
                else
                    0;

                var idx = start_idx;
                while (idx < block_uses.len and
                    self.inserts.items.len + 3 <= max_intra_splits and
                    self.steps < max_intra_steps)
                {
                    const reload_pos = self.safeInsertPos(b, block_uses[idx].at, min_after) orelse {
                        idx += 1;
                        continue;
                    };
                    const start_m = 2 * reload_pos;
                    var avail: u32 = 0;
                    const first_end = useEnd(ops, block_uses[idx]);
                    for ([_][]const u5{ p.pool, p.kept }) |pool| {
                        for (pool) |r| {
                            if ((self.allowed_mask >> r) & 1 != 0 and
                                isFreeRange(self.taken, self.chunks, r, start_m, first_end))
                            {
                                avail |= @as(u32, 1) << r;
                            }
                        }
                    }
                    var best_j: usize = NONE;
                    var best_r: u5 = 0;
                    var best_net: i64 = 0;
                    var reads_so_far: u64 = 0;
                    var prev_end: u32 = start_m;
                    var j = idx;
                    while (j < block_uses.len and avail != 0 and self.steps < max_intra_steps) : (j += 1) {
                        self.steps += 1;
                        reads_so_far += block_uses[j].reads;
                        const end_m = useEnd(ops, block_uses[j]);
                        var rest = avail;
                        while (rest != 0) : (rest &= rest - 1) {
                            const r: u5 = @intCast(@ctz(rest));
                            if (end_m > prev_end and !isFreeRange(self.taken, self.chunks, r, prev_end, end_m)) {
                                avail &= ~(@as(u32, 1) << r);
                                continue;
                            }
                            if (reads_so_far < 2) continue;
                            // Under two-address lowering, two reads within a few instructions already
                            // share a scratch reload; splitting only two of them can clobber forwarding
                            // to an adjacent third read.
                            if (Ra.TWO_ADDRESS and reads_so_far == 2 and block_uses[j].at - block_uses[idx].at <= 12) {
                                continue;
                            }
                            const cost = self.regCost(v, start_m, end_m, r);
                            if (cost >= Ra.Placing.never) continue;
                            const net = 2 * (@as(i64, @intCast(reads_so_far - 1)) * here - cost);
                            if (net > best_net) {
                                best_net = net;
                                best_j = j;
                                best_r = r;
                            }
                        }
                        prev_end = @max(prev_end, end_m);
                    }
                    if (best_j != NONE) {
                        const final_end = useEnd(ops, block_uses[best_j]);
                        markRange(self.taken, self.chunks, best_r, start_m, final_end);
                        markRange(self.split_taken, self.chunks, best_r, start_m, final_end);
                        self.used |= @as(u32, 1) << best_r;
                        const new_id = try self.addInsert(.{
                            .at = reload_pos,
                            .order = 2,
                            .seq = @intCast(self.inserts.items.len),
                            .src = src_val,
                            .ty = self.f.insts.items(.ty)[v],
                            .given = .{
                                .web = @intCast(self.f.insts.len + self.inserts.items.len),
                                .place = best_r,
                            },
                        });
                        try self.reloads.append(self.a, .{
                            .val = v,
                            .block = b,
                            .first_use = block_uses[idx].at,
                            .last_use = block_uses[best_j].at,
                            .new_id = new_id,
                        });
                        idx = best_j + 1;
                        continue;
                    }
                    // No free register: try Belady dormant-victim stealing for a dense cluster (`>= 4` reads).
                    var steal_j: usize = NONE;
                    var steal_pick: ?VictimPick = null;
                    var steal_reads: u64 = 0;
                    var k = idx;
                    while (k < block_uses.len and k - idx < 16 and self.steps < max_intra_steps) : (k += 1) {
                        self.steps += 1;
                        steal_reads += block_uses[k].reads;
                        if (steal_reads < 4) continue;
                        const end_m = useEnd(ops, block_uses[k]);
                        if (self.findDormantVictim(
                            v,
                            b,
                            reload_pos,
                            block_uses[k].at,
                            start_m,
                            end_m,
                            steal_reads - 1,
                        )) |pick| {
                            if (steal_pick == null or pick.net > steal_pick.?.net) {
                                steal_pick = pick;
                                steal_j = k;
                            }
                        }
                    }
                    if (steal_pick) |pick| {
                        const final_end = useEnd(ops, block_uses[steal_j]);
                        self.evicted[pick.victim] = true;
                        markRange(self.taken, self.chunks, pick.reg, start_m, final_end);
                        markRange(self.split_taken, self.chunks, pick.reg, start_m, final_end);
                        self.used |= @as(u32, 1) << pick.reg;
                        const u_mem = try self.addInsert(.{
                            .at = reload_pos,
                            .order = 0,
                            .seq = @intCast(self.inserts.items.len),
                            .src = pick.victim,
                            .ty = self.f.insts.items(.ty)[pick.victim],
                            .given = .{
                                .web = @intCast(self.f.insts.len + self.inserts.items.len),
                                .place = Given.memory,
                            },
                        });
                        const v_reg = try self.addInsert(.{
                            .at = reload_pos,
                            .order = 2,
                            .seq = @intCast(self.inserts.items.len),
                            .src = src_val,
                            .ty = self.f.insts.items(.ty)[v],
                            .given = .{
                                .web = @intCast(self.f.insts.len + self.inserts.items.len),
                                .place = pick.reg,
                            },
                        });
                        const after_id = if (pick.need_back) try self.addInsert(.{
                            .at = pick.back_pos,
                            .order = 2,
                            .seq = @intCast(self.inserts.items.len),
                            .src = u_mem,
                            .ty = self.f.insts.items(.ty)[pick.victim],
                            .given = .{
                                .web = @intCast(self.f.insts.len + self.inserts.items.len),
                                .place = pick.reg,
                            },
                        }) else u_mem;
                        self.victim_splits[pick.victim] = .{
                            .block = b,
                            .cluster_end = block_uses[steal_j].at,
                            .after_id = after_id,
                        };
                        try self.reloads.append(self.a, .{
                            .val = v,
                            .block = b,
                            .first_use = block_uses[idx].at,
                            .last_use = block_uses[steal_j].at,
                            .new_id = v_reg,
                        });
                        idx = steal_j + 1;
                    } else {
                        idx += 1;
                    }
                }
            }

            fn rename(self: *const Intra, reload_first: []const u32, v: Id, b: u32, at: u32, allow_reload: bool) Id {
                if (v >= self.f.insts.len) return v;
                if (allow_reload) {
                    for (self.reloads.items[reload_first[v]..reload_first[v + 1]]) |rel| {
                        if (rel.block == b and at >= rel.first_use and at <= rel.last_use) return rel.new_id;
                    }
                }
                const ds = self.def_splits[v];
                if (ds.mem_id != NONE and (b != ds.block or at > ds.last_use)) return ds.mem_id;
                const vs = self.victim_splits[v];
                if (vs.after_id != NONE and (b != vs.block or at > vs.cluster_end)) return vs.after_id;
                return v;
            }

            fn build(self: *Intra, out_a: Allocator) !Edit.Parted {
                const tmp = self.a;
                const f = self.f;
                const n = f.insts.len;
                const ins_len = self.inserts.items.len;
                assert(ins_len > 0);

                // Sort reloads by `(val, block, first_use)` and index by `val` for O(1) lookup.
                mem.sort(Reload, self.reloads.items, {}, struct {
                    fn before(_: void, x: Reload, y: Reload) bool {
                        if (x.val != y.val) return x.val < y.val;
                        if (x.block != y.block) return x.block < y.block;
                        return x.first_use < y.first_use;
                    }
                }.before);
                const reload_first = try tmp.alloc(u32, n + 1);
                @memset(reload_first, 0);
                var r_idx: usize = 0;
                for (0..n) |v| {
                    reload_first[v] = @intCast(r_idx);
                    while (r_idx < self.reloads.items.len and self.reloads.items[r_idx].val == v) : (r_idx += 1) {}
                }
                reload_first[n] = @intCast(r_idx);

                const by_pos = try tmp.alloc(u32, ins_len);
                for (by_pos, 0..) |*x, i| x.* = @intCast(i);
                mem.sort(u32, by_pos, self.inserts.items, struct {
                    fn before(all: []const Insert, x: u32, y: u32) bool {
                        if (all[x].at != all[y].at) return all[x].at < all[y].at;
                        if (all[x].order != all[y].order) return all[x].order < all[y].order;
                        return all[x].seq < all[y].seq;
                    }
                }.before);

                const out = try out_a.create(Function);
                out.* = f.emptyBody();
                try out.blocks.appendSlice(out_a, f.blocks.items);
                try out.block_preds.appendSlice(out_a, f.block_preds.items);
                try out.phi_incomings.appendSlice(out_a, f.phi_incomings.items);
                try out.call_args.appendSlice(out_a, f.call_args.items);
                try out.insts.ensureTotalCapacity(out_a, n + ins_len);

                const map = try out_a.alloc(Id, n + ins_len);
                const given = try tmp.alloc(Given, n + ins_len);
                var next_ins: usize = 0;
                for (f.blocks.items, out.blocks.items, 0..) |block, *to, b_usize| {
                    const b: u32 = @intCast(b_usize);
                    to.inst_start = @intCast(out.insts.len);
                    for (block.inst_start..block.inst_end) |i_usize| {
                        const i: u32 = @intCast(i_usize);
                        while (next_ins < by_pos.len and
                            self.inserts.items[by_pos[next_ins]].at == i) : (next_ins += 1)
                        {
                            const k = by_pos[next_ins];
                            const ins = self.inserts.items[k];
                            map[n + k] = @intCast(out.insts.len);
                            given[out.insts.len] = ins.given;
                            out.insts.appendAssumeCapacity(.{ .op = .copy, .ty = ins.ty, .lhs = ins.src });
                        }
                        map[i] = @intCast(out.insts.len);
                        const ds = self.def_splits[i];
                        if (ds.mem_id != NONE) {
                            given[out.insts.len] = .{ .web = @intCast(n + ins_len + i), .place = ds.reg };
                        } else {
                            const loc = self.plan.at(i);
                            given[out.insts.len] = .{
                                .web = self.plan.placing.webs.find(i),
                                .place = if (loc.tag == .reg) @intCast(loc.val) else Given.memory,
                            };
                        }
                        var inst = f.insts.get(i);
                        if (inst.op == .phi) {
                            const dst_web = self.plan.placing.webs.find(@intCast(i));
                            const dst_loc = self.plan.at(@intCast(i));
                            for (out.phi_incomings.items[inst.lhs..][0..inst.rhs]) |*inc| {
                                const allow_reload = self.plan.placing.webs.find(inc.value) != dst_web and
                                    !std.meta.eql(self.plan.at(inc.value), dst_loc);
                                inc.value = self.rename(
                                    reload_first,
                                    inc.value,
                                    inc.block,
                                    f.blocks.items[inc.block].inst_end - 1,
                                    allow_reload,
                                );
                            }
                        } else {
                            if (inst.op.operands() == .arguments or inst.op.operands() == .indirect) {
                                for (out.call_args.items[inst.lhs..][0..inst.rhs], f.callArgsOf(i)) |*arg, opnd| {
                                    arg.* = self.rename(reload_first, opnd, b, i, true);
                                }
                            }
                            var uses = inst.directOperands();
                            while (uses.next()) |use| {
                                use.setDirect(
                                    &inst,
                                    if (use.value == NONE) NONE else self.rename(reload_first, use.value, b, i, true),
                                );
                            }
                        }
                        out.insts.appendAssumeCapacity(inst);
                    }
                    to.inst_end = @intCast(out.insts.len);
                }
                assert(next_ins == by_pos.len);
                assert(out.insts.len == map.len);
                ssa.remap.values(out, map);
                return .{ .func = out, .given = given, .map = map[0..n] };
            }

            fn run(
                out_a: Allocator,
                tmp: Allocator,
                plan: *const Plan,
                mode: anytype,
                masks: ?[]const u32,
                fp_masks: ?[]const u16,
            ) !?Result {
                var self = (try Intra.init(tmp, plan)) orelse return null;
                const f = plan.func;
                const ops = f.insts.items(.op);
                const tys = f.insts.items(.ty);

                var cands: ArrayList(Id) = .empty;
                for (0..f.insts.len) |v| {
                    if (plan.alive.of(v).len == 0 or plan.at(@intCast(v)).tag != .spill) continue;
                    if (plan.folded[v]) continue;
                    if (!tys[v].isIntOrPtr() or plan.placing.isRematWeb(@intCast(v))) continue;
                    if (ops[v] == .param and plan.alive.home[v] != 0) continue;
                    if (self.usesOf(@intCast(v)).len == 0) continue;
                    try cands.append(tmp, @intCast(v));
                }
                if (cands.items.len == 0) return null;
                mem.sort(Id, cands.items, plan.worth, struct {
                    fn before(worth: []const u64, x: Id, y: Id) bool {
                        return if (worth[x] != worth[y]) worth[x] > worth[y] else x < y;
                    }
                }.before);

                const limit = @min(cands.items.len, max_intra_candidates);
                for (cands.items[0..limit]) |v| {
                    if (self.inserts.items.len + 3 > max_intra_splits or self.steps >= max_intra_steps) break;
                    const all_uses = self.usesOf(v);
                    var pos: usize = 0;
                    while (pos < all_uses.len) {
                        const b = all_uses[pos].block;
                        var end = pos + 1;
                        while (end < all_uses.len and all_uses[end].block == b) : (end += 1) {}
                        const slice = all_uses[pos..end];
                        const skip = if (self.inserts.items.len + 1 <= max_intra_splits)
                            try self.tryDefSplit(v, b, slice)
                        else
                            0;
                        try self.fillClusters(v, b, slice, skip);
                        pos = end;
                    }
                }
                if (self.inserts.items.len == 0) return null;
                const parted = try self.build(out_a);
                const now = try out_a.create(Plan);
                now.* = try Plan.initWithFp(out_a, parted.func, mode, masks, fp_masks, parted.given);
                if (!(@import("builtin").is_test and always_in_test) and now.cost() >= plan.cost()) return null;
                return .{ .plan = now, .map = parted.map };
            }
        };
    };
}

const Sample = struct {
    /// Two loops one after the other. `inner` is read in the first only, and lives across a rare call behind it.
    /// `across` lives through the first loop without a read in it.
    fn function(a: Allocator) !Function {
        var b = try ssa.SsaBuilder.init(a, "lives", &.{ .ptr, .u64, .u64, .u64 }, .u64);
        const entry = try b.createBlock();
        const loop = try b.createBlock();
        const middle = try b.createBlock();
        const slow = try b.createBlock();
        const last = try b.createBlock();
        const exit = try b.createBlock();
        b.switchToBlock(entry);
        try b.sealBlock(entry);
        const p = try b.param(0);
        const inner = try b.param(1);
        const across = try b.param(2);
        const turns = try b.param(3);
        try b.declareVar(0, .u64);
        try b.declareVar(1, .u64);
        try b.writeVar(0, entry, turns);
        try b.writeVar(1, entry, turns);
        try b.jump(loop);
        b.switchToBlock(loop);
        const left = try b.sub(try b.readVar(0, loop), try b.load64(p, 8));
        const sum = try b.add(try b.bitXor(try b.readVar(1, loop), inner), try b.load64(p, 16));
        try b.store64(p, sum, 0);
        try b.writeVar(0, loop, left);
        try b.writeVar(1, loop, sum);
        try b.branch(left, loop, middle);
        try b.sealBlock(loop);
        b.switchToBlock(middle);
        try b.sealBlock(middle);
        try b.branch(sum, last, slow);
        b.switchToBlock(slow);
        try b.sealBlock(slow);
        const answer = try b.call(0, .u64, &.{sum});
        try b.store64(p, answer, 24);
        try b.jump(last);
        b.switchToBlock(last);
        const again = try b.sub(try b.readVar(0, last), try b.load64(p, 32));
        try b.store64(p, try b.bitXor(again, across), 40);
        try b.writeVar(0, last, again);
        try b.branch(again, last, exit);
        try b.sealBlock(last);
        b.switchToBlock(exit);
        try b.sealBlock(exit);
        try b.ret(try b.add(inner, across));
        return b.finish();
    }

    /// Leaves the allocator the registers of `pool` alone.
    fn only(pool: []const u5) void {
        const regalloc = @import("regalloc.zig");
        regalloc.withheld = ~@as(u32, 0);
        for (pool) |r| regalloc.withheld &= ~(@as(u32, 1) << r);
    }
};

test "a value that waits through a loop gives its register to one that the loop reads" {
    const t = std.testing;
    const arm = @import("aarch64/regalloc.zig");
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const f = try Sample.function(a);
    defer @import("regalloc.zig").withheld = 0;
    var split: usize = 0;
    for (2..9) |n| {
        Sample.only(([_]u5{ 9, 10, 11, 12, 13, 14, 15, 1 })[0..n]);
        const whole = try Whole.init(a, &f, .native, null, &.{});
        const x = try arm.Splits.run(a, &f, .native, null);
        try t.expect(x.plan.cost() <= whole.cost());
        if (x.map.len == 0) continue;
        split += 1;
        try t.expect(x.plan.cost() < whole.cost());
        try t.expect(x.plan.func.insts.len > f.insts.len);
        // What is new is in a register or takes a value out of one.
        const ops = x.plan.func.insts.items(.op);
        for (f.blocks.items, x.plan.func.blocks.items) |old, new| {
            try t.expect(new.inst_end - new.inst_start >= old.inst_end - old.inst_start);
        }
        try t.expect(mem.findScalar(ssa.Op, ops, .copy) != null or
            mem.count(ssa.Op, ops, &.{.phi}) > mem.count(ssa.Op, f.insts.items(.op), &.{.phi}));
    }
    try t.expect(split != 0);
}

const Whole = @import("aarch64/regalloc.zig").Splits.Plan;

test "the proof of a split finds each wrong name" {
    const t = std.testing;
    const arm = @import("aarch64/regalloc.zig");
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const f = try Sample.function(a);
    defer @import("regalloc.zig").withheld = 0;
    var planted: usize = 0;
    for (2..9) |n| {
        Sample.only(([_]u5{ 9, 10, 11, 12, 13, 14, 15, 1 })[0..n]);
        const x = try arm.Splits.run(a, &f, .native, null);
        if (x.map.len == 0) continue;
        const good = x.plan.func;
        try splits_check.prove(a, &f, good, x.map);
        // Each read of a word reads each other word in turn. Another name of the same value may be right, if it is made
        // on every way before.
        for (0..good.insts.len) |i| {
            var uses = good.operands(i);
            var k: usize = 0;
            while (uses.next()) |use| : (k += 1) {
                for (good.insts.items(.ty), 0..) |ty, v| {
                    if (v == use.value or ty != good.insts.items(.ty)[use.value]) continue;
                    if (originOf(good, x.map, @intCast(v)) == originOf(good, x.map, use.value)) continue;
                    var bad = try good.clone(a);
                    replace(&bad, i, k, @intCast(v));
                    var fault: splits_check.Fault = .{};
                    try t.expectError(error.WrongAllocation, splits_check.run(a, &f, &bad, x.map, &fault));
                    try t.expect(fault.what.len != 0);
                    planted += 1;
                }
            }
        }
    }
    try t.expect(planted > 100);
}

/// The old value behind a name, found by walking and not as the proof does it.
fn originOf(f: *const Function, map: []const Id, v: Id) Id {
    var x = v;
    for (0..f.insts.len) |_| {
        if (mem.findScalar(Id, map, x)) |old| return @intCast(old);
        x = if (f.insts.items(.op)[x] == .copy) f.insts.items(.lhs)[x] else for (f.phiArgsOf(x)) |inc| {
            if (inc.value != x) break inc.value;
        } else unreachable;
    }
    unreachable;
}

/// Makes input `k` of instruction `i` read `v`.
fn replace(f: *Function, i: usize, k: usize, v: Id) void {
    var inst = f.insts.get(i);
    var direct = inst.directOperands();
    var at: usize = 0;
    while (direct.next()) |use| : (at += 1) {
        if (at == k) {
            use.setDirect(&inst, v);
            return f.insts.set(i, inst);
        }
    }
    const start = inst.lhs + k - at;
    if (inst.op == .phi) f.phi_incomings.items[start].value = v else f.call_args.items[start] = v;
}

fn x86TestArch(comptime win: bool) type {
    return @import("regalloc.zig").For(struct {
        pub const CodegenMode = @import("x86_64.zig").CodegenMode;
        pub const CodegenError = @import("x86_64.zig").CodegenError;
        pub const MAX_PARAMS = 16;
        pub const row = ssa.convention.of(if (win) .win64 else .sysv);
        pub const LINK_REGISTER = false;
        pub const THREAD_LOST: ?u16 = null;
        pub const REMAT_CONSTANTS = true;
        pub const SAVES = true;
        pub const TWO_ADDRESS = true;
        pub const MAX_REGS = 16;
        pub const ARG_REGS: []const u5 = row.gp;
        pub const RESULT_REGS: []const u5 = row.result_gp;
        pub const CALLER_REGS: []const u5 = if (win) &.{ 1, 2, 8, 9 } else &.{ 7, 6, 8, 9 };
        pub const NATIVE_CALLER_REGS = CALLER_REGS;
        pub const CALLEE_REGS_NATIVE: []const u5 = if (win) &.{ 3, 6, 7, 12, 13, 14 } else &.{ 3, 12, 13, 14 };
        pub const FP_CALLER_REGS: []const u5 = &.{ 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15 };
        pub const FP_CALLEE_REGS_NATIVE: []const u5 = &.{};
        pub const MAX_FRAME = math.maxInt(u24);

        pub fn guardedFrame(_: CodegenMode) bool {
            return false;
        }

        pub fn validAlignment(_: u32) bool {
            return true;
        }

        pub fn vectorKeepsWords(_: ?ssa.VectorOp) bool {
            return true;
        }

        pub fn savedVector(_: u5) bool {
            return false;
        }

        pub fn canFoldConst(_: *const Function, _: Id, _: u32, _: bool) bool {
            return false;
        }

        pub fn prefersRegister(_: *const Function, _: u32, _: []const u32) bool {
            return false;
        }

        pub fn constMaterializeCost(_: u64) u32 {
            return 1;
        }

        pub fn canRepeat(_: ssa.VectorOp, _: u64) bool {
            return false;
        }

        pub fn calleeRegs(_: *const Function, _: CodegenMode) []const u5 {
            return CALLEE_REGS_NATIVE;
        }

        pub fn fpClobbers(_: *const Function, _: usize, _: ?[]const u16) u16 {
            return 0;
        }
    });
}

const X86TestArch = x86TestArch(false);
const X86WinTestArch = x86TestArch(true);

fn countX86SpillMem(bytes: []const u8) !u32 {
    const dec = @import("x86_64/regalloc_decode.zig").Decoder{ .code = bytes };
    const check = @import("regalloc_check.zig");
    var spills: u32 = 0;
    var pos: u32 = 0;
    while (pos < bytes.len) {
        const s = dec.decode(pos) orelse return error.InvalidInstruction;
        if ((s.kind == .load or s.kind == .store) and s.base == check.SP) spills += 1;
        pos = s.next;
    }
    try std.testing.expectEqual(@as(u32, @intCast(bytes.len)), pos);
    return spills;
}

test "splits keeps a value in a caller-saved register across a call-free loop while live across a cold call" {
    const t = std.testing;
    const x86 = @import("x86_64.zig");
    const regalloc = @import("regalloc.zig");
    const JitArena = @import("jit.zig").JitArena;
    const builtin = @import("builtin");
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();

    // Helper callee that returns arg0 ^ 0x55.
    var callee_b = try ssa.SsaBuilder.init(a, "cold_callee", &.{.u64}, .u64);
    callee_b.switchToBlock(try callee_b.createBlock());
    try callee_b.ret(try callee_b.bitXor(try callee_b.param(0), try callee_b.constU64(0x55)));
    const callee_fn = try callee_b.finish();

    // `hot_key` is read inside a call-free hot loop (`often = 8192`) and also lives across 6 calls
    // in `after` (`call_save_cost = 12288 > worth = 10240`). With only caller-saved registers available,
    // whole-function allocation MUST spill `hot_key`, and call-free splitting MUST move it into a
    // caller-saved register inside the hot loop with zero in-loop spills.
    var b = try ssa.SsaBuilder.init(a, "call_free_loop", &.{ .u64, .u64, .u64 }, .u64);
    const entry = try b.createBlock();
    const loop = try b.createBlock();
    const after = try b.createBlock();
    b.switchToBlock(entry);
    try b.sealBlock(entry);
    const n = try b.param(0);
    const hot_key = try b.param(1);
    const seed = try b.param(2);
    try b.declareVar(0, .u64);
    try b.declareVar(1, .u64);
    try b.writeVar(0, entry, n);
    try b.writeVar(1, entry, seed);
    try b.jump(loop);

    b.switchToBlock(loop);
    const i = try b.readVar(0, loop);
    const acc = try b.readVar(1, loop);
    const s1 = try b.bitXor(acc, hot_key);
    const s2 = try b.add(s1, i);
    const next_i = try b.sub(i, try b.constU64(1));
    try b.writeVar(0, loop, next_i);
    try b.writeVar(1, loop, s2);
    try b.branch(next_i, loop, after);
    try b.sealBlock(loop);

    b.switchToBlock(after);
    try b.sealBlock(after);
    var called = s2;
    for (0..6) |_| called = try b.call(0, .u64, &.{called});
    try b.ret(try b.add(called, hot_key));
    const f = try b.finish();

    const prev = regalloc.withheld;
    defer regalloc.withheld = prev;
    Sample.only(&.{ 7, 6, 8, 9 });
    const X86Splits = For(X86TestArch);
    const whole = try X86Splits.Plan.init(a, &f, .native, null, &.{});
    const hot_key_id: Id = for (f.insts.items(.op), f.insts.items(.aux), 0..) |op, aux, idx| {
        if (op == .param and aux == 1) break @intCast(idx);
    } else unreachable;
    try t.expectEqual(.spill, whole.at(hot_key_id).tag);

    const split = try X86Splits.run(a, &f, .native, null);
    try t.expect(split.map.len != 0);
    try t.expect(split.plan.cost() < whole.cost());
    try splits_check.prove(a, &f, split.plan.func, split.map);

    // Every value produced or read inside the hot loop (excluding one-time entry phi inputs)
    // must live in a register (zero spill traffic inside the hot loop).
    const hot_blk = split.plan.func.blocks.items[loop];
    for (hot_blk.inst_start..hot_blk.inst_end) |idx| {
        if (split.plan.alive.of(idx).len != 0) {
            const loc = split.plan.at(@intCast(idx));
            try t.expect(loc.tag == .reg or loc.tag == .remat);
        }
        var uses = split.plan.func.operands(idx);
        while (uses.next()) |u| {
            if (u.block != null and u.block.? != loop) continue;
            const loc = split.plan.at(u.value);
            try t.expect(loc.tag == .reg or loc.tag == .remat);
        }
    }

    var m: ssa.Module = .{};
    _ = try m.addFunction(a, callee_fn);
    _ = try m.addFunction(a, f);
    // Compile and JIT-execute under the same constrained register bank, exercising both the hot loop and calls.
    var img = try x86.compileModule(a, &m, .native);
    defer img.deinit(a);
    if (builtin.cpu.arch == .x86_64 and builtin.os.tag == .linux) {
        var jit = try JitArena.load(a, &img);
        defer jit.deinit();
        const run = try jit.getFn(*const fn (u64, u64, u64) callconv(.c) u64, 1);
        const got = run(10, 7, 19);
        var acc_exp: u64 = 19;
        var ii: u64 = 10;
        while (ii > 0) : (ii -= 1) acc_exp = (acc_exp ^ 7) +% ii;
        // 6 XORs with 0x55 cancel out.
        try t.expectEqual(acc_exp +% 7, got);
    }
}

test "splits evicts a long-lived outer victim across two disjoint hot loops" {
    const t = std.testing;
    const x86 = @import("x86_64.zig");
    const JitArena = @import("jit.zig").JitArena;
    const builtin = @import("builtin");
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();

    // Three sequential loops: `outer0` is read 4 times in `mid_loop` so it wins the spare
    // register in the whole-function allocation while `hot1` (loop1) and `hot2` (loop2) spill.
    // Splitting must evict `outer0` in `loop1`, reload it into its register for `mid_loop`,
    // and evict the already-cut `outer0` a second time in `loop2`.
    var b = try ssa.SsaBuilder.init(a, "two_loops", &.{ .u64, .u64, .u64, .u64, .u64 }, .u64);
    const entry = try b.createBlock();
    const loop1 = try b.createBlock();
    const mid_pre = try b.createBlock();
    const mid_loop = try b.createBlock();
    const loop2_pre = try b.createBlock();
    const loop2 = try b.createBlock();
    const exit = try b.createBlock();
    b.switchToBlock(entry);
    try b.sealBlock(entry);
    const n = try b.param(0);
    const outer0 = try b.param(1);
    const hot1 = try b.param(2);
    const hot2 = try b.param(3);
    const seed = try b.param(4);
    try b.declareVar(0, .u64);
    try b.declareVar(1, .u64);
    try b.writeVar(0, entry, n);
    try b.writeVar(1, entry, seed);
    try b.jump(loop1);

    b.switchToBlock(loop1);
    const idx1 = try b.readVar(0, loop1);
    const a1 = try b.readVar(1, loop1);
    const t1 = try b.add(try b.bitXor(a1, hot1), try b.add(idx1, hot1));
    const ni1 = try b.sub(idx1, try b.constU64(1));
    try b.writeVar(0, loop1, ni1);
    try b.writeVar(1, loop1, t1);
    try b.branch(ni1, loop1, mid_pre);
    try b.sealBlock(loop1);

    b.switchToBlock(mid_pre);
    try b.sealBlock(mid_pre);
    try b.writeVar(0, mid_pre, n);
    try b.writeVar(1, mid_pre, t1);
    try b.jump(mid_loop);

    b.switchToBlock(mid_loop);
    const idxm = try b.readVar(0, mid_loop);
    const am = try b.readVar(1, mid_loop);
    const m0 = try b.bitXor(am, outer0);
    const m1 = try b.add(m0, outer0);
    const m2 = try b.bitXor(m1, outer0);
    const tm = try b.add(m2, try b.add(idxm, outer0));
    const nim = try b.sub(idxm, try b.constU64(1));
    try b.writeVar(0, mid_loop, nim);
    try b.writeVar(1, mid_loop, tm);
    try b.branch(nim, mid_loop, loop2_pre);
    try b.sealBlock(mid_loop);

    b.switchToBlock(loop2_pre);
    try b.sealBlock(loop2_pre);
    try b.writeVar(0, loop2_pre, n);
    try b.writeVar(1, loop2_pre, tm);
    try b.jump(loop2);

    b.switchToBlock(loop2);
    const idx2 = try b.readVar(0, loop2);
    const a2 = try b.readVar(1, loop2);
    const t2 = try b.add(try b.bitXor(a2, hot2), try b.add(idx2, hot2));
    const ni2 = try b.sub(idx2, try b.constU64(1));
    try b.writeVar(0, loop2, ni2);
    try b.writeVar(1, loop2, t2);
    try b.branch(ni2, loop2, exit);
    try b.sealBlock(loop2);

    b.switchToBlock(exit);
    try b.sealBlock(exit);
    try b.ret(try b.add(try b.add(t2, outer0), try b.add(hot1, hot2)));
    const f = try b.finish();

    // Constrain to 4 GP registers during both split planning and x86-64 emission/JIT execution.
    const regalloc = @import("regalloc.zig");
    const prev = regalloc.withheld;
    defer regalloc.withheld = prev;
    Sample.only(&.{ 7, 6, 8, 3 });
    const X86Splits = For(X86TestArch);
    const whole = try X86Splits.Plan.init(a, &f, .native, null, &.{});
    const outer_id: Id = for (f.insts.items(.op), f.insts.items(.aux), 0..) |op, aux, idx| {
        if (op == .param and aux == 1) break @intCast(idx);
    } else unreachable;
    const hot1_id: Id = for (f.insts.items(.op), f.insts.items(.aux), 0..) |op, aux, idx| {
        if (op == .param and aux == 2) break @intCast(idx);
    } else unreachable;
    const hot2_id: Id = for (f.insts.items(.op), f.insts.items(.aux), 0..) |op, aux, idx| {
        if (op == .param and aux == 3) break @intCast(idx);
    } else unreachable;
    try t.expectEqual(.reg, whole.at(outer_id).tag);
    try t.expectEqual(.spill, whole.at(hot1_id).tag);
    try t.expectEqual(.spill, whole.at(hot2_id).tag);

    const split = try X86Splits.run(a, &f, .native, null);
    try t.expect(split.map.len != 0);
    try t.expect(split.plan.cost() < whole.cost());
    try splits_check.prove(a, &f, split.plan.func, split.map);

    // `hot1` in loop1, `outer0` in mid_loop, and `hot2` in loop2 must all be in registers.
    for ([_]u32{ loop1, mid_loop, loop2 }) |blk_id| {
        const blk = split.plan.func.blocks.items[blk_id];
        for (blk.inst_start..blk.inst_end) |idx| {
            const op = split.plan.func.insts.items(.op)[idx];
            if (op == .bit_xor) {
                const rhs = split.plan.func.insts.items(.rhs)[idx];
                try t.expectEqual(.reg, split.plan.at(rhs).tag);
            }
        }
    }
    // Verify that `outer0` is evicted to memory in loop1, regains a register before/in mid_loop,
    // and reuses its dominating loop1 spill copy after loop2 without emitting a redundant store-back in loop2.
    var evict_loop1 = false;
    var regain_mid = false;
    var evict_loop2 = false;
    var loop1_spill_id: Id = NONE;
    for (0..split.plan.func.insts.len) |idx| {
        if (mem.findScalar(Id, split.map, @intCast(idx)) != null) continue;
        if (originOf(split.plan.func, split.map, @intCast(idx)) != outer_id) continue;
        const blk = split.plan.alive.home[idx];
        const tag = split.plan.at(@intCast(idx)).tag;
        if (blk == loop1 and tag == .spill) {
            evict_loop1 = true;
            loop1_spill_id = @intCast(idx);
        }
        if ((blk == mid_pre or blk == mid_loop) and tag == .reg) regain_mid = true;
        if (blk == loop2 and tag == .spill) evict_loop2 = true;
    }
    try t.expect(evict_loop1 and regain_mid and !evict_loop2);
    const exit_blk = split.plan.func.blocks.items[exit];
    var exit_reads_loop1_spill = false;
    for (exit_blk.inst_start..exit_blk.inst_end) |idx| {
        const inst = split.plan.func.insts.get(idx);
        if ((inst.op == .copy and inst.lhs == loop1_spill_id) or
            (inst.op == .add and (inst.lhs == loop1_spill_id or inst.rhs == loop1_spill_id)))
        {
            exit_reads_loop1_spill = true;
        }
    }
    try t.expect(exit_reads_loop1_spill);

    var m: ssa.Module = .{};
    _ = try m.addFunction(a, f);
    var img = try x86.compileModule(a, &m, .native);
    defer img.deinit(a);
    if (builtin.cpu.arch == .x86_64 and builtin.os.tag == .linux) {
        var jit = try JitArena.load(a, &img);
        defer jit.deinit();
        const run = try jit.getFn(*const fn (u64, u64, u64, u64, u64) callconv(.c) u64, 0);
        const got = run(8, 100, 11, 23, 5);
        var acc_exp: u64 = 5;
        var ii: u64 = 8;
        while (ii > 0) : (ii -= 1) acc_exp = (acc_exp ^ 11) +% (ii +% 11);
        ii = 8;
        while (ii > 0) : (ii -= 1) acc_exp = (((acc_exp ^ 100) +% 100) ^ 100) +% (ii +% 100);
        ii = 8;
        while (ii > 0) : (ii -= 1) acc_exp = (acc_exp ^ 23) +% (ii +% 23);
        try t.expectEqual(acc_exp +% 100 +% 11 +% 23, got);
    }
}

test "splits excludes late parameters defined outside entry from splitting and eviction" {
    const t = std.testing;
    const x86 = @import("x86_64.zig");
    const regalloc = @import("regalloc.zig");
    const JitArena = @import("jit.zig").JitArena;
    const builtin = @import("builtin");
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();

    var b = try ssa.SsaBuilder.init(a, "late_param_split", &.{ .u64, .u64, .u64, .u64, .u64 }, .u64);
    const entry = try b.createBlock();
    const loop = try b.createBlock();
    const loop2 = try b.createBlock();
    const exit = try b.createBlock();
    b.switchToBlock(entry);
    try b.sealBlock(entry);
    const n = try b.param(0);
    const hot = try b.param(2);
    const extra = try b.param(3);
    const outer = try b.param(4);
    try b.declareVar(0, .u64);
    try b.declareVar(1, .u64);
    try b.declareVar(2, .u64);
    try b.writeVar(0, entry, n);
    try b.writeVar(1, entry, extra);
    try b.writeVar(2, entry, n);
    try b.jump(loop);

    b.switchToBlock(loop);
    const i = try b.readVar(0, loop);
    const acc = try b.readVar(1, loop);
    const next_acc = try b.add(try b.bitXor(acc, hot), try b.add(i, hot));
    const next_i = try b.sub(i, try b.constU64(1));
    try b.writeVar(0, loop, next_i);
    try b.writeVar(1, loop, next_acc);
    try b.branch(next_i, loop, loop2);
    try b.sealBlock(loop);

    b.switchToBlock(loop2);
    const j = try b.readVar(2, loop2);
    const acc2 = try b.readVar(1, loop2);
    const next_acc2 = try b.add(try b.bitXor(acc2, outer), try b.add(j, outer));
    const next_j = try b.sub(j, try b.constU64(1));
    try b.writeVar(2, loop2, next_j);
    try b.writeVar(1, loop2, next_acc2);
    try b.branch(next_j, loop2, exit);
    try b.sealBlock(loop2);

    b.switchToBlock(exit);
    try b.sealBlock(exit);
    // Late `.param` instruction placed outside block 0.
    const late = try b.param(1);
    try b.ret(try b.add(try b.add(next_acc2, late), try b.add(hot, outer)));
    const f = try b.finish();

    const prev = regalloc.withheld;
    defer regalloc.withheld = prev;
    Sample.only(&.{ 7, 6, 3 });
    const X86Splits = For(X86TestArch);
    const split = try X86Splits.run(a, &f, .native, null);
    try t.expect(split.map.len != 0);
    try splits_check.prove(a, &f, split.plan.func, split.map);
    // Locate the late `.param` in `f` and verify it was never split or given fresh copies.
    const late_id: Id = @intCast(mem.findScalarLast(ssa.Op, f.insts.items(.op), .param).?);
    try t.expect(split.plan.alive.home[split.map[late_id]] == exit);
    try t.expectEqual(.param, split.plan.func.insts.items(.op)[split.map[late_id]]);
    for (0..split.plan.func.insts.len) |idx| {
        if (mem.findScalar(Id, split.map, @intCast(idx)) != null) continue;
        try t.expect(originOf(split.plan.func, split.map, @intCast(idx)) != late_id);
    }

    var m: ssa.Module = .{};
    _ = try m.addFunction(a, f);
    var img = try x86.compileModule(a, &m, .native);
    defer img.deinit(a);
    if (builtin.cpu.arch == .x86_64 and builtin.os.tag == .linux) {
        var jit = try JitArena.load(a, &img);
        defer jit.deinit();
        const run = try jit.getFn(*const fn (u64, u64, u64, u64, u64) callconv(.c) u64, 0);
        var exp: u64 = 9;
        var ii: u64 = 6;
        while (ii > 0) : (ii -= 1) exp = (exp ^ 13) +% (ii +% 13);
        ii = 6;
        while (ii > 0) : (ii -= 1) exp = (exp ^ 77) +% (ii +% 77);
        try t.expectEqual(exp +% 42 +% 13 +% 77, run(6, 42, 13, 9, 77));
    }
}

test "splits handles a 128-block high-pressure function with nested hot loop cleanly" {
    const t = std.testing;
    const x86 = @import("x86_64.zig");
    const opt = @import("../ir/opt.zig");
    const JitArena = @import("jit.zig").JitArena;
    const builtin = @import("builtin");
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();

    // 60 diamond cold blocks (120 blocks) + entry + outer loop + inner hot loop + exit = >124 blocks,
    // with 18 live values across the function and a nested hot loop.
    var b = try ssa.SsaBuilder.init(a, "big_nested", &.{ .u64, .u64, .u64, .u64, .u64, .u64 }, .u64);
    const entry = try b.createBlock();
    b.switchToBlock(entry);
    try b.sealBlock(entry);
    const outer_n = try b.param(0);
    const inner_n = try b.param(1);
    const p2 = try b.param(2);
    const p3 = try b.param(3);
    const p4 = try b.param(4);
    const p5 = try b.param(5);
    var live: [16]Id = undefined;
    live[0] = try b.add(p2, p3);
    live[1] = try b.bitXor(p3, p4);
    live[2] = try b.add(p4, p5);
    live[3] = try b.sub(p5, p2);
    for (4..live.len) |k| {
        live[k] = try b.add(live[k - 4], try b.constU64(k * 7 + 1));
    }
    try b.declareVar(0, .u64);
    try b.declareVar(1, .u64);
    try b.declareVar(2, .u64);
    try b.writeVar(0, entry, outer_n);
    try b.writeVar(2, entry, live[0]);

    const outer_head = try b.createBlock();
    const inner_head = try b.createBlock();
    const outer_latch = try b.createBlock();
    const chain_start = try b.createBlock();
    try b.jump(outer_head);

    b.switchToBlock(outer_head);
    const oi = try b.readVar(0, outer_head);
    try b.writeVar(1, outer_head, inner_n);
    try b.jump(inner_head);

    b.switchToBlock(inner_head);
    const ii = try b.readVar(1, inner_head);
    const acc = try b.readVar(2, inner_head);
    const step1 = try b.add(acc, live[0]);
    const step2 = try b.bitXor(step1, live[1]);
    const step3 = try b.add(step2, live[2]);
    const step4 = try b.bitXor(step3, ii);
    const next_ii = try b.sub(ii, try b.constU64(1));
    try b.writeVar(1, inner_head, next_ii);
    try b.writeVar(2, inner_head, step4);
    try b.branch(next_ii, inner_head, outer_latch);
    try b.sealBlock(inner_head);

    b.switchToBlock(outer_latch);
    try b.sealBlock(outer_latch);
    const next_oi = try b.sub(oi, try b.constU64(1));
    try b.writeVar(0, outer_latch, next_oi);
    try b.branch(next_oi, outer_head, chain_start);
    try b.sealBlock(outer_head);

    // 60 cold diamond blocks (>120 blocks total) reading all 16 live values after the nested loop.
    var cur = chain_start;
    var cur_val = step4;
    for (0..60) |step| {
        const side_blk = try b.createBlock();
        const join_blk = try b.createBlock();
        b.switchToBlock(cur);
        try b.sealBlock(cur);
        try b.writeVar(2, cur, cur_val);
        const cond = try b.bitAnd(cur_val, try b.constU64(1));
        try b.branch(cond, side_blk, join_blk);

        b.switchToBlock(side_blk);
        try b.sealBlock(side_blk);
        try b.writeVar(2, side_blk, try b.add(cur_val, live[step % live.len]));
        try b.jump(join_blk);

        b.switchToBlock(join_blk);
        try b.sealBlock(join_blk);
        cur_val = try b.readVar(2, join_blk);
        cur = join_blk;
    }
    b.switchToBlock(cur);
    for (live) |v| cur_val = try b.add(cur_val, v);
    try b.ret(cur_val);
    const f = try b.finish();
    try t.expect(f.blocks.items.len > 120);

    const X86Splits = For(X86TestArch);
    const whole = try X86Splits.Plan.init(a, &f, .native, null, &.{});
    const split = try X86Splits.run(a, &f, .native, null);
    try t.expect(split.plan.cost() <= whole.cost());
    if (split.map.len != 0) try splits_check.prove(a, &f, split.plan.func, split.map);

    var m: ssa.Module = .{};
    _ = try m.addFunction(a, f);
    const saved_left_out = opt.passes.left_out;
    defer opt.passes.left_out = saved_left_out;
    opt.passes.left_out.insert(.splits);
    var img_no_split = try x86.compileModule(a, &m, .native);
    defer img_no_split.deinit(a);
    opt.passes.left_out = saved_left_out;
    var img = try x86.compileModule(a, &m, .native);
    defer img.deinit(a);
    try t.expect((try countX86SpillMem(img.functionBytes(0))) <= (try countX86SpillMem(img_no_split.functionBytes(0))));
    if (builtin.cpu.arch == .x86_64 and builtin.os.tag == .linux) {
        var jit = try JitArena.load(a, &img);
        defer jit.deinit();
        const run = try jit.getFn(*const fn (u64, u64, u64, u64, u64, u64) callconv(.c) u64, 0);
        const got = run(4, 5, 10, 20, 30, 40);
        var l_exp: [16]u64 = undefined;
        l_exp[0] = 10 +% 20;
        l_exp[1] = 20 ^ 30;
        l_exp[2] = 30 +% 40;
        l_exp[3] = 40 -% 10;
        for (4..l_exp.len) |k| l_exp[k] = l_exp[k - 4] +% (k * 7 + 1);
        var exp = l_exp[0];
        var o: u64 = 4;
        while (o > 0) : (o -= 1) {
            var j: u64 = 5;
            while (j > 0) : (j -= 1) exp = (((exp +% l_exp[0]) ^ l_exp[1]) +% l_exp[2]) ^ j;
        }
        for (0..60) |step| {
            if (exp & 1 != 0) exp = exp +% l_exp[step % l_exp.len];
        }
        for (l_exp) |v| exp = exp +% v;
        try t.expectEqual(exp, got);
    }
}

test "splits handles unwind landing-pad transitions and exact save prices" {
    const t = std.testing;
    const regalloc = @import("regalloc.zig");
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();

    var b = try ssa.SsaBuilder.init(a, "unwind_split", &.{ .ptr, .u64, .u64, .u64, .u64 }, .u64);
    const entry = try b.createBlock();
    const call_blk = try b.createBlock();
    const normal = try b.createBlock();
    const pad = try b.createBlock();
    const loop = try b.createBlock();
    const exit = try b.createBlock();
    b.switchToBlock(entry);
    try b.sealBlock(entry);
    const fp = try b.param(0);
    const n = try b.param(1);
    const both = try b.param(2);
    const pad_only = try b.param(3);
    const seed = try b.param(4);
    try b.jump(call_blk);

    b.switchToBlock(call_blk);
    try b.sealBlock(call_blk);
    const call_res = try b.callIndirect(fp, .u64, &.{seed});
    try b.unwind(normal, pad);

    b.switchToBlock(normal);
    try b.sealBlock(normal);
    try b.declareVar(0, .u64);
    try b.declareVar(1, .u64);
    try b.writeVar(0, normal, n);
    try b.writeVar(1, normal, call_res);
    try b.jump(loop);

    b.switchToBlock(loop);
    const i = try b.readVar(0, loop);
    const acc = try b.readVar(1, loop);
    const next_acc = try b.add(try b.bitXor(acc, both), try b.add(i, both));
    const next_i = try b.sub(i, try b.constU64(1));
    try b.writeVar(0, loop, next_i);
    try b.writeVar(1, loop, next_acc);
    try b.branch(next_i, loop, exit);
    try b.sealBlock(loop);

    b.switchToBlock(exit);
    try b.sealBlock(exit);
    try b.ret(try b.add(next_acc, both));

    b.switchToBlock(pad);
    try b.sealBlock(pad);
    _ = try b.caught(.cleanup);
    try b.ret(try b.add(both, pad_only));

    const f = try b.finish();
    const prev = regalloc.withheld;
    defer regalloc.withheld = prev;
    // Caller-saved only so the call-crossing value in the unwind block pays save costs
    // and `splits` splits the call-free loop into a register cleanly.
    Sample.only(&.{ 7, 6, 8 });
    const X86Splits = For(X86TestArch);
    const whole = try X86Splits.Plan.init(a, &f, .native, null, &.{});
    const p = &whole.placing;
    try t.expectEqual(@as(usize, 1), p.calls.len);
    const c = &p.calls[0];
    try t.expectEqual(pad, c.pad);

    // Find `both` (param 2, live on both normal return and landing pad) and `pad_only` (param 3, live only in pad).
    var both_w: Id = NONE;
    var pad_only_w: Id = NONE;
    for (f.insts.items(.op), f.insts.items(.aux), 0..) |op, aux, idx| {
        if (op == .param and aux == 2) both_w = p.webs.find(@intCast(idx));
        if (op == .param and aux == 3) pad_only_w = p.webs.find(@intCast(idx));
    }
    try t.expect(both_w != NONE and pad_only_w != NONE);
    const call_often: i64 = c.often;
    const pad_often: i64 = whole.often[pad];
    // `both` emits store + normal reload + pad reload; `pad_only` emits store + pad reload only.
    try t.expectEqual(2 * call_often + pad_often, p.savePrice(both_w, p.webs.web[both_w].spans, c));
    try t.expectEqual(call_often + pad_often, p.savePrice(pad_only_w, p.webs.web[pad_only_w].spans, c));

    const split = try X86Splits.run(a, &f, .native, null);
    try t.expect(split.map.len != 0);
    try t.expect(split.plan.cost() < whole.cost());
    try splits_check.prove(a, &f, split.plan.func, split.map);
}

test "splits handles negative-loss call-crossing victims and respects step and place budgets" {
    const t = std.testing;
    const regalloc = @import("regalloc.zig");
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();

    // Build a function where a call-crossing value lives in a caller-saved register across
    // a loop containing calls, so evicting it in that region produces a negative `loss()`.
    var b = try ssa.SsaBuilder.init(a, "neg_loss_budget", &.{ .ptr, .u64, .u64, .u64 }, .u64);
    const entry = try b.createBlock();
    const loop = try b.createBlock();
    const exit = try b.createBlock();
    b.switchToBlock(entry);
    try b.sealBlock(entry);
    const fp = try b.param(0);
    const n = try b.param(1);
    const victim = try b.param(2);
    const hot = try b.param(3);
    try b.declareVar(0, .u64);
    try b.declareVar(1, .u64);
    try b.writeVar(0, entry, n);
    try b.writeVar(1, entry, victim);
    try b.jump(loop);

    b.switchToBlock(loop);
    const i = try b.readVar(0, loop);
    const acc = try b.readVar(1, loop);
    const c1 = try b.callIndirect(fp, .u64, &.{acc});
    const c2 = try b.callIndirect(fp, .u64, &.{c1});
    const next_acc = try b.add(try b.add(c2, hot), hot);
    const next_i = try b.sub(i, try b.constU64(1));
    try b.writeVar(0, loop, next_i);
    try b.writeVar(1, loop, next_acc);
    try b.branch(next_i, loop, exit);
    try b.sealBlock(loop);

    b.switchToBlock(exit);
    try b.sealBlock(exit);
    try b.ret(try b.add(try b.add(next_acc, victim), hot));
    const f = try b.finish();

    const prev = regalloc.withheld;
    defer regalloc.withheld = prev;
    Sample.only(&.{7});
    const X86Splits = For(X86TestArch);
    var plan = try X86Splits.Plan.init(a, &f, .native, null, &.{});
    var search = (try X86Splits.Search.init(a, &plan)) orelse return error.TestUnexpectedResult;

    // Directly confirm `loss()` is negative when evicting a victim across 2 calls with 0 loop reads,
    // and that `edgeCost()` charges reg -> mem stores into coalesced phis even when `home == false`.
    const victim_id: Id = for (f.insts.items(.op), f.insts.items(.aux), 0..) |op, aux, idx| {
        if (op == .param and aux == 2) break plan.placing.webs.find(@intCast(idx));
    } else unreachable;
    search.side[loop] = 1;
    const evict_loss = try search.loss(victim_id, 1, 7);
    search.side[loop] = 0;
    try t.expect(evict_loss < 0);
    try t.expectEqual(@as(i64, 100), X86Splits.Search.edgeCost(true, false, false, true, 100));
    try t.expectEqual(@as(i64, 0), X86Splits.Search.edgeCost(true, false, false, false, 100));

    // Positive control: with room in `most_places` and sufficient gain to overcome call saves,
    // `theftWithSpans()` succeeds (requiring thief + >=1 uncut victim); with only one cut slot left, it returns null.
    const hot_id: Id = for (f.insts.items(.op), f.insts.items(.aux), 0..) |op, aux, idx| {
        if (op == .param and aux == 3) break plan.placing.webs.find(@intCast(idx));
    } else unreachable;
    const hot_life = try search.lifeOf(hot_id);
    const high_gain: i64 = 1_000_000;
    search.side[loop] = 1;
    const hot_spans = try search.spansOf(hot_id, hot_life, 1);
    const found = (try search.theftWithSpans(hot_id, 1, hot_spans, high_gain, 0, true)) orelse
        return error.TestUnexpectedResult;
    try t.expect(found.count >= 1);
    const cap_cuts = most_places / f.blocks.items.len;
    try search.cuts.resize(a, cap_cuts - 1);
    try t.expectEqual(
        @as(?X86Splits.Search.Theft, null),
        try search.theftWithSpans(hot_id, 1, hot_spans, high_gain, 0, true),
    );
    search.side[loop] = 0;
    search.cuts.items.len = 0;

    // Exhausting `steps` stops `fill()` and `take()` cleanly with zero additional cuts.
    search.steps = most_fill_steps;
    for (search.waiting) |w| try search.fill(w);
    search.steps = most_take_steps;
    for (search.waiting) |w| try search.take(w);
    try t.expectEqual(@as(usize, 0), search.cuts.items.len);

    // Full split run under tight bank still preserves verifier invariants.
    const split = try X86Splits.run(a, &f, .native, null);
    try t.expect(split.plan.cost() <= plan.cost());
    if (split.map.len != 0) try splits_check.prove(a, &f, split.plan.func, split.map);
}

test "splits promotes a spilled hot loop value into a register while leaving its cold trap arm in memory" {
    const t = std.testing;
    const regalloc = @import("regalloc.zig");
    const frequency = ssa.frequency;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();

    // Under a 3-register caller-saved bank, `hot_val` crosses 5 clobbering calls in `pre`
    // (save cost 10*once > worth 9*once+1, forcing a spill in the unsplit plan) and is read in `loop`
    // plus a cold callee + `.trap` arm. Splitting reloads `hot_val` into a register for `loop`,
    // leaves `cold_trap` in memory, strictly lowers cost, and passes `splits_check.prove`.
    var b = try ssa.SsaBuilder.init(a, "split_hot_vs_cold_trap", &.{ .u64, .u64, .u64 }, .u64);
    const entry = try b.createBlock();
    const pre = try b.createBlock();
    const loop = try b.createBlock();
    const exit = try b.createBlock();
    const cold_trap = try b.createBlock();
    const done = try b.createBlock();
    b.switchToBlock(entry);
    try b.sealBlock(entry);
    const n = try b.param(0);
    const seed = try b.param(1);
    const hot_val = try b.param(2);
    try b.jump(pre);
    b.switchToBlock(pre);
    try b.sealBlock(pre);
    var cur = seed;
    for (0..5) |_| cur = try b.call(1, .u64, &.{cur});
    try b.declareVar(0, .u64);
    try b.declareVar(1, .u64);
    try b.writeVar(0, pre, n);
    try b.writeVar(1, pre, cur);
    try b.jump(loop);
    b.switchToBlock(loop);
    const i = try b.readVar(0, loop);
    const acc = try b.readVar(1, loop);
    const next_acc = try b.bitXor(acc, hot_val);
    const next_i = try b.sub(i, try b.constU64(1));
    try b.writeVar(0, loop, next_i);
    try b.writeVar(1, loop, next_acc);
    try b.branch(next_i, loop, exit);
    try b.sealBlock(loop);
    b.switchToBlock(exit);
    try b.sealBlock(exit);
    try b.branch(next_acc, cold_trap, done);
    b.switchToBlock(cold_trap);
    try b.sealBlock(cold_trap);
    const err_res = try b.call(0, .u64, &.{hot_val});
    _ = try b.add(err_res, hot_val);
    try b.trap();
    b.switchToBlock(done);
    try b.sealBlock(done);
    try b.ret(next_acc);
    const f = try b.finish();

    const prev = regalloc.withheld;
    defer regalloc.withheld = prev;
    Sample.only(&.{ 7, 6, 8 });
    const X86Splits = For(X86TestArch);
    const masks = [_]u32{ 0xffff | frequency.rare, 0xffff };
    const whole = try X86Splits.Plan.init(a, &f, .native, &masks, &.{});
    try t.expect(whole.cold[cold_trap]);
    try t.expectEqual(frequency.cold_weight, whole.often[cold_trap]);
    const hot_param: Id = for (f.insts.items(.op), f.insts.items(.aux), 0..) |op, aux, idx| {
        if (op == .param and aux == 2) break @intCast(idx);
    } else unreachable;
    try t.expectEqual(.spill, whole.at(hot_param).tag);

    const split = try X86Splits.run(a, &f, .native, &masks);
    try t.expect(split.map.len != 0);
    try t.expect(split.plan.cost() < whole.cost());
    try splits_check.prove(a, &f, split.plan.func, split.map);
    // Inside `loop`, the value read by `bit_xor` must now reside in a register, while `cold_trap` reads memory.
    const sf = split.plan.func;
    const loop_blk = sf.blocks.items[loop];
    const loop_xor = mem.findScalarPos(ssa.Op, sf.insts.items(.op), loop_blk.inst_start, .bit_xor).?;
    const loop_hot_use = sf.insts.items(.rhs)[loop_xor];
    try t.expectEqual(.reg, split.plan.at(loop_hot_use).tag);
    const trap_blk = sf.blocks.items[cold_trap];
    const trap_call = mem.findScalarPos(ssa.Op, sf.insts.items(.op), trap_blk.inst_start, .call).?;
    const trap_arg = sf.callArgsOf(trap_call)[0];
    try t.expectEqual(.spill, split.plan.at(trap_arg).tag);
}

test "intra-block splitting keeps active entry and epilogue clusters in registers across a dormant gap" {
    const t = std.testing;
    const x86 = @import("x86_64.zig");
    const regalloc = @import("regalloc.zig");
    const opt = @import("../ir/opt.zig");
    const JitArena = @import("jit.zig").JitArena;
    const builtin = @import("builtin");
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();

    // Single-block function with 4 GPRs: `key` is read 4x at entry, dormant across a middle
    // region where 4 values (`m0..m3`) are each read 10x, then read 4x at the epilogue.
    // Whole-function allocation must spill `key` (all 4 GPRs go to `acc` + `m0..m3`), and
    // intra-block Def-Split + Cluster-Reload keeps `key` in a register during both active clusters.
    var b = try ssa.SsaBuilder.init(a, "intra_single_block", &.{ .u64, .u64 }, .u64);
    b.switchToBlock(try b.createBlock());
    try b.sealBlock(0);
    const key = try b.param(0);
    var acc = try b.param(1);
    inline for (0..4) |k| {
        acc = try b.add(try b.bitXor(acc, key), try b.constU64(k + 3));
    }
    var mid: [5]Id = undefined;
    inline for (0..5) |k| mid[k] = try b.add(acc, try b.constU64(k * 7 + 1));
    inline for (0..10) |_| {
        inline for (0..5) |k| acc = try b.bitXor(acc, mid[k]);
    }
    inline for (0..4) |k| {
        acc = try b.add(try b.bitXor(acc, key), try b.constU64(k + 19));
    }
    try b.ret(acc);
    const f = try b.finish();
    try t.expectEqual(@as(usize, 1), f.blocks.items.len);

    const prev = regalloc.withheld;
    defer regalloc.withheld = prev;
    Sample.only(&.{ 7, 6, 8, 9 });
    const X86Splits = For(X86TestArch);
    const whole = try X86Splits.Plan.init(a, &f, .native, null, &.{});
    const key_id: Id = for (f.insts.items(.op), f.insts.items(.aux), 0..) |op, aux, idx| {
        if (op == .param and aux == 0) break @intCast(idx);
    } else unreachable;
    try t.expectEqual(.spill, whole.at(key_id).tag);

    const split = try X86Splits.run(a, &f, .native, null);
    try t.expect(split.map.len != 0);
    try t.expect(split.plan.cost() < whole.cost());
    try splits_check.prove(a, &f, split.plan.func, split.map);

    var m: ssa.Module = .{};
    _ = try m.addFunction(a, f);
    const saved_left_out = opt.passes.left_out;
    defer opt.passes.left_out = saved_left_out;
    opt.passes.left_out.insert(.splits);
    var img_no_split = try x86.compileModule(a, &m, .native);
    defer img_no_split.deinit(a);
    opt.passes.left_out = saved_left_out;
    var img = try x86.compileModule(a, &m, .native);
    defer img.deinit(a);
    const mem_before = try countX86SpillMem(img_no_split.functionBytes(0));
    const mem_after = try countX86SpillMem(img.functionBytes(0));
    try t.expect(mem_after < mem_before);

    if (builtin.cpu.arch == .x86_64 and builtin.os.tag == .linux) {
        var jit = try JitArena.load(a, &img);
        defer jit.deinit();
        const run = try jit.getFn(*const fn (u64, u64) callconv(.c) u64, 0);
        const kv: u64 = 0x1234_5678_9abc_def0;
        var exp: u64 = 42;
        for (0..4) |k| exp = (exp ^ kv) +% (k + 3);
        var mv: [5]u64 = undefined;
        for (0..5) |k| mv[k] = exp +% (k * 7 + 1);
        for (0..10) |_| {
            for (0..5) |k| exp ^= mv[k];
        }
        for (0..4) |k| exp = (exp ^ kv) +% (k + 19);
        try t.expectEqual(exp, run(kv, 42));
    }
}

test "intra-block Belady stealing evicts a dormant register occupant for a dense active cluster" {
    const t = std.testing;
    const x86 = @import("x86_64.zig");
    const regalloc = @import("regalloc.zig");
    const JitArena = @import("jit.zig").JitArena;
    const builtin = @import("builtin");
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();

    // Constrain to 4 GPRs. Three values `d0`, `d1`, `d2` are read 10x at the end so they win
    // registers across the whole block, while `hot` is read 6x in a tight middle cluster where
    // `d0`/`d1`/`d2` are completely dormant. Belady stealing must evict one dormant occupant
    // around the middle cluster and restore it afterward.
    var b = try ssa.SsaBuilder.init(a, "intra_belady_steal", &.{ .u64, .u64 }, .u64);
    b.switchToBlock(try b.createBlock());
    try b.sealBlock(0);
    const seed = try b.param(0);
    const salt = try b.param(1);
    const d0 = try b.add(seed, try b.constU64(11));
    const d1 = try b.bitXor(seed, try b.constU64(23));
    const d2 = try b.add(salt, try b.constU64(37));
    const hot = try b.bitXor(d0, salt);
    var acc = try b.add(d1, d2);
    // Dense 6-read active cluster of `hot` while `d0`, `d1`, `d2` are dormant.
    inline for (0..6) |k| {
        acc = try b.add(try b.bitXor(acc, hot), try b.constU64(k + 5));
    }
    // Heavy tail uses of `d0`, `d1`, `d2` so all three outrank `hot` in whole-function allocation.
    inline for (0..10) |k| {
        acc = try b.add(acc, try b.bitXor(d0, try b.constU64(k + 1)));
        acc = try b.bitXor(acc, try b.add(d1, try b.constU64(k + 2)));
        acc = try b.add(acc, try b.bitXor(d2, try b.constU64(k + 3)));
    }
    try b.ret(try b.add(acc, hot));
    const f = try b.finish();

    const prev = regalloc.withheld;
    defer regalloc.withheld = prev;
    Sample.only(&.{ 7, 6, 8, 9 });
    const X86Splits = For(X86TestArch);
    const whole = try X86Splits.Plan.init(a, &f, .native, null, &.{});
    const split = try X86Splits.run(a, &f, .native, null);
    try t.expect(split.plan.cost() <= whole.cost());
    if (split.map.len != 0) try splits_check.prove(a, &f, split.plan.func, split.map);

    var m: ssa.Module = .{};
    _ = try m.addFunction(a, f);
    var img = try x86.compileModule(a, &m, .native);
    defer img.deinit(a);
    if (builtin.cpu.arch == .x86_64 and builtin.os.tag == .linux) {
        var jit = try JitArena.load(a, &img);
        defer jit.deinit();
        const run = try jit.getFn(*const fn (u64, u64) callconv(.c) u64, 0);
        const sv: u64 = 1001;
        const sa: u64 = 777;
        const dv0 = sv +% 11;
        const dv1 = sv ^ 23;
        const dv2 = sa +% 37;
        const hv = dv0 ^ sa;
        var exp = dv1 +% dv2;
        for (0..6) |k| exp = (exp ^ hv) +% (k + 5);
        for (0..10) |k| {
            exp = exp +% (dv0 ^ (k + 1));
            exp ^= (dv1 +% (k + 2));
            exp = exp +% (dv2 ^ (k + 3));
        }
        try t.expectEqual(exp +% hv, run(sv, sa));
    }
}

const PeakTracker = struct {
    child: Allocator,
    live: usize = 0,
    peak: usize = 0,

    fn allocator(self: *PeakTracker) Allocator {
        return .{
            .ptr = self,
            .vtable = &.{ .alloc = alloc, .resize = resize, .remap = remap, .free = free },
        };
    }

    fn alloc(ctx: *anyopaque, len: usize, alignment: mem.Alignment, ra: usize) ?[*]u8 {
        const self: *PeakTracker = @ptrCast(@alignCast(ctx));
        const ptr = self.child.rawAlloc(len, alignment, ra) orelse return null;
        self.live += len;
        if (self.live > self.peak) self.peak = self.live;
        return ptr;
    }

    fn resize(ctx: *anyopaque, memory: []u8, alignment: mem.Alignment, new_len: usize, ra: usize) bool {
        const self: *PeakTracker = @ptrCast(@alignCast(ctx));
        if (!self.child.rawResize(memory, alignment, new_len, ra)) return false;
        self.live = self.live - memory.len + new_len;
        if (self.live > self.peak) self.peak = self.live;
        return true;
    }

    fn remap(ctx: *anyopaque, memory: []u8, alignment: mem.Alignment, new_len: usize, ra: usize) ?[*]u8 {
        const self: *PeakTracker = @ptrCast(@alignCast(ctx));
        const ptr = self.child.rawRemap(memory, alignment, new_len, ra) orelse return null;
        self.live = self.live - memory.len + new_len;
        if (self.live > self.peak) self.peak = self.live;
        return ptr;
    }

    fn free(ctx: *anyopaque, memory: []u8, alignment: mem.Alignment, ra: usize) void {
        const self: *PeakTracker = @ptrCast(@alignCast(ctx));
        self.live -= memory.len;
        self.child.rawFree(memory, alignment, ra);
    }
};

test "splitting a multi-loop high-pressure function bounds peak memory and releases phase scratch" {
    const t = std.testing;
    const regalloc = @import("regalloc.zig");
    var build_arena = heap.ArenaAllocator.init(t.allocator);
    defer build_arena.deinit();
    const ba = build_arena.allocator();

    // 250 sequential loops with 40 long-lived values and a coalesced accumulator web across every loop.
    const loop_count = 250;
    const live_count = 40;
    var b = try ssa.SsaBuilder.init(ba, "split_mem_budget", &.{ .u64, .u64, .u64 }, .u64);
    const entry = try b.createBlock();
    b.switchToBlock(entry);
    try b.sealBlock(entry);
    const n = try b.param(0);
    const seed = try b.param(1);
    const salt = try b.param(2);
    const one = try b.constU64(1);

    var live: [live_count]Id = undefined;
    live[0] = try b.add(seed, salt);
    for (1..live_count) |k| {
        live[k] = try b.bitXor(live[k - 1], try b.constU64(k * 13 + 7));
    }
    var acc = seed;
    try b.declareVar(0, .u64);
    try b.declareVar(1, .u64);
    for (0..loop_count) |step| {
        const loop = try b.createBlock();
        const next = try b.createBlock();
        try b.writeVar(0, b.current_block, n);
        try b.writeVar(1, b.current_block, acc);
        try b.jump(loop);
        b.switchToBlock(loop);
        const i = try b.readVar(0, loop);
        const cur = try b.readVar(1, loop);
        const picked = live[step % live_count];
        const a1 = try b.add(try b.bitXor(cur, picked), picked);
        const a2 = try b.add(a1, picked);
        const i_next = try b.sub(i, one);
        try b.writeVar(0, loop, i_next);
        try b.writeVar(1, loop, a2);
        try b.branch(i_next, loop, next);
        try b.sealBlock(loop);
        b.switchToBlock(next);
        try b.sealBlock(next);
        acc = a2;
    }
    for (live) |v| acc = try b.add(acc, v);
    try b.ret(acc);
    const f = try b.finish();

    const prev = regalloc.withheld;
    defer regalloc.withheld = prev;
    Sample.only(&.{ 7, 6, 8, 3, 12 });
    const X86Splits = For(X86TestArch);

    var whole_arena = heap.ArenaAllocator.init(t.allocator);
    defer whole_arena.deinit();
    const whole = try X86Splits.Plan.init(whole_arena.allocator(), &f, .native, null, &.{});

    var out_tracker: PeakTracker = .{ .child = t.allocator };
    var tmp_tracker: PeakTracker = .{ .child = t.allocator };
    var out_arena = heap.ArenaAllocator.init(out_tracker.allocator());
    defer out_arena.deinit();
    const split = try X86Splits.runWith(out_arena.allocator(), tmp_tracker.allocator(), &f, .native, null);

    try t.expect(split.map.len != 0);
    try t.expect(split.plan.cost() < whole.cost());
    try splits_check.prove(whole_arena.allocator(), &f, split.plan.func, split.map);
    // All Search/Edit/Intra phase scratch must be released before returning to codegen.
    try t.expectEqual(@as(usize, 0), tmp_tracker.live);
    try t.expect(out_tracker.peak + tmp_tracker.peak <= 24 * 1024 * 1024);
}

test "shared-row Edit.names preserves exact results when splitting a multi-value coalesced web" {
    const t = std.testing;
    const x86 = @import("x86_64.zig");
    const regalloc = @import("regalloc.zig");
    const JitArena = @import("jit.zig").JitArena;
    const builtin = @import("builtin");
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();

    // A coalesced accumulator web spans 4 loops while 5 outer values compete for 4 registers,
    // ensuring multiple members of one web share a single Edit.names row across cuts.
    var b = try ssa.SsaBuilder.init(a, "shared_row_web", &.{ .u64, .u64, .u64, .u64 }, .u64);
    const entry = try b.createBlock();
    b.switchToBlock(entry);
    try b.sealBlock(entry);
    const n = try b.param(0);
    const k0 = try b.param(1);
    const k1 = try b.param(2);
    const k2 = try b.param(3);
    const k3 = try b.add(k0, k1);
    const k4 = try b.bitXor(k1, k2);
    const one = try b.constU64(1);
    const keys = [_]Id{ k0, k1, k2, k3, k4 };
    var acc = k0;
    try b.declareVar(0, .u64);
    try b.declareVar(1, .u64);
    for (0..4) |step| {
        const loop = try b.createBlock();
        const next = try b.createBlock();
        try b.writeVar(0, b.current_block, n);
        try b.writeVar(1, b.current_block, acc);
        try b.jump(loop);
        b.switchToBlock(loop);
        const i = try b.readVar(0, loop);
        const cur = try b.readVar(1, loop);
        const key = keys[step];
        const step1 = try b.add(try b.bitXor(cur, key), key);
        const step2 = try b.add(step1, i);
        const i_next = try b.sub(i, one);
        try b.writeVar(0, loop, i_next);
        try b.writeVar(1, loop, step2);
        try b.branch(i_next, loop, next);
        try b.sealBlock(loop);
        b.switchToBlock(next);
        try b.sealBlock(next);
        acc = step2;
    }
    for (keys) |k| acc = try b.add(acc, k);
    try b.ret(acc);
    const f = try b.finish();

    const prev = regalloc.withheld;
    defer regalloc.withheld = prev;
    Sample.only(&.{ 7, 6, 8, 3 });
    const X86Splits = For(X86TestArch);
    const whole = try X86Splits.Plan.init(a, &f, .native, null, &.{});
    const split = try X86Splits.run(a, &f, .native, null);
    try t.expect(split.map.len != 0);
    try t.expect(split.plan.cost() < whole.cost());
    try splits_check.prove(a, &f, split.plan.func, split.map);

    var m: ssa.Module = .{};
    _ = try m.addFunction(a, f);
    var img = try x86.compileModule(a, &m, .native);
    defer img.deinit(a);
    if (builtin.cpu.arch == .x86_64 and builtin.os.tag == .linux) {
        var jit = try JitArena.load(a, &img);
        defer jit.deinit();
        const run = try jit.getFn(*const fn (u64, u64, u64, u64) callconv(.c) u64, 0);
        const kv = [_]u64{ 11, 29, 43, 11 +% 29, 29 ^ 43 };
        var exp: u64 = kv[0];
        for (0..4) |step| {
            var ii: u64 = 7;
            while (ii > 0) : (ii -= 1) exp = ((exp ^ kv[step]) +% kv[step]) +% ii;
        }
        for (kv) |v| exp = exp +% v;
        try t.expectEqual(exp, run(7, 11, 29, 43));
    }
}

test "splits evicts rematerializable constant from register across hot loop" {
    const t = std.testing;
    const x86 = @import("x86_64.zig");
    const regalloc = @import("regalloc.zig");
    const JitArena = @import("jit.zig").JitArena;
    const builtin = @import("builtin");
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();

    // A large 64-bit constant used inside a nested hot loop (`inner1`, depth 2) wins a register
    // over `key` (used only in depth-1 `loop2`), while `loop2` never reads the constant and evicts it.
    var b = try ssa.SsaBuilder.init(a, "evict_remat_victim", &.{ .u64, .u64, .u64, .u64 }, .u64);
    const entry = try b.createBlock();
    const outer1 = try b.createBlock();
    const inner1 = try b.createBlock();
    const outer1_tail = try b.createBlock();
    const loop2 = try b.createBlock();
    const exit = try b.createBlock();

    b.switchToBlock(entry);
    try b.sealBlock(entry);
    const n1 = try b.param(0);
    const n2 = try b.param(1);
    const key = try b.param(2);
    const salt = try b.param(3);
    const one = try b.constU64(1);
    const big = try b.constU64(0x8000_0000_0000_0001);
    try b.declareVar(0, .u64);
    try b.declareVar(1, .u64);
    try b.declareVar(2, .u64);
    try b.declareVar(3, .u64);
    try b.writeVar(0, entry, n1);
    try b.writeVar(1, entry, salt);
    try b.writeVar(2, entry, n2);
    try b.jump(outer1);

    b.switchToBlock(outer1);
    const oc = try b.readVar(0, outer1);
    const oa = try b.readVar(1, outer1);
    try b.writeVar(3, outer1, n1);
    try b.writeVar(1, outer1, oa);
    try b.jump(inner1);

    b.switchToBlock(inner1);
    const ic = try b.readVar(3, inner1);
    const ia = try b.readVar(1, inner1);
    const r0 = try b.add(try b.bitXor(ia, big), big);
    const r1 = try b.add(try b.bitXor(r0, big), big);
    const r2 = try b.add(try b.bitXor(r1, big), salt);
    const ic_next = try b.sub(ic, one);
    try b.writeVar(3, inner1, ic_next);
    try b.writeVar(1, inner1, r2);
    try b.branch(ic_next, inner1, outer1_tail);
    try b.sealBlock(inner1);

    b.switchToBlock(outer1_tail);
    try b.sealBlock(outer1_tail);
    const oc_next = try b.sub(oc, one);
    try b.writeVar(0, outer1_tail, oc_next);
    try b.writeVar(1, outer1_tail, r2);
    try b.branch(oc_next, outer1, loop2);
    try b.sealBlock(outer1);

    b.switchToBlock(loop2);
    const cnt2 = try b.readVar(2, loop2);
    const a2 = try b.readVar(1, loop2);
    const s0 = try b.add(try b.bitXor(a2, n1), salt);
    const s1 = try b.bitXor(try b.add(s0, n1), key);
    const s2 = try b.add(try b.bitXor(s1, n1), key);
    const s3 = try b.bitXor(try b.add(s2, n1), key);
    const s4 = try b.add(try b.bitXor(s3, salt), cnt2);
    const cnt2_next = try b.sub(cnt2, one);
    try b.writeVar(2, loop2, cnt2_next);
    try b.writeVar(1, loop2, s4);
    try b.branch(cnt2_next, loop2, exit);
    try b.sealBlock(loop2);

    b.switchToBlock(exit);
    try b.sealBlock(exit);
    try b.ret(try b.add(try b.add(s4, big), key));
    const f = try b.finish();

    const prev = regalloc.withheld;
    defer regalloc.withheld = prev;
    // Resolve finalized SSA IDs after `b.finish()` compaction.
    const big_id = for (f.insts.items(.op), 0..) |op, idx| {
        if (op == .const_u64 and f.constValueAt(@intCast(idx)) == 0x8000_0000_0000_0001) break @as(Id, @intCast(idx));
    } else unreachable;
    const key_id = for (f.insts.items(.op), f.insts.items(.aux), 0..) |op, aux, idx| {
        if (op == .param and aux == 2) break @as(Id, @intCast(idx));
    } else unreachable;
    // Allow 5 registers: `oc`, `ic`, `acc`, `salt`, and `big` (depth 2) occupy all 5 in `whole`, spilling `key`.
    Sample.only(&.{ 7, 6, 8, 9, 3 });
    const X86Splits = For(X86TestArch);
    const whole = try X86Splits.Plan.init(a, &f, .native, null, &.{});
    try t.expectEqual(.reg, whole.at(big_id).tag);
    try t.expectEqual(.spill, whole.at(key_id).tag);
    const split = try X86Splits.run(a, &f, .native, null);
    try t.expect(split.map.len != 0);
    try t.expect(split.plan.cost() < whole.cost());
    try splits_check.prove(a, &f, split.plan.func, split.map);
    // Verify `big` was actually split/evicted out of its register (referenced by a split copy or phi).
    const big_mapped = split.map[big_id];
    var big_splits: usize = 0;
    for (split.plan.func.insts.items(.op), split.plan.func.insts.items(.lhs), 0..) |op, lhs, idx| {
        if (op == .copy and lhs == big_mapped) {
            big_splits += 1;
        } else if (op == .phi) {
            for (split.plan.func.phiArgsOf(@intCast(idx))) |inc| {
                if (inc.value == big_mapped) big_splits += 1;
            }
        }
    }
    try t.expect(big_splits > 0);

    var m: ssa.Module = .{};
    _ = try m.addFunction(a, f);
    var img = try x86.compileModule(a, &m, .native);
    defer img.deinit(a);
    if (builtin.cpu.arch == .x86_64 and builtin.os.tag == .linux) {
        var jit = try JitArena.load(a, &img);
        defer jit.deinit();
        const run = try jit.getFn(*const fn (u64, u64, u64, u64) callconv(.c) u64, 0);
        const big_c: u64 = 0x8000_0000_0000_0001;
        const kv: u64 = 0x1234_5678;
        const sv: u64 = 0x9988_7766;
        var exp: u64 = sv;
        var o: u64 = 3;
        while (o > 0) : (o -= 1) {
            var ic_v: u64 = 3;
            while (ic_v > 0) : (ic_v -= 1) {
                const t0 = (exp ^ big_c) +% big_c;
                const t1 = (t0 ^ big_c) +% big_c;
                exp = (t1 ^ big_c) +% sv;
            }
        }
        var c2: u64 = 6;
        while (c2 > 0) : (c2 -= 1) {
            const e0 = (exp ^ 3) +% sv;
            const e1 = (e0 +% 3) ^ kv;
            const e2 = (e1 ^ 3) +% kv;
            const e3 = (e2 +% 3) ^ kv;
            exp = (e3 ^ sv) +% c2;
        }
        try t.expectEqual(exp +% big_c +% kv, run(3, 6, kv, sv));
    }
}

test "intra-block split preserves spilled self-phi backedge without adding a spill store" {
    const t = std.testing;
    const x86 = @import("x86_64.zig");
    const regalloc = @import("regalloc.zig");
    const JitArena = @import("jit.zig").JitArena;
    const builtin = @import("builtin");
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();

    // Two-arm entry feeds a non-trivial surviving loop-invariant phi (`p_inv` merges `inv0` and `inv1`
    // from two predecessors plus its own self-backedge). Under 3 registers, `p_inv` spills while read
    // 4 times inside `loop`: Intra reloads `p_inv` for the body reads but MUST keep the self-phi backedge
    // referencing `p_inv` itself so no backedge spill store is emitted on every iteration.
    var b = try ssa.SsaBuilder.init(a, "intra_spilled_phi", &.{ .u64, .u64, .u64, .u64 }, .u64);
    const entry = try b.createBlock();
    const arm_a = try b.createBlock();
    const arm_b = try b.createBlock();
    const loop = try b.createBlock();
    const exit = try b.createBlock();

    b.switchToBlock(entry);
    try b.sealBlock(entry);
    const n = try b.param(0);
    const a0 = try b.param(1);
    const a1 = try b.param(2);
    const inv = try b.param(3);
    const one = try b.constU64(1);
    const inv_alt = try b.bitXor(inv, try b.constU64(0x55));
    try b.declareVar(0, .u64);
    try b.declareVar(1, .u64);
    try b.declareVar(2, .u64);
    try b.declareVar(3, .u64);
    try b.branch(try b.bitAnd(a0, one), arm_a, arm_b);

    b.switchToBlock(arm_a);
    try b.sealBlock(arm_a);
    try b.writeVar(0, arm_a, n);
    try b.writeVar(1, arm_a, a0);
    try b.writeVar(2, arm_a, a1);
    try b.writeVar(3, arm_a, inv);
    try b.jump(loop);

    b.switchToBlock(arm_b);
    try b.sealBlock(arm_b);
    try b.writeVar(0, arm_b, n);
    try b.writeVar(1, arm_b, a0);
    try b.writeVar(2, arm_b, a1);
    try b.writeVar(3, arm_b, inv_alt);
    try b.jump(loop);

    b.switchToBlock(loop);
    const cnt = try b.readVar(0, loop);
    const p1 = try b.readVar(1, loop);
    const p2 = try b.readVar(2, loop);
    const p_inv = try b.readVar(3, loop);
    // Use p1 and p2 heavily so they win the 3 available registers while p_inv spills, then read p_inv
    // in a dense 4-read cluster where a register opens up once `p2` dies.
    const x1 = try b.add(try b.bitXor(p1, p2), p1);
    const x2 = try b.add(try b.bitXor(x1, p2), p1);
    const x3 = try b.add(try b.bitXor(x2, p1), p2);
    const x4 = try b.add(try b.bitXor(x3, p_inv), p_inv);
    const x5 = try b.add(try b.bitXor(x4, p_inv), p_inv);
    const cnt_next = try b.sub(cnt, one);
    try b.writeVar(0, loop, cnt_next);
    try b.writeVar(1, loop, x5);
    try b.writeVar(2, loop, x3);
    try b.writeVar(3, loop, p_inv);
    try b.branch(cnt_next, loop, exit);
    try b.sealBlock(loop);

    b.switchToBlock(exit);
    try b.sealBlock(exit);
    try b.ret(try b.add(x5, p_inv));
    const f = try b.finish();

    const prev = regalloc.withheld;
    defer regalloc.withheld = prev;
    Sample.only(&.{ 7, 6, 8 });
    const X86Splits = For(X86TestArch);
    const whole = try X86Splits.Plan.init(a, &f, .native, null, &.{});
    // Find the surviving spilled self-phi in the finalized loop block unconditionally.
    var spilled_self_phi: Id = NONE;
    for (f.insts.items(.op), 0..) |op, idx| {
        if (op != .phi or whole.at(@intCast(idx)).tag != .spill) continue;
        for (f.phiArgsOf(@intCast(idx))) |inc| {
            if (inc.value == idx) {
                spilled_self_phi = @intCast(idx);
                break;
            }
        }
    }
    try t.expect(spilled_self_phi != NONE);

    const split = try X86Splits.run(a, &f, .native, null);
    try t.expect(split.map.len != 0);
    try splits_check.prove(a, &f, split.plan.func, split.map);
    const mapped_phi = split.map[spilled_self_phi];
    try t.expectEqual(ssa.Op.phi, split.plan.func.insts.items(.op)[mapped_phi]);
    try t.expectEqual(.spill, split.plan.at(mapped_phi).tag);
    var found_self = false;
    for (split.plan.func.phiArgsOf(mapped_phi)) |inc| {
        if (inc.block == split.plan.alive.home[mapped_phi]) {
            try t.expectEqual(mapped_phi, inc.value);
            found_self = true;
        }
    }
    try t.expect(found_self);

    var m: ssa.Module = .{};
    _ = try m.addFunction(a, f);
    var img = try x86.compileModule(a, &m, .native);
    defer img.deinit(a);
    if (builtin.cpu.arch == .x86_64 and builtin.os.tag == .linux) {
        var jit = try JitArena.load(a, &img);
        defer jit.deinit();
        const run = try jit.getFn(*const fn (u64, u64, u64, u64) callconv(.c) u64, 0);
        for ([_]u64{ 13, 14 }) |init_a0| {
            var r1: u64 = init_a0;
            var r2: u64 = 29;
            const iv: u64 = if ((init_a0 & 1) != 0) 71 else (71 ^ 0x55);
            var k: u64 = 6;
            while (k > 0) : (k -= 1) {
                const c1 = (r1 ^ r2) +% r1;
                const c2 = (c1 ^ r2) +% r1;
                const c3 = (c2 ^ r1) +% r2;
                const c4 = (c3 ^ iv) +% iv;
                const c5 = (c4 ^ iv) +% iv;
                r1 = c5;
                r2 = c3;
            }
            try t.expectEqual(r1 +% iv, run(6, init_a0, 29, 71));
        }
    }
}

test "hot loop with cold panic call keeps invariants in registers without per-iteration spills" {
    const t = std.testing;
    const x86 = @import("x86_64.zig");
    const aarch64 = @import("aarch64.zig");
    const regalloc = @import("regalloc.zig");
    const JitArena = @import("jit.zig").JitArena;
    const builtin = @import("builtin");
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();

    // Helper cold callee (id 0).
    var cb = try ssa.SsaBuilder.init(a, "cold_panic", &.{ .u64, .u64 }, .u64);
    cb.switchToBlock(try cb.createBlock());
    const cp0 = try cb.param(0);
    const cp1 = try cb.param(1);
    try cb.ret(try cb.add(cp0, cp1));
    var cold_fn = try cb.finish();
    cold_fn.attrs.cold = true;

    // Hot loop with a cold panic call that reads loop invariants `k0`, `k1` on the cold edge.
    var b = try ssa.SsaBuilder.init(a, "hot_loop_cold_panic", &.{ .u64, .u64, .u64, .u64 }, .u64);
    const entry = try b.createBlock();
    const loop = try b.createBlock();
    const ok = try b.createBlock();
    const cold = try b.createBlock();
    const exit = try b.createBlock();

    b.switchToBlock(entry);
    try b.sealBlock(entry);
    const n = try b.param(0);
    const k0 = try b.param(1);
    const k1 = try b.param(2);
    const seed = try b.param(3);
    const one = try b.constU64(1);
    const limit = try b.constU64(1000);
    try b.declareVar(0, .u64);
    try b.declareVar(1, .u64);
    try b.writeVar(0, entry, n);
    try b.writeVar(1, entry, seed);
    try b.jump(loop);

    b.switchToBlock(loop);
    const i = try b.readVar(0, loop);
    const acc = try b.readVar(1, loop);
    const oob = try b.cmp(.cmp_ult, limit, i);
    try b.branch(oob, cold, ok);

    b.switchToBlock(ok);
    try b.sealBlock(ok);
    const step = try b.add(try b.bitXor(acc, k0), k1);
    const i_next = try b.sub(i, one);
    try b.writeVar(0, ok, i_next);
    try b.writeVar(1, ok, step);
    try b.branch(i_next, loop, exit);
    try b.sealBlock(loop);

    b.switchToBlock(cold);
    try b.sealBlock(cold);
    const res = try b.call(0, .u64, &.{ k0, k1 });
    try b.ret(try b.add(res, acc));

    b.switchToBlock(exit);
    try b.sealBlock(exit);
    try b.ret(step);
    const f = try b.finish();

    const prev = regalloc.withheld;
    defer regalloc.withheld = prev;
    // Provide only caller-saved registers so crossing the cold call would spill without cold weighting.
    Sample.only(&.{ 7, 6, 2, 1, 8, 9 });
    const masks = [_]u32{0xffff | ssa.frequency.rare};
    const X86Splits = For(X86TestArch);
    const split = try X86Splits.run(a, &f, .native, &masks);
    if (split.map.len != 0) try splits_check.prove(a, &f, split.plan.func, split.map);
    // Resolve finalized loop blocks and parameter IDs directly from `split.plan.func`.
    const sf = split.plan.func;
    for (sf.blocks.items, 0..) |blk, b_idx| {
        if (split.plan.depth[b_idx] == 0) continue;
        for (blk.inst_start..blk.inst_end) |idx| {
            if (split.plan.alive.of(idx).len == 0 or split.plan.folded[idx]) continue;
            try t.expect(split.plan.at(@intCast(idx)).tag == .reg);
        }
    }
    for (split.plan.saves) |sv| {
        try t.expect(split.plan.cold[split.plan.alive.home[sv.at]]);
    }
    for (sf.insts.items(.op), sf.insts.items(.aux), 0..) |op, aux, idx| {
        if (op == .param and (aux == 1 or aux == 2)) {
            try t.expect(split.plan.at(@intCast(idx)).tag == .reg);
        }
    }

    var m: ssa.Module = .{};
    _ = try m.addFunction(a, cold_fn);
    const main_id = try m.addFunction(a, f);
    var sysv = try x86.compileModule(a, &m, .native);
    defer sysv.deinit(a);
    var win64 = try x86.compileModule(a, &m, .native_windows);
    defer win64.deinit(a);
    var arm64 = try aarch64.compileModule(a, &m, .native, .{});
    defer arm64.deinit(a);

    if (builtin.cpu.arch == .x86_64 and builtin.os.tag == .linux) {
        var jit = try JitArena.load(a, &sysv);
        defer jit.deinit();
        const run = try jit.getFn(*const fn (u64, u64, u64, u64) callconv(.c) u64, main_id);
        var exp: u64 = 17;
        for (0..8) |_| exp = (exp ^ 31) +% 47;
        try t.expectEqual(exp, run(8, 31, 47, 17));
        // Also exercise the cold panic path to verify live values across the cold edge.
        try t.expectEqual(@as(u64, 31 + 47 + 17), run(2000, 31, 47, 17));
    }
}

test "splits preserves literal shift-count and vector-immediate constants without breaking RCX or lowering" {
    const t = std.testing;
    const x86 = @import("x86_64.zig");
    const aarch64 = @import("aarch64.zig");
    const regalloc = @import("regalloc.zig");
    const JitArena = @import("jit.zig").JitArena;
    const builtin = @import("builtin");
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();

    // 1. Constant `shift_amt` shared between heavy arithmetic in `loop1` and a `shl` after `loop2`,
    //    with another value live in RCX across the shift (must never turn literal `shl` into RCX-clobbering).
    var b = try ssa.SsaBuilder.init(a, "pinned_const_rotate", &.{ .u64, .u64, .u64, .u64 }, .u64);
    const entry = try b.createBlock();
    const loop1 = try b.createBlock();
    const loop2 = try b.createBlock();
    const exit = try b.createBlock();

    b.switchToBlock(entry);
    try b.sealBlock(entry);
    const n1 = try b.param(0);
    const n2 = try b.param(1);
    const key = try b.param(2);
    const rcx_val = try b.param(3);
    const one = try b.constU64(1);
    const rot = try b.constU64(13);
    try b.declareVar(0, .u64);
    try b.declareVar(1, .u64);
    try b.declareVar(2, .u64);
    try b.writeVar(0, entry, n1);
    try b.writeVar(1, entry, key);
    try b.writeVar(2, entry, n2);
    try b.jump(loop1);

    b.switchToBlock(loop1);
    const cnt1 = try b.readVar(0, loop1);
    const a1 = try b.readVar(1, loop1);
    const o0 = try b.add(try b.bitXor(a1, rot), rot);
    const o1 = try b.add(try b.bitXor(o0, rot), rot);
    const cnt1_next = try b.sub(cnt1, one);
    try b.writeVar(0, loop1, cnt1_next);
    try b.writeVar(1, loop1, o1);
    try b.branch(cnt1_next, loop1, loop2);
    try b.sealBlock(loop1);

    b.switchToBlock(loop2);
    const cnt2 = try b.readVar(2, loop2);
    const a2 = try b.readVar(1, loop2);
    const s1 = try b.add(try b.bitXor(a2, key), key);
    const s2 = try b.add(try b.bitXor(s1, key), cnt2);
    const cnt2_next = try b.sub(cnt2, one);
    try b.writeVar(2, loop2, cnt2_next);
    try b.writeVar(1, loop2, s2);
    try b.branch(cnt2_next, loop2, exit);
    try b.sealBlock(loop2);

    b.switchToBlock(exit);
    try b.sealBlock(exit);
    const shifted = try b.shl(s2, rot);
    try b.ret(try b.add(shifted, rcx_val));
    const f = try b.finish();

    const prev = regalloc.withheld;
    defer regalloc.withheld = prev;
    // Include RCX (1) in the register bank so `rcx_val` can live in RCX across the rotate.
    Sample.only(&.{ 1, 7, 6, 8 });
    var m: ssa.Module = .{};
    _ = try m.addFunction(a, f);
    var sysv = try x86.compileModule(a, &m, .native);
    defer sysv.deinit(a);
    var win64 = try x86.compileModule(a, &m, .native_windows);
    defer win64.deinit(a);
    var arm64 = try aarch64.compileModule(a, &m, .native, .{});
    defer arm64.deinit(a);

    if (builtin.cpu.arch == .x86_64 and builtin.os.tag == .linux) {
        var jit = try JitArena.load(a, &sysv);
        defer jit.deinit();
        const run = try jit.getFn(*const fn (u64, u64, u64, u64) callconv(.c) u64, 0);
        const kv: u64 = 0x1122_3344;
        const rv: u64 = 0x5566_7788;
        var exp: u64 = kv;
        for (0..3) |_| {
            exp = (exp ^ 13) +% 13;
            exp = (exp ^ 13) +% 13;
        }
        var k: u64 = 5;
        while (k > 0) : (k -= 1) exp = (((exp ^ kv) +% kv) ^ kv) +% k;
        exp = (exp << 13) +% rv;
        try t.expectEqual(exp, run(3, 5, kv, rv));
    }

    // 2. Constant shared between arithmetic and a mandatory-immediate `.vshuf_u32x4` vector op.
    var vb = try ssa.SsaBuilder.init(a, "pinned_const_vec_imm", &.{ .ptr, .u64, .u64 }, .u64);
    const ventry = try vb.createBlock();
    const vloop1 = try vb.createBlock();
    const vloop2 = try vb.createBlock();
    const vexit = try vb.createBlock();
    vb.switchToBlock(ventry);
    try vb.sealBlock(ventry);
    const vptr = try vb.param(0);
    const vn = try vb.param(1);
    const vkey = try vb.param(2);
    const vone = try vb.constU64(1);
    const shuf = try vb.constU64(0x1b);
    try vb.declareVar(0, .u64);
    try vb.declareVar(1, .u64);
    try vb.declareVar(2, .u64);
    try vb.writeVar(0, ventry, vn);
    try vb.writeVar(1, ventry, vkey);
    try vb.writeVar(2, ventry, vn);
    try vb.jump(vloop1);

    vb.switchToBlock(vloop1);
    const vc1 = try vb.readVar(0, vloop1);
    const va1 = try vb.readVar(1, vloop1);
    const vo1 = try vb.add(try vb.bitXor(va1, shuf), shuf);
    const vc1_next = try vb.sub(vc1, vone);
    try vb.writeVar(0, vloop1, vc1_next);
    try vb.writeVar(1, vloop1, vo1);
    try vb.branch(vc1_next, vloop1, vloop2);
    try vb.sealBlock(vloop1);

    vb.switchToBlock(vloop2);
    const vc2 = try vb.readVar(2, vloop2);
    const va2 = try vb.readVar(1, vloop2);
    const vs1 = try vb.add(try vb.bitXor(va2, vkey), vkey);
    const vc2_next = try vb.sub(vc2, vone);
    try vb.writeVar(2, vloop2, vc2_next);
    try vb.writeVar(1, vloop2, vs1);
    try vb.branch(vc2_next, vloop2, vexit);
    try vb.sealBlock(vloop2);

    vb.switchToBlock(vexit);
    try vb.sealBlock(vexit);
    _ = try vb.vector(.vshuf_u32x4, vptr, shuf, vptr);
    try vb.ret(vs1);
    const vf = try vb.finish();

    // Under tight register pressure, `shuf` is pinned and must remain a literal `.const_u64` operand of `.vector`.
    Sample.only(&.{ 7, 6, 8 });
    const X86Splits = For(X86TestArch);
    const vsplit = try X86Splits.run(a, &vf, .native, null);
    if (vsplit.map.len != 0) try splits_check.prove(a, &vf, vsplit.plan.func, vsplit.map);
    for (vsplit.plan.func.insts.items(.op), 0..) |op, idx| {
        if (op == .vector) {
            const args = vsplit.plan.func.callArgsOf(@intCast(idx));
            try t.expectEqual(ssa.Op.const_u64, vsplit.plan.func.insts.items(.op)[args[1]]);
        }
    }

    var vm: ssa.Module = .{};
    _ = try vm.addFunction(a, vf);
    var vsysv = try x86.compileModule(a, &vm, .native);
    defer vsysv.deinit(a);
    var varm64 = try aarch64.compileModule(a, &vm, .native, .{});
    defer varm64.deinit(a);
}

fn countSpillReadsIn(plan: anytype, blocks: []const u32) usize {
    const f = plan.func;
    var count: usize = 0;
    for (blocks) |blk_id| {
        const blk = f.blocks.items[blk_id];
        for (blk.inst_start..blk.inst_end) |i| {
            if (f.insts.items(.op)[i] == .phi) continue;
            var inputs = f.operands(i);
            while (inputs.next()) |x| {
                if (x.value < f.insts.len and plan.alive.of(x.value).len != 0 and
                    plan.at(x.value).tag == .spill)
                {
                    count += 1;
                }
            }
        }
    }
    return count;
}

test "per-loop splitting promotes spilled outer param across all decayed match arms on SysV, Win64, and AArch64" {
    const t = std.testing;
    const regalloc = @import("regalloc.zig");
    const x86 = @import("x86_64.zig");
    const aarch64 = @import("aarch64.zig");
    const JitArena = @import("jit.zig").JitArena;
    const builtin = @import("builtin");
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();

    // Helper callee (id 0) used by arm 0 to clobber caller-saved registers.
    var cb = try ssa.SsaBuilder.init(a, "callee", &.{.u64}, .u64);
    const centry = try cb.createBlock();
    cb.switchToBlock(centry);
    try cb.sealBlock(centry);
    const cp = try cb.param(0);
    try cb.ret(try cb.add(cp, try cb.constU64(7)));
    const callee_fn = try cb.finish();

    // 5-arm match dispatcher: arm 0 runs clobbering calls in a loop (spilling `inv` in the unsplit plan);
    // arms 1..4 are multi-block sibling loops at exponentially decaying static frequencies (`often` drops
    // below entry/dispatch), each with free GPRs. Per-loop splitting promotes `inv` in every hot sibling loop.
    var b = try ssa.SsaBuilder.init(a, "multi_loop_dispatch", &.{ .u64, .u64, .u64 }, .u64);
    const entry = try b.createBlock();
    const d1 = try b.createBlock();
    const d2 = try b.createBlock();
    const d3 = try b.createBlock();
    const arm0_pre = try b.createBlock();
    const arm0_loop = try b.createBlock();
    var arm_pre: [4]u32 = undefined;
    var arm_head: [4]u32 = undefined;
    var arm_then: [4]u32 = undefined;
    var arm_else: [4]u32 = undefined;
    var arm_latch: [4]u32 = undefined;
    for (0..4) |k| {
        arm_pre[k] = try b.createBlock();
        arm_head[k] = try b.createBlock();
        arm_then[k] = try b.createBlock();
        arm_else[k] = try b.createBlock();
        arm_latch[k] = try b.createBlock();
    }
    const exit = try b.createBlock();

    b.switchToBlock(entry);
    try b.sealBlock(entry);
    const mode = try b.param(0);
    const n = try b.param(1);
    const inv = try b.param(2);
    const zero = try b.constU64(0);
    const one = try b.constU64(1);
    try b.declareVar(0, .u64); // counter
    try b.declareVar(1, .u64); // acc
    try b.declareVar(2, .u64); // result
    try b.branch(try b.cmp(.cmp_eq, mode, zero), arm0_pre, d1);

    // Arm 0: call-heavy loop forcing `inv` to spill under caller-saved bank.
    b.switchToBlock(arm0_pre);
    try b.sealBlock(arm0_pre);
    try b.writeVar(0, arm0_pre, n);
    try b.writeVar(1, arm0_pre, inv);
    try b.jump(arm0_loop);
    b.switchToBlock(arm0_loop);
    const c0 = try b.readVar(0, arm0_loop);
    const a0 = try b.readVar(1, arm0_loop);
    const r0 = try b.call(0, .u64, &.{a0});
    const r1 = try b.call(0, .u64, &.{try b.bitXor(r0, inv)});
    const r2 = try b.call(0, .u64, &.{r1});
    const a0_next = try b.add(r2, inv);
    const c0_next = try b.sub(c0, one);
    try b.writeVar(0, arm0_loop, c0_next);
    try b.writeVar(1, arm0_loop, a0_next);
    try b.writeVar(2, arm0_loop, a0_next);
    try b.branch(c0_next, arm0_loop, exit);
    try b.sealBlock(arm0_loop);

    // Dispatch chain: mode == 1, 2, 3, else 4.
    b.switchToBlock(d1);
    try b.sealBlock(d1);
    try b.branch(try b.cmp(.cmp_eq, mode, one), arm_pre[0], d2);
    b.switchToBlock(d2);
    try b.sealBlock(d2);
    try b.branch(try b.cmp(.cmp_eq, mode, try b.constU64(2)), arm_pre[1], d3);
    b.switchToBlock(d3);
    try b.sealBlock(d3);
    try b.branch(try b.cmp(.cmp_eq, mode, try b.constU64(3)), arm_pre[2], arm_pre[3]);

    // Four multi-block sibling loops at exponentially decaying frequencies.
    for (0..4) |k| {
        b.switchToBlock(arm_pre[k]);
        try b.sealBlock(arm_pre[k]);
        try b.writeVar(0, arm_pre[k], n);
        try b.writeVar(1, arm_pre[k], mode);
        try b.jump(arm_head[k]);

        b.switchToBlock(arm_head[k]);
        const cnt = try b.readVar(0, arm_head[k]);
        const acc = try b.readVar(1, arm_head[k]);
        try b.branch(try b.bitAnd(cnt, one), arm_then[k], arm_else[k]);

        b.switchToBlock(arm_then[k]);
        try b.sealBlock(arm_then[k]);
        const vt = try b.add(acc, inv);
        try b.writeVar(1, arm_then[k], vt);
        try b.jump(arm_latch[k]);

        b.switchToBlock(arm_else[k]);
        try b.sealBlock(arm_else[k]);
        const ve = try b.bitXor(acc, inv);
        try b.writeVar(1, arm_else[k], ve);
        try b.jump(arm_latch[k]);

        b.switchToBlock(arm_latch[k]);
        try b.sealBlock(arm_latch[k]);
        const merged = try b.readVar(1, arm_latch[k]);
        const cnt_next = try b.sub(cnt, one);
        try b.writeVar(0, arm_latch[k], cnt_next);
        try b.writeVar(1, arm_latch[k], merged);
        try b.writeVar(2, arm_latch[k], merged);
        try b.branch(cnt_next, arm_head[k], exit);
        try b.sealBlock(arm_head[k]);
    }

    b.switchToBlock(exit);
    try b.sealBlock(exit);
    const out_val = try b.readVar(2, exit);
    try b.ret(try b.bitXor(out_val, inv));
    const f = try b.finish();

    // Constrain to caller-saved regs only (4 regs) so arm 0's calls force `inv` to spill in the base plan,
    // while each sibling loop (`cnt`, `acc`, `one`) has a free GPR for `inv`.
    const prev = regalloc.withheld;
    defer regalloc.withheld = prev;
    Sample.only(&.{ 7, 6, 8, 9 });

    const X86Splits = For(X86TestArch);
    const base_plan = try X86Splits.Plan.init(a, &f, .native, null, &.{});
    var hot_blocks: [16]u32 = undefined;
    for (0..4) |k| {
        hot_blocks[4 * k + 0] = arm_head[k];
        hot_blocks[4 * k + 1] = arm_then[k];
        hot_blocks[4 * k + 2] = arm_else[k];
        hot_blocks[4 * k + 3] = arm_latch[k];
    }
    // Unsplit plan spills `inv` and reloads it inside all four hot sibling loops.
    try t.expect(countSpillReadsIn(&base_plan, &hot_blocks) >= 8);

    // Per-loop splitting eliminates EVERY spilled read across all four sibling loops (including arms 3 & 4).
    const split = try X86Splits.run(a, &f, .native, null);
    try t.expect(split.map.len != 0);
    try t.expect(split.plan.cost() < base_plan.cost());
    try t.expectEqual(@as(usize, 0), countSpillReadsIn(split.plan, &hot_blocks));
    try splits_check.prove(a, &f, split.plan.func, split.map);

    // Verify full lowering + promotion + regalloc_check under target-specific 4-reg pressure
    // on SysV, Win64, and AArch64.
    var m: ssa.Module = .{};
    _ = try m.addFunction(a, callee_fn);
    const dispatch_id = try m.addFunction(a, f);
    var sysv = try x86.compileModule(a, &m, .native);
    defer sysv.deinit(a);

    Sample.only(&.{ 1, 2, 8, 9 });
    const X86WinSplits = For(X86WinTestArch);
    const win_base = try X86WinSplits.Plan.init(a, &f, .native, null, &.{});
    try t.expect(countSpillReadsIn(&win_base, &hot_blocks) >= 8);
    const win_split = try X86WinSplits.run(a, &f, .native, null);
    try t.expect(win_split.map.len != 0);
    try t.expectEqual(@as(usize, 0), countSpillReadsIn(win_split.plan, &hot_blocks));
    try splits_check.prove(a, &f, win_split.plan.func, win_split.map);
    var win64 = try x86.compileModule(a, &m, .native_windows);
    defer win64.deinit(a);

    Sample.only(&.{ 9, 10, 11, 12 });
    const ArmSplits = @import("aarch64/regalloc.zig").Splits;
    const arm_base = try ArmSplits.Plan.init(a, &f, .native, null, &.{});
    try t.expect(countSpillReadsIn(&arm_base, &hot_blocks) >= 8);
    const arm_split = try ArmSplits.run(a, &f, .native, null);
    try t.expect(arm_split.map.len != 0);
    try t.expectEqual(@as(usize, 0), countSpillReadsIn(arm_split.plan, &hot_blocks));
    try splits_check.prove(a, &f, arm_split.plan.func, arm_split.map);
    var arm64 = try aarch64.compileModule(a, &m, .native, .{});
    defer arm64.deinit(a);

    if (builtin.cpu.arch == .x86_64 and builtin.os.tag == .linux) {
        var jit = try JitArena.load(a, &sysv);
        defer jit.deinit();
        const run_fn = try jit.getFn(*const fn (u64, u64, u64) callconv(.c) u64, dispatch_id);
        const inv_val: u64 = 0x1234_5678_9abc;
        const n_val: u64 = 6;
        for (0..5) |arm_mode| {
            var exp: u64 = 0;
            if (arm_mode == 0) {
                var acc = inv_val;
                for (0..n_val) |_| {
                    const x0 = acc +% 7;
                    const x1 = (x0 ^ inv_val) +% 7;
                    const x2 = x1 +% 7;
                    acc = x2 +% inv_val;
                }
                exp = acc ^ inv_val;
            } else {
                var acc: u64 = arm_mode;
                var cnt = n_val;
                while (cnt > 0) : (cnt -= 1) {
                    acc = if ((cnt & 1) != 0) acc +% inv_val else acc ^ inv_val;
                }
                exp = acc ^ inv_val;
            }
            try t.expectEqual(exp, run_fn(arm_mode, n_val, inv_val));
        }
    }
}

test "per-loop takeLoops evicts distinct dormant occupants in multiple sibling loops and sequential loops" {
    const t = std.testing;
    const regalloc = @import("regalloc.zig");
    const x86 = @import("x86_64.zig");
    const aarch64 = @import("aarch64.zig");
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();

    // Two sequential loops (`loop1` exiting directly to `loop2` header) plus an outer spilled value `hot`:
    // `hot` crosses clobbering calls in `pre` (spilling in the base plan), while `d1` and `d2` are produced
    // after the calls and occupy 2 of the 5 registers alongside `cnt`/`acc`/`one` across both loops.
    // `d2` is dormant in `loop1` and `d1` is dormant in `loop2`, so multi-component `takeLoops()` evicts
    // `d2` in `loop1` and `d1` in `loop2` independently.
    var b = try ssa.SsaBuilder.init(a, "seq_loop_evict", &.{ .u64, .u64 }, .u64);
    const entry = try b.createBlock();
    const pre = try b.createBlock();
    const setup = try b.createBlock();
    const loop1 = try b.createBlock();
    const loop2 = try b.createBlock();
    const exit = try b.createBlock();

    b.switchToBlock(entry);
    try b.sealBlock(entry);
    const n = try b.param(0);
    const hot = try b.param(1);
    try b.declareVar(0, .u64);
    try b.declareVar(1, .u64);
    try b.writeVar(0, entry, n);
    try b.jump(pre);

    // Call-heavy pre-loop forces `hot` to spill in `base_plan` (save cost >> worth).
    b.switchToBlock(pre);
    const pre_c = try b.readVar(0, pre);
    var seed = pre_c;
    for (0..6) |_| seed = try b.call(0, .u64, &.{seed});
    try b.writeVar(0, pre, seed);
    try b.branch(seed, pre, setup);
    try b.sealBlock(pre);

    // Produce `d1`/`d2` after the call loop so they cross zero calls and occupy registers across both loops.
    b.switchToBlock(setup);
    try b.sealBlock(setup);
    const d1 = try b.add(seed, n);
    const d2 = try b.bitXor(d1, seed);
    try b.writeVar(0, setup, seed);
    try b.writeVar(1, setup, d1);
    try b.jump(loop1);

    // Loop 1 reads `hot` and `d1` (so `d2` is dormant here), then jumps directly to `loop2`.
    b.switchToBlock(loop1);
    const c1 = try b.readVar(0, loop1);
    const a1 = try b.readVar(1, loop1);
    const t1 = try b.add(try b.bitXor(a1, hot), d1);
    const t1b = try b.add(t1, hot);
    const c1_next = try b.sub(c1, d1);
    try b.writeVar(0, loop1, c1_next);
    try b.writeVar(1, loop1, t1b);
    try b.branch(c1_next, loop1, loop2);
    try b.sealBlock(loop1);

    // Loop 2 reads `hot` and `d2` (so `d1` is dormant here), directly entered from `loop1`.
    b.switchToBlock(loop2);
    const c2 = try b.readVar(0, loop2);
    const a2 = try b.readVar(1, loop2);
    const t2 = try b.add(try b.bitXor(a2, hot), d2);
    const t2b = try b.add(t2, hot);
    const c2_next = try b.sub(c2, d2);
    try b.writeVar(0, loop2, c2_next);
    try b.writeVar(1, loop2, t2b);
    try b.branch(c2_next, loop2, exit);
    try b.sealBlock(loop2);

    b.switchToBlock(exit);
    try b.sealBlock(exit);
    const fin = try b.add(try b.add(t2b, d1), d2);
    try b.ret(try b.bitXor(fin, hot));
    const f = try b.finish();

    var cb = try ssa.SsaBuilder.init(a, "noop", &.{.u64}, .u64);
    const ce = try cb.createBlock();
    cb.switchToBlock(ce);
    try cb.sealBlock(ce);
    try cb.ret(try cb.param(0));
    const callee_fn = try cb.finish();

    const prev = regalloc.withheld;
    defer regalloc.withheld = prev;
    Sample.only(&.{ 7, 6, 8, 9 });

    const X86Splits = For(X86TestArch);
    const base_plan = try X86Splits.Plan.init(a, &f, .native, null, &.{});
    try t.expect(countSpillReadsIn(&base_plan, &.{ loop1, loop2 }) >= 4);
    const split = try X86Splits.run(a, &f, .native, null);
    try t.expect(split.map.len != 0);
    try t.expect(split.plan.cost() < base_plan.cost());
    try t.expectEqual(@as(usize, 0), countSpillReadsIn(split.plan, &.{ loop1, loop2 }));
    try splits_check.prove(a, &f, split.plan.func, split.map);

    var m: ssa.Module = .{};
    _ = try m.addFunction(a, callee_fn);
    _ = try m.addFunction(a, f);
    var sysv = try x86.compileModule(a, &m, .native);
    defer sysv.deinit(a);

    Sample.only(&.{ 1, 2, 8, 9 });
    const X86WinSplits = For(X86WinTestArch);
    const win_base = try X86WinSplits.Plan.init(a, &f, .native, null, &.{});
    try t.expect(countSpillReadsIn(&win_base, &.{ loop1, loop2 }) >= 4);
    const win_split = try X86WinSplits.run(a, &f, .native, null);
    try t.expect(win_split.map.len != 0);
    try t.expectEqual(@as(usize, 0), countSpillReadsIn(win_split.plan, &.{ loop1, loop2 }));
    try splits_check.prove(a, &f, win_split.plan.func, win_split.map);
    var win64 = try x86.compileModule(a, &m, .native_windows);
    defer win64.deinit(a);

    Sample.only(&.{ 9, 10, 11, 12 });
    const ArmSplits = @import("aarch64/regalloc.zig").Splits;
    const arm_base = try ArmSplits.Plan.init(a, &f, .native, null, &.{});
    try t.expect(countSpillReadsIn(&arm_base, &.{ loop1, loop2 }) >= 4);
    const arm_split = try ArmSplits.run(a, &f, .native, null);
    try t.expect(arm_split.map.len != 0);
    try t.expectEqual(@as(usize, 0), countSpillReadsIn(arm_split.plan, &.{ loop1, loop2 }));
    try splits_check.prove(a, &f, arm_split.plan.func, arm_split.map);
    var arm64 = try aarch64.compileModule(a, &m, .native, .{});
    defer arm64.deinit(a);
}

test "PGO profile heat keeps hot path register-resident and pushes spills and saves into 0-sample cold callee arm" {
    const t = std.testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();

    // 1. Hot loop with a 0-sample callee arm (NOT attrs.cold): both `hot_arm` and `slow_arm` call
    //    helpers (`callee 1` sampled hot vs `callee 0` 0 samples), and `inv` is live across the loop
    //    and read once in `hot_arm`. Without PGO both arms are 50/50 so caller-save cost around
    //    `slow_arm` exceeds `inv`'s worth and forces `inv` to spill on every hot iteration. With PGO,
    //    `slow_arm` is marked cold (`cold_weight`) so `inv` stays register-resident across the hot
    //    loop and saves only inside `slow_arm`.
    {
        var b = try ssa.SsaBuilder.init(a, "pgo_hot_vs_zero_arm", &.{ .u64, .u64, .u64 }, .u64);
        defer b.deinit();
        const entry = try b.createBlock();
        const head = try b.createBlock();
        const body = try b.createBlock();
        const hot_arm = try b.createBlock();
        const slow_arm = try b.createBlock();
        const exit = try b.createBlock();

        b.switchToBlock(entry);
        const n = try b.param(0);
        const inv = try b.param(1);
        const acc_init = try b.param(2);
        try b.writeVar(0, entry, n);
        try b.writeVar(1, entry, acc_init);
        try b.jump(head);

        b.switchToBlock(head);
        const rem = try b.readVar(0, head);
        const acc = try b.readVar(1, head);
        try b.branch(rem, body, exit);

        b.switchToBlock(body);
        const rem_next = try b.sub(rem, try b.constU64(1));
        try b.writeVar(0, body, rem_next);
        const cond = try b.cmp(.cmp_ne, try b.bitAnd(rem_next, try b.constU64(7)), try b.constU64(0));
        try b.branch(cond, hot_arm, slow_arm);

        b.switchToBlock(hot_arm);
        // Callee 1 is a leaf (IPRA preserves r8/r9) and sampled hot (4000 samples).
        const step = try b.call(1, .u64, &.{acc});
        try b.writeVar(1, hot_arm, try b.add(step, inv));
        try b.jump(head);

        b.switchToBlock(slow_arm);
        // Callee 0 has 0 samples (not attrs.cold) and clobbers all caller-saved registers.
        const fix = try b.call(0, .u64, &.{acc});
        try b.writeVar(1, slow_arm, fix);
        try b.jump(head);
        try b.sealBlock(head);

        b.switchToBlock(exit);
        try b.sealBlock(exit);
        try b.ret(acc);

        var f = try b.finish();
        f.profile_count = 4000;
        const inv_id: Id = for (f.insts.items(.op), f.insts.items(.aux), 0..) |op, aux, idx| {
            if (op == .param and aux == 1) break @intCast(idx);
        } else unreachable;

        const regalloc = @import("regalloc.zig");
        const prev = regalloc.withheld;
        defer regalloc.withheld = prev;
        // 4 caller-saved registers only (no callee-saved regs); callee 1 preserves rsi/r8/r9, callee 0 clobbers all.
        Sample.only(&.{ 7, 6, 8, 9 });

        const X86Splits = For(X86TestArch);
        // Callee 0 clobbers all; callee 1 clobbers only rax (+ rdi arg0 via ABI), preserving rsi/r8/r9.
        const unprof_masks = [_]u32{ 0xffff, 0x0001 };
        const pgo_masks = [_]u32{
            0xffff | ssa.frequency.encodeMaskMeta(true, 0, false),
            0x0001 | ssa.frequency.encodeMaskMeta(true, 4000, false),
        };

        const unprof = try X86Splits.run(a, &f, .native, &unprof_masks);
        const profiled = try X86Splits.run(a, &f, .native, &pgo_masks);

        try t.expect(!unprof.plan.cold[slow_arm]);
        try t.expect(profiled.plan.cold[slow_arm]);
        try t.expectEqual(ssa.frequency.cold_weight, profiled.plan.often[slow_arm]);
        // Without PGO, `inv` spills on every hot iteration; with PGO, `inv` stays register-resident
        // and all call-saves sit strictly inside the 0-sample cold arm.
        const unprof_inv = if (unprof.map.len != 0) unprof.map[inv_id] else inv_id;
        const pgo_inv = if (profiled.map.len != 0) profiled.map[inv_id] else inv_id;
        try t.expectEqual(.spill, unprof.plan.at(unprof_inv).tag);
        try t.expectEqual(.reg, profiled.plan.at(pgo_inv).tag);
        try t.expect(profiled.plan.saves.len > unprof.plan.saves.len);
        for (profiled.plan.saves) |sv| {
            try t.expect(profiled.plan.cold[profiled.plan.alive.home[sv.at]]);
        }
    }

    // 2. Relative callee heat (5000 vs 5, neither 0-sample): spills are pushed out of the hot arm
    //    into the warm arm when competing for registers.
    {
        var b = try ssa.SsaBuilder.init(a, "pgo_rel_heat_spill", &.{ .u64, .u64, .u64 }, .u64);
        defer b.deinit();
        const entry = try b.createBlock();
        const hot_arm = try b.createBlock();
        const warm_arm = try b.createBlock();
        const join = try b.createBlock();

        b.switchToBlock(entry);
        const x = try b.param(0);
        const y = try b.param(1);
        const z = try b.param(2);
        try b.branch(x, hot_arm, warm_arm);

        b.switchToBlock(hot_arm);
        const h1 = try b.add(y, z);
        const h2 = try b.bitXor(y, x);
        const h3 = try b.add(h1, h2);
        const hc = try b.call(0, .u64, &.{h3});
        const h4 = try b.add(try b.add(hc, h1), h2);
        try b.writeVar(0, hot_arm, try b.add(h4, h3));
        try b.jump(join);

        b.switchToBlock(warm_arm);
        const w1 = try b.sub(y, z);
        const w2 = try b.bitOr(y, x);
        const w3 = try b.add(w1, w2);
        const wc = try b.call(1, .u64, &.{w3});
        const w4 = try b.add(try b.add(wc, w1), w2);
        try b.writeVar(0, warm_arm, try b.add(w4, w3));
        try b.jump(join);

        b.switchToBlock(join);
        try b.ret(try b.readVar(0, join));

        var f = try b.finish();
        f.profile_count = 5000;

        const regalloc = @import("regalloc.zig");
        const prev = regalloc.withheld;
        defer regalloc.withheld = prev;
        // Tight register pool: 3 callee-saved + 2 caller-saved regs forces one arm to spill if both
        // arms have equal priority, or lets the 5000-sample arm keep its temps in callee-saved regs.
        Sample.only(&.{ 7, 6, 3, 12, 13 });

        const X86Splits = For(X86TestArch);
        const masks_hot0 = [_]u32{
            0xffff | ssa.frequency.encodeMaskMeta(true, 5000, false),
            0xffff | ssa.frequency.encodeMaskMeta(true, 5, false),
        };
        const masks_hot1 = [_]u32{
            0xffff | ssa.frequency.encodeMaskMeta(true, 5, false),
            0xffff | ssa.frequency.encodeMaskMeta(true, 5000, false),
        };
        const p0 = try X86Splits.Plan.init(a, &f, .native, &masks_hot0, &.{});
        const p1 = try X86Splits.Plan.init(a, &f, .native, &masks_hot1, &.{});
        try t.expect(p0.often[hot_arm] > 500 * p0.often[warm_arm]);
        try t.expect(p1.often[warm_arm] > 500 * p1.often[hot_arm]);
        try t.expectEqual(@as(usize, 0), countSpillReadsIn(&p0, &.{hot_arm}));
        try t.expectEqual(@as(usize, 0), countSpillReadsIn(&p1, &.{warm_arm}));
    }
}

test "splits fillFree promotes a spilled web on a hot sibling arm when the other arm saturates all registers" {
    const t = std.testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();

    var b = try ssa.SsaBuilder.init(a, "fill_free_sibling_arm", &.{ .ptr, .u64, .u64 }, .u64);
    defer b.deinit();
    const entry = try b.createBlock();
    const hdr = try b.createBlock();
    const arm_free = try b.createBlock();
    const arm_busy = try b.createBlock();
    const latch = try b.createBlock();
    const exit = try b.createBlock();

    b.switchToBlock(entry);
    try b.sealBlock(entry);
    const p = try b.param(0);
    const hot_v = try b.param(1);
    const n = try b.param(2);
    const one = try b.constU64(1);
    try b.declareVar(0, .u64);
    try b.declareVar(1, .u64);
    try b.writeVar(0, entry, n);
    try b.writeVar(1, entry, one);
    try b.jump(hdr);

    b.switchToBlock(hdr);
    const i = try b.readVar(0, hdr);
    const acc = try b.readVar(1, hdr);
    const cond = try b.bitAnd(i, one);
    try b.branch(cond, arm_free, arm_busy);

    // `arm_free`: reads `hot_v` heavily while a register is free (`arm_busy` temps are dead here).
    b.switchToBlock(arm_free);
    try b.sealBlock(arm_free);
    const s1 = try b.add(acc, hot_v);
    const s2 = try b.bitXor(s1, hot_v);
    const s3 = try b.add(s2, hot_v);
    const s4 = try b.bitXor(s3, hot_v);
    const s5 = try b.add(s4, hot_v);
    try b.store64(p, s5, 0);
    try b.writeVar(1, arm_free, s5);
    try b.jump(latch);

    // `arm_busy`: saturates all 4 available registers with high-use local temps so whole-loop `fill` fails.
    b.switchToBlock(arm_busy);
    try b.sealBlock(arm_busy);
    const t0 = try b.load64(p, 8);
    const t1 = try b.load64(p, 16);
    const t2 = try b.load64(p, 24);
    const t3 = try b.load64(p, 32);
    const m0 = try b.add(try b.add(try b.add(t0, t1), try b.add(t0, t2)), try b.add(t0, t3));
    const m1 = try b.bitXor(try b.add(try b.add(t1, t2), try b.add(t1, t3)), try b.add(t2, t3));
    const m2 = try b.add(try b.add(m0, t0), try b.add(m1, t1));
    const m3 = try b.add(try b.add(m2, t2), t3);
    try b.store64(p, try b.add(m3, hot_v), 40);
    try b.writeVar(1, arm_busy, try b.add(acc, m3));
    try b.jump(latch);

    b.switchToBlock(latch);
    try b.sealBlock(latch);
    const acc_l = try b.readVar(1, latch);
    const i_next = try b.sub(i, one);
    try b.writeVar(0, latch, i_next);
    try b.writeVar(1, latch, acc_l);
    try b.branch(i_next, hdr, exit);
    try b.sealBlock(hdr);

    b.switchToBlock(exit);
    try b.sealBlock(exit);
    try b.ret(try b.add(acc_l, hot_v));

    const f = try b.finish();
    const regalloc = @import("regalloc.zig");
    const prev = regalloc.withheld;
    defer regalloc.withheld = prev;
    Sample.only(&.{ 7, 6, 3, 12 });

    const X86Splits = For(X86TestArch);
    const base = try X86Splits.Plan.init(a, &f, .native, null, &.{});
    const split = try X86Splits.run(a, &f, .native, null);
    try t.expect(split.map.len != 0);
    try t.expect(split.plan.cost() < base.cost());
    try t.expect(countSpillReadsIn(split.plan, &.{arm_free}) < countSpillReadsIn(&base, &.{arm_free}));
    try splits_check.prove(a, &f, split.plan.func, split.map);
}

test "splits splitCalls promotes a caller-saved web into a free callee-saved register in a call-heavy loop" {
    const t = std.testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();

    var b = try ssa.SsaBuilder.init(a, "split_calls_callee_reg", &.{ .ptr, .u64, .u64, .u64 }, .u64);
    defer b.deinit();
    const entry = try b.createBlock();
    const pre_loop = try b.createBlock();
    const loop = try b.createBlock();
    const exit = try b.createBlock();

    b.switchToBlock(entry);
    try b.sealBlock(entry);
    const p = try b.param(0);
    const keep = try b.param(1);
    const n = try b.param(2);
    const blocker = try b.param(3);
    const one = try b.constU64(1);
    try b.declareVar(0, .u64);
    try b.declareVar(1, .u64);
    try b.writeVar(0, entry, n);
    try b.writeVar(1, entry, one);
    try b.jump(pre_loop);

    // `pre_loop` reads `blocker` heavily across calls so `regalloc` assigns `blocker` the callee-saved reg,
    // while `keep` (live across both loops, read only in `loop`) lands in a caller-saved reg with loop saves.
    b.switchToBlock(pre_loop);
    const pi = try b.readVar(0, pre_loop);
    const pacc = try b.readVar(1, pre_loop);
    const pc = try b.call(0, .u64, &.{pacc});
    const pa1 = try b.add(try b.add(pc, blocker), blocker);
    const pa2 = try b.bitXor(pa1, blocker);
    const pa3 = try b.add(pa2, blocker);
    try b.store64(p, pa3, 0);
    const pi_next = try b.sub(pi, one);
    try b.writeVar(0, pre_loop, pi_next);
    try b.writeVar(1, pre_loop, pa3);
    try b.branch(pi_next, pre_loop, loop);
    try b.sealBlock(pre_loop);

    // Inside `loop`, `blocker` is dead so its callee-saved register is free while `keep` crosses calls.
    b.switchToBlock(loop);
    const i = try b.readVar(0, loop);
    const acc = try b.readVar(1, loop);
    const r = try b.call(0, .u64, &.{acc});
    const acc_next = try b.add(try b.add(acc, r), keep);
    const i_next = try b.sub(i, one);
    try b.store64(p, try b.bitXor(acc_next, keep), 16);
    try b.writeVar(0, loop, i_next);
    try b.writeVar(1, loop, acc_next);
    try b.branch(i_next, loop, exit);
    try b.sealBlock(loop);

    b.switchToBlock(exit);
    try b.sealBlock(exit);
    try b.ret(try b.add(try b.readVar(1, exit), keep));

    const f = try b.finish();
    const regalloc = @import("regalloc.zig");
    const prev = regalloc.withheld;
    defer regalloc.withheld = prev;
    // 2 caller-saved (rdi, rsi) + 4 callee-saved (rbx, r12, r13, r14): `p`, `i`, `acc`, and `blocker`
    // take the 4 callee-saved regs so `keep` starts in a caller-saved reg with call saves in both loops,
    // then `splitCalls` promotes `keep` into `blocker`'s vacated callee-saved reg in `loop`.
    Sample.only(&.{ 7, 6, 3, 12, 13, 14 });
    const masks = [_]u32{0xffff};

    const X86Splits = For(X86TestArch);
    const base = try X86Splits.Plan.init(a, &f, .native, &masks, &.{});
    try t.expect(base.parts()[5] > 0);
    const split = try X86Splits.run(a, &f, .native, &masks);
    try t.expect(split.map.len != 0);
    try t.expect(split.plan.cost() < base.cost());
    try t.expect(split.plan.parts()[5] < base.parts()[5]);
    try splits_check.prove(a, &f, split.plan.func, split.map);
}

test "splits splitCalls demotes a caller-saved web across a dormant multi-call chain" {
    const t = std.testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();

    var b = try ssa.SsaBuilder.init(a, "split_calls_demote_chain", &.{ .ptr, .u64, .u64 }, .u64);
    defer b.deinit();
    const entry = try b.createBlock();
    const hot = try b.createBlock();
    const call_chain = try b.createBlock();
    const exit = try b.createBlock();

    b.switchToBlock(entry);
    try b.sealBlock(entry);
    const p = try b.param(0);
    const v = try b.param(1);
    const n = try b.param(2);
    const one = try b.constU64(1);
    try b.declareVar(0, .u64);
    try b.declareVar(1, .u64);
    try b.writeVar(0, entry, n);
    try b.writeVar(1, entry, v);
    try b.jump(hot);

    b.switchToBlock(hot);
    const i = try b.readVar(0, hot);
    const acc = try b.readVar(1, hot);
    const s1 = try b.add(acc, v);
    const s2 = try b.bitXor(s1, v);
    const i_next = try b.sub(i, one);
    try b.writeVar(0, hot, i_next);
    try b.writeVar(1, hot, s2);
    try b.branch(i_next, hot, call_chain);
    try b.sealBlock(hot);

    // Dormant multi-call block: `v` is live across 4 clobbering calls with zero reads in between.
    b.switchToBlock(call_chain);
    try b.sealBlock(call_chain);
    const r0 = try b.call(0, .u64, &.{s2});
    const r1 = try b.call(0, .u64, &.{r0});
    const r2 = try b.call(0, .u64, &.{r1});
    const r3 = try b.call(0, .u64, &.{r2});
    try b.store64(p, r3, 0);
    try b.jump(exit);

    b.switchToBlock(exit);
    try b.sealBlock(exit);
    try b.ret(try b.add(r3, v));

    const f = try b.finish();
    const regalloc = @import("regalloc.zig");
    const prev = regalloc.withheld;
    defer regalloc.withheld = prev;
    // Caller-saved registers only (no callee-saved registers): `v` must stay in a caller-saved reg in `hot`,
    // then demote to memory across the 4-call dormant block rather than saving/reloading 4 times.
    Sample.only(&.{ 7, 6, 8, 9 });
    const masks = [_]u32{0xffff};

    const X86Splits = For(X86TestArch);
    const base = try X86Splits.Plan.init(a, &f, .native, &masks, &.{});
    const split = try X86Splits.run(a, &f, .native, &masks);
    try t.expect(split.map.len != 0);
    try t.expect(split.plan.cost() < base.cost());
    try t.expect(split.plan.parts()[5] < base.parts()[5]);
    try splits_check.prove(a, &f, split.plan.func, split.map);
}

test "splits criticalEdgePenalty penalizes critical branches and deeper-loop exit trampolines" {
    const t = std.testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();

    var b = try ssa.SsaBuilder.init(a, "crit_edge_penalty", &.{ .u64, .u64 }, .u64);
    defer b.deinit();
    const entry = try b.createBlock();
    const outer = try b.createBlock();
    const inner = try b.createBlock();
    const tail = try b.createBlock();
    const exit = try b.createBlock();

    b.switchToBlock(entry);
    try b.sealBlock(entry);
    const n = try b.param(0);
    const m = try b.param(1);
    const one = try b.constU64(1);
    try b.declareVar(0, .u64);
    try b.declareVar(1, .u64);
    try b.writeVar(0, entry, n);
    try b.jump(outer);

    b.switchToBlock(outer);
    const oi = try b.readVar(0, outer);
    try b.writeVar(1, outer, m);
    try b.branch(oi, inner, tail);

    b.switchToBlock(inner);
    const ii = try b.readVar(1, inner);
    const ii_next = try b.sub(ii, one);
    try b.writeVar(1, inner, ii_next);
    try b.branch(ii_next, inner, tail);
    try b.sealBlock(inner);

    b.switchToBlock(tail);
    try b.sealBlock(tail);
    const oi_next = try b.sub(oi, one);
    try b.writeVar(0, tail, oi_next);
    try b.branch(oi_next, outer, exit);
    try b.sealBlock(outer);

    b.switchToBlock(exit);
    try b.sealBlock(exit);
    try b.ret(oi_next);

    const f = try b.finish();
    const X86Splits = For(X86TestArch);
    var plan = try X86Splits.Plan.init(a, &f, .native, null, &.{});
    var search: X86Splits.Search = undefined;
    search.f = &f;
    search.plan = &plan;

    // Non-critical unconditional jump (`entry -> outer`) pays 0 penalty.
    try t.expectEqual(@as(i64, 0), search.criticalEdgePenalty(entry, outer, 100));
    // Same-depth critical branch (`outer -> tail`) pays the critical-edge jump penalty alone.
    const same_depth = search.criticalEdgePenalty(outer, tail, 100);
    try t.expectEqual(@as(i64, 50), same_depth);
    // Deeper-loop exit critical branch (`inner -> tail`, depth 2 -> depth 1) also pays inner-loop I-cache penalty.
    const deeper_exit = search.criticalEdgePenalty(inner, tail, 100);
    try t.expect(deeper_exit > same_depth);
}

test "splits lifeOf handles coalesced web member defined in an unreachable block" {
    const t = std.testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();

    var b = try ssa.SsaBuilder.init(a, "unreachable_def_member", &.{ .ptr, .u64 }, .u64);
    defer b.deinit();
    const entry = try b.createBlock();
    const dead = try b.createBlock();
    const join = try b.createBlock();
    const exit = try b.createBlock();

    b.switchToBlock(entry);
    try b.sealBlock(entry);
    const p = try b.param(0);
    const v = try b.param(1);
    const one = try b.constU64(1);
    try b.declareVar(0, .u64);
    try b.writeVar(0, entry, v);
    try b.jump(join);

    // Unreachable block defines a member coalesced into `join`'s phi web; its `home` has no live span.
    b.switchToBlock(dead);
    try b.sealBlock(dead);
    const dead_val = try b.add(v, one);
    try b.writeVar(0, dead, dead_val);
    try b.jump(join);

    b.switchToBlock(join);
    try b.sealBlock(join);
    const merged = try b.readVar(0, join);
    const r0 = try b.call(0, .u64, &.{p});
    const r1 = try b.call(0, .u64, &.{r0});
    const r2 = try b.call(0, .u64, &.{r1});
    const r3 = try b.call(0, .u64, &.{r2});
    try b.store64(p, r3, 0);
    try b.jump(exit);

    b.switchToBlock(exit);
    try b.sealBlock(exit);
    try b.ret(try b.add(r3, merged));

    const f = try b.finish();
    const regalloc = @import("regalloc.zig");
    const prev = regalloc.withheld;
    defer regalloc.withheld = prev;
    Sample.only(&.{ 7, 6, 8, 9 });
    const masks = [_]u32{0xffff};

    const X86Splits = For(X86TestArch);
    const split = try X86Splits.run(a, &f, .native, &masks);
    if (split.map.len != 0) try splits_check.prove(a, &f, split.plan.func, split.map);
}

test "splits keeps second eviction store when a bypass path skips the first spill" {
    const t = std.testing;
    const x86 = @import("x86_64.zig");
    const JitArena = @import("jit.zig").JitArena;
    const builtin = @import("builtin");
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();

    // Like the two-loop eviction test, except `entry` may branch directly to `mid_pre` bypassing `loop1`.
    // Because `loop1`'s spill no longer dominates `loop2`, `outer0` must still store to memory in `loop2`.
    var b = try ssa.SsaBuilder.init(a, "bypass_two_loops", &.{ .u64, .u64, .u64, .u64, .u64 }, .u64);
    const entry = try b.createBlock();
    const loop1 = try b.createBlock();
    const mid_pre = try b.createBlock();
    const mid_loop = try b.createBlock();
    const loop2_pre = try b.createBlock();
    const loop2 = try b.createBlock();
    const exit = try b.createBlock();
    b.switchToBlock(entry);
    try b.sealBlock(entry);
    const n = try b.param(0);
    const outer0 = try b.param(1);
    const hot1 = try b.param(2);
    const hot2 = try b.param(3);
    const seed = try b.param(4);
    try b.declareVar(0, .u64);
    try b.declareVar(1, .u64);
    try b.writeVar(0, entry, n);
    try b.writeVar(1, entry, seed);
    try b.branch(try b.cmp(.cmp_ult, seed, try b.constU64(10)), loop1, mid_pre);

    b.switchToBlock(loop1);
    const idx1 = try b.readVar(0, loop1);
    const a1 = try b.readVar(1, loop1);
    const t1 = try b.add(try b.bitXor(a1, hot1), try b.add(idx1, hot1));
    const ni1 = try b.sub(idx1, try b.constU64(1));
    try b.writeVar(0, loop1, ni1);
    try b.writeVar(1, loop1, t1);
    try b.branch(ni1, loop1, mid_pre);
    try b.sealBlock(loop1);

    b.switchToBlock(mid_pre);
    try b.sealBlock(mid_pre);
    const acc_mid_in = try b.readVar(1, mid_pre);
    try b.writeVar(0, mid_pre, n);
    try b.writeVar(1, mid_pre, acc_mid_in);
    try b.jump(mid_loop);

    b.switchToBlock(mid_loop);
    const idxm = try b.readVar(0, mid_loop);
    const am = try b.readVar(1, mid_loop);
    const m0 = try b.bitXor(am, outer0);
    const m1 = try b.add(m0, outer0);
    const m2 = try b.bitXor(m1, outer0);
    const tm = try b.add(m2, try b.add(idxm, outer0));
    const nim = try b.sub(idxm, try b.constU64(1));
    try b.writeVar(0, mid_loop, nim);
    try b.writeVar(1, mid_loop, tm);
    try b.branch(nim, mid_loop, loop2_pre);
    try b.sealBlock(mid_loop);

    b.switchToBlock(loop2_pre);
    try b.sealBlock(loop2_pre);
    try b.writeVar(0, loop2_pre, n);
    try b.writeVar(1, loop2_pre, tm);
    try b.jump(loop2);

    b.switchToBlock(loop2);
    const idx2 = try b.readVar(0, loop2);
    const a2 = try b.readVar(1, loop2);
    const t2 = try b.add(try b.bitXor(a2, hot2), try b.add(idx2, hot2));
    const ni2 = try b.sub(idx2, try b.constU64(1));
    try b.writeVar(0, loop2, ni2);
    try b.writeVar(1, loop2, t2);
    try b.branch(ni2, loop2, exit);
    try b.sealBlock(loop2);

    b.switchToBlock(exit);
    try b.sealBlock(exit);
    try b.ret(try b.add(try b.add(t2, outer0), try b.add(hot1, hot2)));
    const f = try b.finish();

    const regalloc = @import("regalloc.zig");
    const prev = regalloc.withheld;
    defer regalloc.withheld = prev;
    Sample.only(&.{ 7, 6, 8, 3 });
    const X86Splits = For(X86TestArch);
    const outer_id: Id = for (f.insts.items(.op), f.insts.items(.aux), 0..) |op, aux, idx| {
        if (op == .param and aux == 1) break @intCast(idx);
    } else unreachable;
    const split = try X86Splits.run(a, &f, .native, null);
    try t.expect(split.map.len != 0);
    try splits_check.prove(a, &f, split.plan.func, split.map);

    var evict_loop1 = false;
    var regain_mid = false;
    var evict_loop2 = false;
    for (0..split.plan.func.insts.len) |idx| {
        if (mem.findScalar(Id, split.map, @intCast(idx)) != null) continue;
        if (originOf(split.plan.func, split.map, @intCast(idx)) != outer_id) continue;
        const blk = split.plan.alive.home[idx];
        const tag = split.plan.at(@intCast(idx)).tag;
        if (blk == loop1 and tag == .spill) evict_loop1 = true;
        if ((blk == mid_pre or blk == mid_loop) and tag == .reg) regain_mid = true;
        if (blk == loop2 and tag == .spill) evict_loop2 = true;
    }
    try t.expect(evict_loop1 and regain_mid and evict_loop2);

    var m: ssa.Module = .{};
    _ = try m.addFunction(a, f);
    var img = try x86.compileModule(a, &m, .native);
    defer img.deinit(a);
    if (builtin.cpu.arch == .x86_64 and builtin.os.tag == .linux) {
        var jit = try JitArena.load(a, &img);
        defer jit.deinit();
        const run = try jit.getFn(*const fn (u64, u64, u64, u64, u64) callconv(.c) u64, 0);
        for ([_]u64{ 5, 20 }) |s_in| {
            var acc_exp: u64 = s_in;
            if (s_in < 10) {
                var ii: u64 = 8;
                while (ii > 0) : (ii -= 1) acc_exp = (acc_exp ^ 11) +% (ii +% 11);
            }
            var ii: u64 = 8;
            while (ii > 0) : (ii -= 1) acc_exp = (((acc_exp ^ 100) +% 100) ^ 100) +% (ii +% 100);
            ii = 8;
            while (ii > 0) : (ii -= 1) acc_exp = (acc_exp ^ 23) +% (ii +% 23);
            try t.expectEqual(acc_exp +% 100 +% 11 +% 23, run(8, 100, 11, 23, s_in));
        }
    }
}

test "splits handles conflicting diamond spill roots where neither branch spill dominates" {
    const t = std.testing;
    const x86 = @import("x86_64.zig");
    const JitArena = @import("jit.zig").JitArena;
    const builtin = @import("builtin");
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();

    // Diamond of two independent hot loops (`loop_a`, `loop_b`) that each evict `outer0` to memory
    // before rejoining at `mid_pre -> mid_loop -> loop2_pre -> loop2 -> exit`. Every path stores
    // `outer0` before `mid_pre`, yet neither `loop_a` nor `loop_b` dominates `loop2`.
    var b = try ssa.SsaBuilder.init(a, "diamond_two_roots", &.{ .u64, .u64, .u64, .u64, .u64 }, .u64);
    const entry = try b.createBlock();
    const loop_a = try b.createBlock();
    const loop_b = try b.createBlock();
    const mid_pre = try b.createBlock();
    const mid_loop = try b.createBlock();
    const loop2_pre = try b.createBlock();
    const loop2 = try b.createBlock();
    const exit = try b.createBlock();
    b.switchToBlock(entry);
    try b.sealBlock(entry);
    const n = try b.param(0);
    const outer0 = try b.param(1);
    const hot1 = try b.param(2);
    const hot2 = try b.param(3);
    const seed = try b.param(4);
    try b.declareVar(0, .u64);
    try b.declareVar(1, .u64);
    try b.writeVar(0, entry, n);
    try b.writeVar(1, entry, seed);
    try b.branch(try b.cmp(.cmp_ult, seed, try b.constU64(10)), loop_a, loop_b);

    b.switchToBlock(loop_a);
    const idxa = try b.readVar(0, loop_a);
    const aa = try b.readVar(1, loop_a);
    const ta = try b.add(try b.bitXor(aa, hot1), try b.add(idxa, hot1));
    const nia = try b.sub(idxa, try b.constU64(1));
    try b.writeVar(0, loop_a, nia);
    try b.writeVar(1, loop_a, ta);
    try b.branch(nia, loop_a, mid_pre);
    try b.sealBlock(loop_a);

    b.switchToBlock(loop_b);
    const idxb = try b.readVar(0, loop_b);
    const ab = try b.readVar(1, loop_b);
    const tb = try b.add(try b.bitXor(ab, hot2), try b.add(idxb, hot2));
    const nib = try b.sub(idxb, try b.constU64(1));
    try b.writeVar(0, loop_b, nib);
    try b.writeVar(1, loop_b, tb);
    try b.branch(nib, loop_b, mid_pre);
    try b.sealBlock(loop_b);

    b.switchToBlock(mid_pre);
    try b.sealBlock(mid_pre);
    const acc_mid_in = try b.readVar(1, mid_pre);
    try b.writeVar(0, mid_pre, n);
    try b.writeVar(1, mid_pre, acc_mid_in);
    try b.jump(mid_loop);

    b.switchToBlock(mid_loop);
    const idxm = try b.readVar(0, mid_loop);
    const am = try b.readVar(1, mid_loop);
    const m0 = try b.bitXor(am, outer0);
    const m1 = try b.add(m0, outer0);
    const m2 = try b.bitXor(m1, outer0);
    const tm = try b.add(m2, try b.add(idxm, outer0));
    const nim = try b.sub(idxm, try b.constU64(1));
    try b.writeVar(0, mid_loop, nim);
    try b.writeVar(1, mid_loop, tm);
    try b.branch(nim, mid_loop, loop2_pre);
    try b.sealBlock(mid_loop);

    b.switchToBlock(loop2_pre);
    try b.sealBlock(loop2_pre);
    try b.writeVar(0, loop2_pre, n);
    try b.writeVar(1, loop2_pre, tm);
    try b.jump(loop2);

    b.switchToBlock(loop2);
    const idx2 = try b.readVar(0, loop2);
    const a2 = try b.readVar(1, loop2);
    const t2 = try b.add(try b.bitXor(a2, hot2), try b.add(idx2, hot2));
    const ni2 = try b.sub(idx2, try b.constU64(1));
    try b.writeVar(0, loop2, ni2);
    try b.writeVar(1, loop2, t2);
    try b.branch(ni2, loop2, exit);
    try b.sealBlock(loop2);

    b.switchToBlock(exit);
    try b.sealBlock(exit);
    try b.ret(try b.add(try b.add(t2, outer0), try b.add(hot1, hot2)));
    const f = try b.finish();

    const regalloc = @import("regalloc.zig");
    const prev = regalloc.withheld;
    defer regalloc.withheld = prev;
    Sample.only(&.{ 7, 6, 8, 3 });
    const X86Splits = For(X86TestArch);
    const outer_id: Id = for (f.insts.items(.op), f.insts.items(.aux), 0..) |op, aux, idx| {
        if (op == .param and aux == 1) break @intCast(idx);
    } else unreachable;
    const split = try X86Splits.run(a, &f, .native, null);
    try t.expect(split.map.len != 0);
    try splits_check.prove(a, &f, split.plan.func, split.map);

    var evict_a = false;
    var evict_b = false;
    var regain_mid = false;
    var evict_loop2 = false;
    for (0..split.plan.func.insts.len) |idx| {
        if (mem.findScalar(Id, split.map, @intCast(idx)) != null) continue;
        if (originOf(split.plan.func, split.map, @intCast(idx)) != outer_id) continue;
        const blk = split.plan.alive.home[idx];
        const tag = split.plan.at(@intCast(idx)).tag;
        if (blk == loop_a and tag == .spill) evict_a = true;
        if (blk == loop_b and tag == .spill) evict_b = true;
        if ((blk == mid_pre or blk == mid_loop) and tag == .reg) regain_mid = true;
        if (blk == loop2 and tag == .spill) evict_loop2 = true;
    }
    try t.expect(evict_a and evict_b and regain_mid and evict_loop2);

    var m: ssa.Module = .{};
    _ = try m.addFunction(a, f);
    var img = try x86.compileModule(a, &m, .native);
    defer img.deinit(a);
    if (builtin.cpu.arch == .x86_64 and builtin.os.tag == .linux) {
        var jit = try JitArena.load(a, &img);
        defer jit.deinit();
        const run = try jit.getFn(*const fn (u64, u64, u64, u64, u64) callconv(.c) u64, 0);
        for ([_]u64{ 5, 20 }) |s_in| {
            var acc_exp: u64 = s_in;
            const k_first: u64 = if (s_in < 10) 11 else 23;
            var ii: u64 = 8;
            while (ii > 0) : (ii -= 1) acc_exp = (acc_exp ^ k_first) +% (ii +% k_first);
            ii = 8;
            while (ii > 0) : (ii -= 1) acc_exp = (((acc_exp ^ 100) +% 100) ^ 100) +% (ii +% 100);
            ii = 8;
            while (ii > 0) : (ii -= 1) acc_exp = (acc_exp ^ 23) +% (ii +% 23);
            try t.expectEqual(acc_exp +% 100 +% 11 +% 23, run(8, 100, 11, 23, s_in));
        }
    }
}

test "splits splitCalls bridges dormant loop headers when demoting caller-saved webs" {
    const t = std.testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();

    // Multi-block call loop: `hot` uses `v` heavily, then `call_hdr` (dormant, cost=0) -> `call_body` (1 call)
    // -> `call_hdr` -> `exit` (uses `v`). Bridging `call_hdr` + `call_body` eliminates all in-loop call saves.
    {
        var b = try ssa.SsaBuilder.init(a, "split_calls_demote_loop_bridge", &.{ .ptr, .u64, .u64 }, .u64);
        defer b.deinit();
        const entry = try b.createBlock();
        const hot = try b.createBlock();
        const call_hdr = try b.createBlock();
        const call_body = try b.createBlock();
        const exit = try b.createBlock();

        b.switchToBlock(entry);
        try b.sealBlock(entry);
        const p = try b.param(0);
        const v = try b.param(1);
        const n = try b.param(2);
        const one = try b.constU64(1);
        try b.declareVar(0, .u64);
        try b.declareVar(1, .u64);
        try b.declareVar(2, .u64);
        try b.writeVar(0, entry, n);
        try b.writeVar(1, entry, v);
        try b.jump(hot);

        b.switchToBlock(hot);
        const hi = try b.readVar(0, hot);
        const hacc = try b.readVar(1, hot);
        const hs1 = try b.sub(v, hacc);
        const hs2 = try b.sub(v, hs1);
        const hs3 = try b.sub(v, hs2);
        const hs4 = try b.sub(v, hs3);
        const hi_next = try b.sub(hi, one);
        try b.writeVar(0, hot, hi_next);
        try b.writeVar(1, hot, hs4);
        try b.writeVar(2, hot, n);
        try b.branch(hi_next, hot, call_hdr);
        try b.sealBlock(hot);

        b.switchToBlock(call_hdr);
        const ci = try b.readVar(2, call_hdr);
        const cacc = try b.readVar(1, call_hdr);
        try b.branch(ci, call_body, exit);

        b.switchToBlock(call_body);
        try b.sealBlock(call_body);
        const cr = try b.call(0, .u64, &.{cacc});
        try b.store64(p, cr, 0);
        const ci_next = try b.sub(ci, one);
        try b.writeVar(2, call_body, ci_next);
        try b.writeVar(1, call_body, cr);
        try b.jump(call_hdr);
        try b.sealBlock(call_hdr);

        b.switchToBlock(exit);
        try b.sealBlock(exit);
        try b.ret(try b.add(cacc, v));

        const f = try b.finish();
        const regalloc = @import("regalloc.zig");
        const prev = regalloc.withheld;
        defer regalloc.withheld = prev;
        Sample.only(&.{ 0, 1, 2, 6, 7, 8, 9 });
        const masks = [_]u32{0xffff};

        const v_id: Id = for (0..f.insts.len) |idx| {
            if (f.insts.items(.op)[idx] == .param and f.insts.items(.aux)[idx] == 1) break @intCast(idx);
        } else unreachable;
        const X86Splits = For(X86TestArch);
        var base = try X86Splits.Plan.init(a, &f, .native, &masks, &.{});
        try t.expect(base.parts()[5] > 0);
        // Directly verify that tight mode cannot demote `v` across the multi-block call loop,
        // while bridged mode demotes both `call_hdr` and `call_body` in one component.
        {
            var search = (try X86Splits.Search.init(a, &base)).?;
            const w = base.placing.webs.find(v_id);
            const loc = base.at(w);
            try t.expectEqual(.reg, loc.tag);
            const r_orig: u5 = @intCast(loc.val);
            const life = try search.lifeOf(w);
            const block_saves = try search.callSavesByBlock(w, life, r_orig);
            const tight = search.evalCallDemoteWith(w, life, r_orig, block_saves, false);
            search.clear(life);
            const bridged = search.evalCallDemoteWith(w, life, r_orig, block_saves, true);
            try t.expect(tight.net <= 0);
            try t.expect(bridged.net > 0);
            try t.expect(search.side[call_hdr] != 0);
            try t.expectEqual(search.side[call_hdr], search.side[call_body]);
            try t.expect(bridged.kept_mask[search.side[call_hdr]]);
            search.clear(life);
        }
        const split = try X86Splits.run(a, &f, .native, &masks);
        try t.expect(split.map.len != 0);
        try t.expect(split.plan.cost() < base.cost());
        try t.expect(split.plan.parts()[5] < base.parts()[5]);
        try splits_check.prove(a, &f, split.plan.func, split.map);
    }
}

test "splits splitCalls bridges dormant branch diamonds between single-call blocks" {
    const t = std.testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();

    // Dormant diamond between two single-call blocks (`call_a -> mid -> call_b`): tight mode cannot
    // demote either 1-call block alone, while bridged mode demotes `{call_a, mid_l, mid_r, call_b}` together.
    {
        var b = try ssa.SsaBuilder.init(a, "split_calls_demote_diamond_bridge", &.{ .ptr, .u64, .u64 }, .u64);
        defer b.deinit();
        const entry = try b.createBlock();
        const hot = try b.createBlock();
        const call_a = try b.createBlock();
        const mid_l = try b.createBlock();
        const mid_r = try b.createBlock();
        const call_b = try b.createBlock();
        const exit = try b.createBlock();

        b.switchToBlock(entry);
        try b.sealBlock(entry);
        const p = try b.param(0);
        const v = try b.param(1);
        const n = try b.param(2);
        const one = try b.constU64(1);
        try b.declareVar(0, .u64);
        try b.declareVar(1, .u64);
        try b.declareVar(2, .u64);
        try b.writeVar(0, entry, n);
        try b.writeVar(1, entry, v);
        try b.jump(hot);

        b.switchToBlock(hot);
        const hi = try b.readVar(0, hot);
        const hacc = try b.readVar(1, hot);
        const hs1 = try b.sub(v, hacc);
        const hs = try b.sub(v, hs1);
        const hi_next = try b.sub(hi, one);
        try b.writeVar(0, hot, hi_next);
        try b.writeVar(1, hot, hs);
        try b.branch(hi_next, hot, call_a);
        try b.sealBlock(hot);

        b.switchToBlock(call_a);
        try b.sealBlock(call_a);
        const ra = try b.call(0, .u64, &.{hs});
        try b.branch(ra, mid_l, mid_r);

        b.switchToBlock(mid_l);
        try b.sealBlock(mid_l);
        try b.writeVar(2, mid_l, try b.add(ra, one));
        try b.jump(call_b);

        b.switchToBlock(mid_r);
        try b.sealBlock(mid_r);
        try b.writeVar(2, mid_r, try b.sub(ra, one));
        try b.jump(call_b);

        b.switchToBlock(call_b);
        try b.sealBlock(call_b);
        const mid_val = try b.readVar(2, call_b);
        const rb = try b.call(0, .u64, &.{mid_val});
        try b.store64(p, rb, 0);
        try b.jump(exit);

        b.switchToBlock(exit);
        try b.sealBlock(exit);
        try b.ret(try b.add(rb, v));

        const f = try b.finish();
        const regalloc = @import("regalloc.zig");
        const prev = regalloc.withheld;
        defer regalloc.withheld = prev;
        Sample.only(&.{ 0, 1, 2, 6, 7, 8, 9 });
        const masks = [_]u32{0xffff};

        const v_id: Id = for (0..f.insts.len) |idx| {
            if (f.insts.items(.op)[idx] == .param and f.insts.items(.aux)[idx] == 1) break @intCast(idx);
        } else unreachable;
        const X86Splits = For(X86TestArch);
        var base = try X86Splits.Plan.init(a, &f, .native, &masks, &.{});
        try t.expect(base.parts()[5] > 0);
        {
            var search = (try X86Splits.Search.init(a, &base)).?;
            const w = base.placing.webs.find(v_id);
            const loc = base.at(w);
            try t.expectEqual(.reg, loc.tag);
            const r_orig: u5 = @intCast(loc.val);
            const life = try search.lifeOf(w);
            const block_saves = try search.callSavesByBlock(w, life, r_orig);
            const tight = search.evalCallDemoteWith(w, life, r_orig, block_saves, false);
            search.clear(life);
            const bridged = search.evalCallDemoteWith(w, life, r_orig, block_saves, true);
            try t.expect(tight.net <= 0);
            try t.expect(bridged.net > 0);
            const comp = search.side[call_a];
            try t.expect(comp != 0);
            try t.expectEqual(comp, search.side[mid_l]);
            try t.expectEqual(comp, search.side[mid_r]);
            try t.expectEqual(comp, search.side[call_b]);
            try t.expect(bridged.kept_mask[comp]);
            search.clear(life);
        }
        const split = try X86Splits.run(a, &f, .native, &masks);
        try t.expect(split.map.len != 0);
        try t.expect(split.plan.cost() < base.cost());
        try t.expect(split.plan.parts()[5] < base.parts()[5]);
        try splits_check.prove(a, &f, split.plan.func, split.map);
    }
}

test "splits splitCalls prefers tight demotion over bridging a shared hot-loop predecessor" {
    const t = std.testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();

    // Cold multi-call arm sharing a genuinely dormant predecessor (`merge`, `life.inside == 0`) with a
    // hot register-using loop: tight mode beats bridged mode, keeping `merge` in register while demoting
    // only `cold_calls`.
    {
        var b = try ssa.SsaBuilder.init(a, "split_calls_demote_tight_wins", &.{ .ptr, .u64, .u64 }, .u64);
        defer b.deinit();
        const entry = try b.createBlock();
        const merge = try b.createBlock();
        const hot_loop = try b.createBlock();
        const cold_calls = try b.createBlock();
        const exit = try b.createBlock();

        b.switchToBlock(entry);
        try b.sealBlock(entry);
        const p = try b.param(0);
        const v = try b.param(1);
        const n = try b.param(2);
        const one = try b.constU64(1);
        try b.declareVar(0, .u64);
        try b.declareVar(1, .u64);
        try b.writeVar(0, entry, n);
        try b.writeVar(1, entry, n);
        try b.jump(merge);

        b.switchToBlock(merge);
        try b.sealBlock(merge);
        try b.branch(n, hot_loop, cold_calls);

        b.switchToBlock(hot_loop);
        const hi = try b.readVar(0, hot_loop);
        const hacc = try b.readVar(1, hot_loop);
        const hs1 = try b.bitXor(try b.add(hacc, v), v);
        const hs = try b.bitXor(try b.add(hs1, v), v);
        const hi_next = try b.sub(hi, one);
        try b.writeVar(0, hot_loop, hi_next);
        try b.writeVar(1, hot_loop, hs);
        try b.branch(hi_next, hot_loop, exit);
        try b.sealBlock(hot_loop);

        b.switchToBlock(cold_calls);
        try b.sealBlock(cold_calls);
        const r0 = try b.call(0, .u64, &.{n});
        const r1 = try b.call(0, .u64, &.{r0});
        const r2 = try b.call(0, .u64, &.{r1});
        const r3 = try b.call(0, .u64, &.{r2});
        try b.store64(p, r3, 0);
        try b.writeVar(1, cold_calls, r3);
        try b.jump(exit);

        b.switchToBlock(exit);
        try b.sealBlock(exit);
        try b.ret(try b.add(try b.readVar(1, exit), v));

        const f = try b.finish();
        const regalloc = @import("regalloc.zig");
        const prev = regalloc.withheld;
        defer regalloc.withheld = prev;
        Sample.only(&.{ 0, 1, 2, 6, 7, 8, 9 });
        const masks = [_]u32{0xffff};

        const v_id: Id = for (0..f.insts.len) |idx| {
            if (f.insts.items(.op)[idx] == .param and f.insts.items(.aux)[idx] == 1) break @intCast(idx);
        } else unreachable;
        const X86Splits = For(X86TestArch);
        var base = try X86Splits.Plan.init(a, &f, .native, &masks, &.{});
        {
            var search = (try X86Splits.Search.init(a, &base)).?;
            const w = base.placing.webs.find(v_id);
            const loc = base.at(w);
            try t.expectEqual(.reg, loc.tag);
            const r_orig: u5 = @intCast(loc.val);
            const life = try search.lifeOf(w);
            const merge_idx = mem.indexOfScalar(u32, life.blocks, merge).?;
            try t.expectEqual(@as(u64, 0), life.inside[merge_idx]);
            const block_saves = try search.callSavesByBlock(w, life, r_orig);
            const tight = search.evalCallDemoteWith(w, life, r_orig, block_saves, false);
            search.clear(life);
            const bridged = search.evalCallDemoteWith(w, life, r_orig, block_saves, true);
            search.clear(life);
            try t.expect(tight.net > bridged.net);
            const chosen = search.evalCallDemote(w, life, r_orig, block_saves);
            try t.expectEqual(tight.net, chosen.net);
            try t.expectEqual(@as(u16, 0), search.side[merge]);
            try t.expect(search.side[cold_calls] != 0);
            try t.expect(chosen.kept_mask[search.side[cold_calls]]);
            search.clear(life);
        }
        const split = try X86Splits.run(a, &f, .native, &masks);
        try t.expect(split.map.len != 0);
        try t.expect(split.plan.cost() < base.cost());
        try t.expect(split.plan.parts()[5] < base.parts()[5]);
        try splits_check.prove(a, &f, split.plan.func, split.map);
    }
}

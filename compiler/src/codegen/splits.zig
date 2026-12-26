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

/// For tests: a split stays though it costs more, so that random programs have many.
pub threadlocal var always_in_test = false;

/// Blocks times cuts of one function.
const most_places = 1 << 22;
const most_limits = 12;
/// Webs that give way for one.
const most_victims = 8;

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
            const plan = try a.create(Plan);
            plan.* = try Plan.init(a, f, mode, masks, &.{});
            const whole: Result = .{ .plan = plan };
            if (mode != .native or !@import("../ir/opt.zig").passes.runs(.splits)) return whole;
            // A parameter would be made again there.
            if (f.blocks.items.len < 2 or f.predsOf(0).len != 0) return whole;
            const used = plan.placing.used;
            defer plan.placing.used = used;
            var search = try Search.init(a, plan) orelse return whole;
            for (search.waiting) |w| try search.fill(w);
            for (search.waiting) |w| try search.take(w);
            if (search.cuts.items.len == 0) return whole;
            var edit: Edit = .{ .s = &search, .row = try a.alloc(u32, f.insts.len) };
            const parted = try edit.make();
            const now = try a.create(Plan);
            now.* = try Plan.init(a, parted.func, mode, masks, parted.given);
            plan.placing.used = used;
            if (!(@import("builtin").is_test and always_in_test) and now.cost() >= plan.cost()) return whole;
            try splits_check.prove(a, f, parted.func, parted.map);
            return .{ .plan = now, .map = parted.map };
        }

        /// Side 0 of a cut is memory, side `k` is the register `registers[k - 1]`.
        const Cut = struct {
            web: Id,
            /// For each block.
            side: []const u16,
            registers: []const u5,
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
            };
        };

        const Search = struct {
            a: Allocator,
            f: *const Function,
            plan: *Plan,
            /// Webs in memory, those with the most to win first.
            waiting: []const Id,
            cuts: ArrayList(Cut) = .empty,
            /// The cut of each web, or NONE.
            of: []u32,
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
            work: []u32,

            const Read = struct { block: u32, often: u32, next: u32 };

            fn init(a: Allocator, plan: *Plan) !?Search {
                const f = plan.func;
                const n = f.insts.len;
                const webs = plan.placing.webs;
                var waiting: ArrayList(Id) = .empty;
                for (0..n) |v| {
                    const w: Id = @intCast(v);
                    if (webs.find(w) == w and plan.alive.of(v).len != 0 and plan.at(w).tag == .spill) {
                        try waiting.append(a, w);
                    }
                }
                if (waiting.items.len == 0) return null;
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
                var self: Search = .{
                    .a = a,
                    .f = f,
                    .plan = plan,
                    .waiting = waiting.items,
                    .of = try a.alloc(u32, n),
                    .first = first,
                    .members = members,
                    .heads = try a.alloc(u32, n),
                    .reads = &.{},
                    .lives = try a.alloc(?*const Life, n),
                    .place = try a.alloc(u32, f.blocks.items.len),
                    .side = try a.alloc(u16, f.blocks.items.len),
                    .work = try a.alloc(u32, f.blocks.items.len),
                };
                @memset(self.of, NONE);
                @memset(self.lives, null);
                @memset(self.place, NONE);
                @memset(self.side, 0);
                try self.readAll();
                return self;
            }

            /// Every read but those of a phi in the same web, which is no move.
            fn readAll(s: *Search) !void {
                const f = s.f;
                const often = s.plan.often;
                const webs = s.plan.placing.webs;
                @memset(s.heads, NONE);
                var all: ArrayList(Read) = .empty;
                for (f.blocks.items, 0..) |block, b| {
                    for (block.inst_start..block.inst_end) |i| {
                        const phi = f.insts.items(.op)[i] == .phi;
                        if (phi and s.plan.alive.of(i).len == 0) continue;
                        var inputs = f.operands(i);
                        while (inputs.next()) |x| {
                            if (phi and webs.find(x.value) == webs.find(@intCast(i))) continue;
                            const from = x.block orelse @as(u32, @intCast(b));
                            try all.append(s.a, .{
                                .block = from,
                                .often = @min(often[from], often[b]),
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
            fn words(s: *const Search, w: Id) bool {
                const ops = s.f.insts.items(.op);
                const tys = s.f.insts.items(.ty);
                for (s.webOf(w)) |v| {
                    if (!tys[v].isIntOrPtr() or ops[v] == .const_u64) return false;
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
                        bits = if (end >= 32) 0 else bits & @as(u64, std.math.maxInt(u64)) << @intCast(2 * end);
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
                    if (f.insts.items(.op)[v] == .phi) {
                        for (f.phiArgsOf(v)) |inc| {
                            if (s.plan.placing.webs.find(inc.value) != w) {
                                inside[s.place[home]] += @min(often[home], often[inc.block]);
                            }
                        }
                    } else inside[s.place[home]] += often[home];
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
                    for (f.predsOf(b)) |p| {
                        if (s.place[p] == NONE or
                            !alive_.holds(spans, alive_.reads(f.blocks.items[p].inst_end - 1) + 1))
                        {
                            continue;
                        }
                        try edges.append(s.a, .{
                            .from = p,
                            .to = b,
                            .often = @min(often[p], often[b]),
                            .home = alive.home[v],
                        });
                    }
                }
                for (blocks.items) |b| s.place[b] = NONE;
                const life = try s.a.create(Life);
                life.* = .{ .blocks = blocks.items, .inside = inside, .edges = edges.items };
                s.lives[w] = life;
                return life;
            }

            /// Leaves in `side` a number for each part of the life of `w` that hangs together and runs at least as
            /// often as `limit`. A landing pad goes with its call, as nothing can stand on the way into it.
            fn parts(s: *Search, life: *const Life, limit: u32) !u16 {
                const f = s.f;
                var count: u16 = 0;
                const unseen = std.math.maxInt(u16);
                for (life.blocks) |b| s.side[b] = if (s.plan.often[s.callOf(b)] >= limit) unseen else 0;
                for (life.blocks) |b| {
                    if (s.side[b] != unseen) continue;
                    if (count == unseen - 1) return count;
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
            fn gains(s: *Search, life: *const Life, count: u16) ![]i64 {
                const sums = try s.a.alloc(i64, count + 1);
                @memset(sums, 0);
                for (life.blocks, life.inside) |b, cost| sums[s.side[b]] += @intCast(cost);
                for (life.edges) |e| {
                    const from = s.side[e.from];
                    const to = s.side[e.to];
                    if (from == to) continue;
                    // Both ends are of one side if both are registers.
                    std.debug.assert(from == 0 or to == 0);
                    if (to != 0) {
                        sums[to] -= @intCast(e.often);
                    } else if (s.side[e.home] != 0) {
                        sums[from] -= @intCast(e.often);
                    }
                }
                return sums;
            }

            /// The moments of `w` on `side`, and those at which the ways out of it store.
            fn spansOf(s: *Search, w: Id, life: *const Life, side: u16) ![]const Span {
                const f = s.f;
                const home = s.plan.alive.home;
                var list: ArrayList(Span) = .empty;
                for (s.plan.placing.webs.web[w].spans) |span| {
                    var bits = span.bits;
                    var kept: u64 = 0;
                    while (bits != 0) : (bits &= bits - 1) {
                        const i = 32 * @as(usize, span.chunk) + @ctz(bits) / 2;
                        if (s.side[home[@min(i, home.len - 1)]] == side) kept |= bits & (~bits + 1);
                    }
                    if (kept != 0) try list.append(s.a, .{ .chunk = span.chunk, .bits = kept });
                }
                for (life.edges) |e| {
                    if (s.side[e.from] != side or s.side[e.to] == side or f.predsOf(e.to).len != 1) continue;
                    for (f.blocks.items[e.to].inst_start..f.bodyOf(e.to) + 1) |i| {
                        const one = [1]Span{.{
                            .chunk = @intCast(i / 32),
                            .bits = @as(u64, 3) << @intCast(2 * (i % 32)),
                        }};
                        const more = try alive_.join(s.a, list.items, &one);
                        list = .fromOwnedSlice(@constCast(more));
                    }
                }
                return list.items;
            }

            /// Different numbers of runs of the blocks that read or write, the highest first.
            fn limitsOf(s: *const Search, life: *const Life, limits: *[most_limits]u32) []const u32 {
                var n: usize = 0;
                for (life.blocks, life.inside) |b, cost| {
                    const x = s.plan.often[b];
                    if (cost == 0 or mem.findScalar(u32, limits[0..n], x) != null) continue;
                    if (n < limits.len) {
                        limits[n] = x;
                        n += 1;
                    } else if (x > limits[n - 1]) limits[n - 1] = x else continue;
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

            /// For each register, how often `w` is moved to or from another one on side `k` if it is in that one. In
            /// memory each of these is a load or a store.
            fn moves(s: *const Search, w: Id, k: u16) [Ra.MAX_REGS]i64 {
                const p = &s.plan.placing;
                var saved: [Ra.MAX_REGS]i64 = @splat(0);
                var all: i64 = 0;
                for (p.wishes[p.first_wish[w]..p.first_wish[w + 1]]) |x| {
                    if (s.side[x.at] != k) continue;
                    const r = if (x.other >= webs_.Wish.fixed)
                        x.other - webs_.Wish.fixed
                    else
                        s.registerOf(x.other, x.other_at);
                    if (r >= Ra.MAX_REGS) continue;
                    const often: i64 = @min(s.plan.often[x.at], s.plan.often[x.other_at]);
                    all += often;
                    saved[r] += often;
                }
                for (&saved) |*x| x.* = all - x.*;
                return saved;
            }

            const Offer = struct { net: i64, register: u5 };

            /// The register that is free for `spans` and costs least.
            fn offer(s: *const Search, w: Id, k: u16, spans: []const Span, gain: i64) ?Offer {
                const p = &s.plan.placing;
                const costs = p.prices(w, spans);
                const moved = s.moves(w, k);
                var best: ?Offer = null;
                for ([_][]const u5{ p.pool, p.kept }) |pool| {
                    for (pool) |r| {
                        const net = gain - costs[r] - moved[r];
                        if (net <= (if (best) |b| b.net else 0) or !p.free(r, spans)) continue;
                        best = .{ .net = net, .register = r };
                    }
                }
                return best;
            }

            /// Puts `w` into registers that nobody has, where that saves something.
            fn fill(s: *Search, w: Id) !void {
                if (!s.words(w)) return;
                const life = try s.lifeOf(w);
                var buffer: [most_limits]u32 = undefined;
                var best: ?Cut = null;
                var most: i64 = 0;
                for (s.limitsOf(life, &buffer)) |limit| {
                    defer s.clear(life);
                    const count = try s.parts(life, limit);
                    const sums = try s.gains(life, count);
                    const registers = try s.a.alloc(u5, count);
                    const drop = try s.a.alloc(bool, count + 1);
                    @memset(drop, true);
                    var net: i64 = 0;
                    for (1..count + 1) |k| {
                        if (sums[k] <= 0) continue;
                        const x = s.offer(w, @intCast(k), try s.spansOf(w, life, @intCast(k)), sums[k]) orelse continue;
                        registers[k - 1] = x.register;
                        drop[k] = false;
                        net += x.net;
                    }
                    if (net <= most) continue;
                    most = net;
                    for (life.blocks) |b| {
                        if (drop[s.side[b]]) {
                            s.side[b] = 0;
                        }
                    }
                    best = .{ .web = w, .side = try s.a.dupe(u16, s.side), .registers = registers };
                }
                const cut = best orelse return;
                try s.commit(cut);
            }

            fn commit(s: *Search, cut: Cut) !void {
                const life = try s.lifeOf(cut.web);
                const p = &s.plan.placing;
                @memcpy(s.side, cut.side);
                defer @memset(s.side, 0);
                for (cut.registers, 1..) |r, k| {
                    const spans = try s.spansOf(cut.web, life, @intCast(k));
                    if (spans.len == 0) continue;
                    p.used |= @as(u32, 1) << r;
                    for (spans) |x| p.taken[@as(usize, r) * p.chunks + x.chunk] |= x.bits;
                }
                s.of[cut.web] = @intCast(s.cuts.items.len);
                try s.cuts.append(s.a, cut);
            }

            /// Takes a register from others for the part of `w` that wins most.
            fn take(s: *Search, w: Id) !void {
                if (s.of[w] != NONE or !s.words(w)) return;
                const life = try s.lifeOf(w);
                var buffer: [most_limits]u32 = undefined;
                var best: ?Theft = null;
                for (s.limitsOf(life, &buffer)) |limit| {
                    defer s.clear(life);
                    const count = try s.parts(life, limit);
                    const sums = try s.gains(life, count);
                    for (sums[1..], 1..) |gain, k| {
                        const net = if (best) |b| b.net else 0;
                        if (gain <= net) continue;
                        const found = try s.theft(w, life, @intCast(k), gain, net) orelse continue;
                        best = found;
                    }
                }
                const x = best orelse return;
                const p = &s.plan.placing;
                for (x.victims[0..x.count]) |v| {
                    const theirs = try s.lifeOf(v);
                    const side = try s.a.alloc(u16, s.f.blocks.items.len);
                    @memset(side, 0);
                    for (theirs.blocks) |b| side[b] = @intFromBool(x.side[b] == 0);
                    for (p.webs.web[v].spans) |span| {
                        p.taken[@as(usize, x.register) * p.chunks + span.chunk] &= ~span.bits;
                    }
                    try s.commit(.{ .web = v, .side = side, .registers = try s.a.dupe(u5, &.{x.register}) });
                }
                try s.commit(.{ .web = w, .side = x.side, .registers = try s.a.dupe(u5, &.{x.register}) });
            }

            const Theft = struct { net: i64, register: u5, side: []const u16, victims: [most_victims]Id, count: usize };

            fn theft(s: *Search, w: Id, life: *const Life, k: u16, gain: i64, least: i64) !?Theft {
                const p = &s.plan.placing;
                const spans = try s.spansOf(w, life, k);
                const costs = p.prices(w, spans);
                const moved = s.moves(w, k);
                var best: ?Theft = null;
                for ([_][]const u5{ p.pool, p.kept }) |pool| {
                    for (pool) |r| {
                        const bound = if (best) |b| b.net else least;
                        var x: Theft = .{
                            .net = gain - costs[r] - moved[r],
                            .register = r,
                            .side = &.{},
                            .victims = undefined,
                            .count = 0,
                        };
                        if (x.net <= bound) continue;
                        const stolen = try s.a.alloc(u64, spans.len);
                        for (spans, stolen) |span, *left| {
                            left.* = span.bits & p.taken[@as(usize, r) * p.chunks + span.chunk];
                        }
                        for (p.where, 0..) |loc, v| {
                            if (loc.tag != .reg or loc.val != r or p.webs.of[v] != v) continue;
                            const theirs = p.webs.web[v].spans;
                            if (!alive_.meet(theirs, spans)) continue;
                            if (s.of[v] != NONE or x.count == most_victims or !s.words(@intCast(v))) break;
                            x.net -= try s.loss(@intCast(v), k, r);
                            if (x.net <= bound) break;
                            x.victims[x.count] = @intCast(v);
                            x.count += 1;
                            var at: usize = 0;
                            for (spans, stolen) |span, *left| {
                                while (at < theirs.len and theirs[at].chunk < span.chunk) at += 1;
                                if (at < theirs.len and theirs[at].chunk == span.chunk) left.* &= ~theirs[at].bits;
                            }
                        } else {
                            // What is still there is a piece of a web that was cut, or lies where this one only stores.
                            for (stolen) |left| {
                                if (left != 0) break;
                            } else best = x;
                        }
                    }
                }
                if (best) |*b| {
                    const side = try s.a.alloc(u16, s.side.len);
                    for (side, s.side) |*to, from| to.* = @intFromBool(from == k);
                    b.side = side;
                    for (b.victims[0..b.count]) |v| {
                        if (s.outside(v, spans, k)) return null;
                    }
                }
                return best;
            }

            /// Whether `v` lives at some moment of `spans` that is not in the blocks of side `k`.
            fn outside(s: *const Search, v: Id, spans: []const Span, k: u16) bool {
                const home = s.plan.alive.home;
                for (spans) |span| {
                    var bits = span.bits;
                    while (bits != 0) : (bits &= bits - 1) {
                        const i = 32 * @as(usize, span.chunk) + @ctz(bits) / 2;
                        if (s.side[home[@min(i, home.len - 1)]] == k) continue;
                        if (alive_.holds(s.plan.placing.webs.web[v].spans, 64 * span.chunk + @ctz(bits))) return true;
                    }
                }
                return false;
            }

            /// What it costs `v` to be in memory in the blocks of side `k`, and not in register `r`.
            fn loss(s: *Search, v: Id, k: u16, r: u5) !i64 {
                const life = try s.lifeOf(v);
                var sum: u64 = 0;
                for (life.blocks, life.inside) |b, cost| {
                    if (s.side[b] == k) sum += cost;
                }
                for (life.edges) |e| {
                    const from = s.side[e.from] == k;
                    const to = s.side[e.to] == k;
                    if (to and !from and s.side[e.home] != k or from and !to) sum += e.often;
                }
                const p = &s.plan.placing;
                var saves: i64 = 0;
                if (mem.findScalar(u5, p.pool, r) != null) {
                    var calls = p.crossed(v);
                    while (calls.next()) |c| {
                        if (c.lost >> @intCast(r) & 1 != 0 and s.side[s.plan.alive.home[c.at]] == k) {
                            saves += 2 * @as(i64, c.often);
                        }
                    }
                }
                return @as(i64, @intCast(sum)) - s.moves(v, k)[r] - saves;
            }
        };

        /// One new function. A value is named by its number in the old one, a new value by the numbers behind those.
        const Edit = struct {
            s: *const Search,
            /// Of each value that is cut, its line in `names`.
            row: []u32,
            /// What a value is called where a block begins, a line of all blocks for each value.
            names: ArrayList(Id) = .empty,
            fresh: ArrayList(Fresh) = .empty,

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

            fn make(e: *Edit) !Parted {
                @memset(e.row, NONE);
                for (e.s.cuts.items, 0..) |cut, k| {
                    for (e.s.webOf(cut.web)) |v| {
                        if (e.s.plan.alive.of(v).len != 0) try e.name(@intCast(k), v);
                    }
                }
                return e.build();
            }

            fn atEnd(e: *const Edit, v: Id, b: u32) Id {
                const row = e.row[v];
                if (row == NONE or e.s.plan.alive.home[v] == b) return v;
                const name_ = e.names.items[row * e.s.f.blocks.items.len + b];
                return if (name_ == NONE) v else name_;
            }

            /// A block has a name of its own where the side changes on some way into it, or where the ways bring
            /// different ones.
            fn name(e: *Edit, cut: u32, v: Id) !void {
                const f = e.s.f;
                const n = f.blocks.items.len;
                const alive = e.s.plan.alive;
                const home = alive.home[v];
                const kept = e.sideOf(cut, home) == 0;
                e.row[v] = @intCast(e.names.items.len / n);
                const line = try e.names.addManyAsSlice(e.s.a, n);
                @memset(line, NONE);
                var changed = true;
                while (changed) {
                    changed = false;
                    for (line, 0..) |*here, i| {
                        const b: u32 = @intCast(i);
                        if (b == home) continue;
                        const own = here.* != NONE and
                            here.* >= f.insts.len and
                            e.fresh.items[here.* - f.insts.len].block == b;
                        if (own) continue;
                        if (!alive_.holds(alive.of(v), alive_.reads(f.blocks.items[b].inst_start))) continue;
                        const side = e.sideOf(cut, b);
                        const several = NONE - 1;
                        // The slot of a value that was made in memory holds it for good.
                        const old = kept and side == 0;
                        var brought = if (old) v else NONE;
                        if (!old) {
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

            fn build(e: *Edit) !Parted {
                const a = e.s.a;
                const f = e.s.f;
                const n = f.insts.len;
                const out = try a.create(Function);
                out.* = f.emptyBody();
                try out.blocks.appendSlice(a, f.blocks.items);
                try out.block_preds.appendSlice(a, f.block_preds.items);
                try out.phi_incomings.appendSlice(a, f.phi_incomings.items);
                try out.call_args.appendSlice(a, f.call_args.items);
                try out.insts.ensureTotalCapacity(a, n + e.fresh.items.len);
                const map = try a.alloc(Id, n + e.fresh.items.len);
                const given = try a.alloc(Given, map.len);
                const by_block = try a.alloc(u32, e.fresh.items.len);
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
                                out.insts.appendAssumeCapacity(try e.enters(out, x, joins));
                            }
                        }
                        map[i] = @intCast(out.insts.len);
                        given[out.insts.len] = e.givenTo(@intCast(i));
                        out.insts.appendAssumeCapacity(try e.renamed(out, @intCast(i), @intCast(b)));
                    }
                    to.inst_end = @intCast(out.insts.len);
                }
                std.debug.assert(next == by_block.len and out.insts.len == map.len);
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

            fn enters(e: *const Edit, out: *Function, x: Fresh, joins: bool) !ssa.Inst {
                const ty = e.s.f.insts.items(.ty)[x.value];
                const from = e.s.f.predsOf(x.block);
                if (!joins) return .{ .op = .copy, .ty = ty, .lhs = e.atEnd(x.value, from[0]) };
                const start: u32 = @intCast(out.phi_incomings.items.len);
                for (from) |p| try out.phi_incomings.append(e.s.a, .{ .block = p, .value = e.atEnd(x.value, p) });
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
    var arena = std.heap.ArenaAllocator.init(t.allocator);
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
    var arena = std.heap.ArenaAllocator.init(t.allocator);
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

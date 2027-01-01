//! What each test of a program can reach: the content of every function, constant and static, whatever its number or
//! its address, and whether any of it asks something that is not in the program. Two equal keys mean that a test does
//! the same again, as long as `outside` is null and the file answers in `passed.zig` still hold.
//!
//! It goes by what code could do, never by what a run did, so what nobody here knows counts as outside. Three things
//! are left out, because no test that passes can tell: the runtime's own part of a panic and of captured output
//! (`hidden`, whose arguments still count), what the unwinder does, and where a panic says that it is
//! (`Kind.location`), as long as the test does not read that itself. An address as a number is not seen: a test that
//! depends on one is not repeatable.
const std = @import("std");
const ids = @import("../ids.zig");
const ssa = @import("../../ir/ssa/mod.zig");
const digest = ssa.digest;
const names = @import("../names/crate.zig");
const show = @import("../types/show.zig");
const items_mod = @import("../items/mod.zig");
const CrateDatabase = items_mod.CrateDatabase;
const Worker = CrateDatabase.Worker;
const Team = @import("../../fast/team.zig").Team;
const WorkerCtx = @import("../../fast/work_pool.zig").WorkerCtx;
const general = @import("../../fast/general.zig").general;
const Blake3 = std.crypto.hash.Blake3;
const Def = ids.Def;
const A = std.mem.Allocator;
const S = []const u8;
const ArrayList = std.ArrayList;
const fmt = std.fmt;
const math = std.math;
const mem = std.mem;
const AutoHashMapUnmanaged = std.AutoHashMapUnmanaged;
const assert = std.debug.assert;
const meta = std.meta;
const sort = std.sort;

pub const Key = [16]u8;
/// `outside`: why it has to run every time. Tests of one `group` share memory that one of them can write to, so each
/// may depend on what the others did: all of them pass together, or nobody knows. The key has those of the others. `unread`:
/// it was not walked, because it was not to run. Nothing here says anything about it, and the others are described as
/// they are in a run without it.
pub const Test = struct {
    path: S,
    key: Key,
    outside: ?S,
    fixed: bool = false,
    group: ?u32 = null,
    streams: bool = false,
    unread: bool = false,
};

/// Why a test that the build did not ask about has to run.
const not_read = "nobody has looked at what it uses";

pub const Span = @import("../code/constants.zig").Span;

const Role = @import("../effect.zig").Footprint;
const effects = @import("../items/effects.zig");

/// System symbols have no declaration here. Only the first row is
/// independent of outside state on a given version of the system.
const System = struct { outside: ?S = null, sets: bool = false };
const system = std.StaticStringMap(System).initComptime(blk: {
    const Row = struct { names: S, outside: ?S = null, sets: bool = false };
    const rows = [_]Row{
        .{
            .names = "malloc calloc realloc reallocf free posix_memalign aligned_alloc memcpy memmove memset memcmp bcmp memchr memrchr strlen abort " ++
                "strerror_r __xpg_strerror_r __error __errno_location " ++
                "_tlv_atexit __cxa_thread_atexit_impl _Unwind_RaiseException _Unwind_Resume _Unwind_DeleteException " ++
                "acos asin atan atan2 cbrt ceil copysign cos cosh erf erfc exp exp2 expm1 fabs fdim floor fma fmax fmin fmod hypot ldexp log log10 log1p log2 pow rint round sin sinh sqrt tan tanh tgamma trunc " ++
                "acosf asinf atanf atan2f cbrtf ceilf copysignf cosf coshf erff erfcf expf exp2f expm1f fabsf fdimf floorf fmaf fmaxf fminf fmodf hypotf ldexpf logf log10f log1pf log2f powf rintf roundf sinf sinhf sqrtf tanf tanhf tgammaf truncf",
        },
        .{ .outside = "it asks for the limits of the system", .names = "sysconf" },
        .{
            .outside = "it reads the clock",
            .names = "clock_gettime clock_gettime_nsec_np gettimeofday mach_absolute_time time",
        },
        .{ .outside = "it uses random numbers", .names = "CCRandomGenerateBytes getrandom getentropy arc4random_buf" },
        .{
            .outside = "it uses threads",
            .names = "pthread_create pthread_join dispatch_semaphore_create dispatch_semaphore_wait dispatch_semaphore_signal __ulock_wait __ulock_wake_any __ulock_wake_all os_sync_wait_on_address os_sync_wake_by_address_any pthread_self",
        },
        .{ .outside = "it reads environment variables", .names = "getenv environ _NSGetEnviron" },
        .{ .outside = "it changes the current directory", .names = "chdir fchdir" },
        .{ .outside = "it maps memory", .names = "mmap mmap64" },
        .{
            .outside = "it uses files",
            .names = "open open64 openat stat stat64 fstat fstat64 lstat statx mkdir unlink unlinkat rename opendir readdir_r readdir64 realpath getcwd read write writev close",
        },
        .{ .outside = "it uses the network", .names = "socket connect bind getaddrinfo" },
        .{ .outside = "it starts programs", .names = "fork posix_spawnp posix_spawn execvp" },
        .{ .outside = "it asks who runs it", .names = "getuid geteuid getpwuid_r gethostname" },
        .{ .outside = "it asks where the program is", .names = "_NSGetExecutablePath" },
        .{ .outside = "it changes environment variables", .sets = true, .names = "setenv unsetenv putenv clearenv" },
    };
    @setEvalBranchQuota(50_000);
    var out: []const struct { S, System } = &.{};
    for (rows) |row| {
        var it = mem.tokenizeScalar(u8, row.names, ' ');
        while (it.next()) |w| out = out ++ .{.{ w, System{ .outside = row.outside, .sets = row.sets } }};
    }
    break :blk out;
});

const Edge = struct { to: u32, distance: u32 };
/// `own` has all that it says but for what the edges lead to.
/// Visible edges (`boundary == false`) and trusted-boundary implementation edges (`boundary == true`)
/// are mutually exclusive.
const Node = struct {
    outside: ?S = null,
    edges_ptr: [*]const Edge = undefined,
    own: Key = undefined,
    edges_len: u32 = 0,
    does: Does = .{},
    ready: bool = false,
    boundary: bool = false,
    looks: bool = false,

    comptime {
        assert(@sizeOf(Node) == 48);
    }

    inline fn allEdges(n: *const Node) []const Edge {
        return if (n.edges_len == 0) &.{} else n.edges_ptr[0..n.edges_len];
    }

    inline fn visibleEdges(n: *const Node) []const Edge {
        return if (n.boundary) &.{} else n.allEdges();
    }

    inline fn implEdges(n: *const Node) []const Edge {
        return if (n.boundary) n.allEdges() else &.{};
    }

    fn setEdges(n: *Node, edges: []const Edge) void {
        n.edges_ptr = if (edges.len == 0) undefined else edges.ptr;
        n.edges_len = @intCast(edges.len);
    }
};

const NodeError = error{ OutOfMemory, GapEffectArguments, InvalidSymbol };

/// Per-worker scratch and memo state so reachable node construction and test walks run lock-free.
const Lane = struct {
    arena: std.heap.ArenaAllocator,
    q: *Worker,
    owned_q: Worker = undefined,
    known: AutoHashMapUnmanaged(Def, Role) = .empty,
    edges: ArrayList(Edge) = .empty,
    seen: []u32 = &.{},
    number: []u32 = &.{},
    round: u32 = 0,
    order: ArrayList(u32) = .empty,
    from: ArrayList(u32) = .empty,
    implementations: ArrayList(u32) = .empty,
    shared_scratch: ArrayList(u32) = .empty,
    err: ?NodeError = null,
    err_order: usize = math.maxInt(usize),

    fn initBorrowed(lane: *Lane, q: *Worker) void {
        lane.* = .{
            .arena = .init(general),
            .q = q,
        };
    }

    fn initWorker(lane: *Lane, db: *CrateDatabase, db_lane: u32) void {
        lane.* = .{
            .arena = .init(general),
            .q = undefined,
        };
        lane.owned_q = db.worker(lane.arena.allocator(), db_lane);
        lane.q = &lane.owned_q;
    }

    fn ensureWalkScratch(lane: *Lane, total: usize) error{OutOfMemory}!u32 {
        if (lane.seen.len == 0) {
            lane.seen = try general.alloc(u32, total);
            errdefer {
                general.free(lane.seen);
                lane.seen = &.{};
            }
            @memset(lane.seen, 0);
            lane.number = try general.alloc(u32, total);
        }
        assert(lane.seen.len == total);
        assert(lane.round < math.maxInt(u32));
        lane.round += 1;
        return lane.round;
    }

    fn freeWalkScratch(lane: *Lane) void {
        if (lane.seen.len != 0) {
            general.free(lane.seen);
            general.free(lane.number);
            lane.seen = &.{};
            lane.number = &.{};
        }
        lane.order.deinit(general);
        lane.order = .empty;
        lane.from.deinit(general);
        lane.from = .empty;
        lane.implementations.deinit(general);
        lane.implementations = .empty;
        lane.shared_scratch.deinit(general);
        lane.shared_scratch = .empty;
    }

    fn deinit(lane: *Lane) void {
        lane.freeWalkScratch();
        lane.edges.deinit(general);
        lane.arena.deinit();
    }

    fn keepEdges(lane: *Lane) error{OutOfMemory}![]const Edge {
        if (lane.edges.items.len == 0) return &.{};
        return lane.arena.allocator().dupe(Edge, lane.edges.items);
    }
};

const WalkResult = struct {
    key: Key = @splat(0),
    why: ?S = null,
    does: Does = .{},
    shared_nodes: []const u32 = &.{},
    err: ?NodeError = null,
};
/// What one test does to others without memory that they share by name.
const Does = packed struct(u8) {
    /// It says what a panic does.
    hooks: bool = false,
    /// It changes the environment.
    sets: bool = false,
    /// It asks for a backtrace, which `passed.zig` allows only where the environment turns it off.
    traces: bool = false,
    native_process: bool = false,
    inode: bool = false,
    metadata: bool = false,
    streams: bool = false,
    _: u1 = 0,

    fn refusal(x: Does) ?S {
        if (x.native_process) return "it can observe a native identifier or the timing of a child";
        if (x.inode) return "it reads an inode number";
        if (x.metadata) return "it reads platform-specific file metadata";
        return null;
    }

    fn add(x: *Does, y: Does) void {
        x.* = @bitCast(@as(u8, @bitCast(x.*)) | @as(u8, @bitCast(y)));
    }
};

const Graph = struct {
    /// Minimum frontier size to fan out across worker lanes (matches `Team.batch`).
    const parallel_min: usize = 17;

    a: A,
    m: *const ssa.Module,
    owners: []const Def,
    /// By place (`rodata` before `global`). Those of threads are not here but in `threads`.
    spans: []const Span,
    global_span_start: usize,
    threads: []const Span,
    tables: []const ssa.VtableEntry,
    /// Functions, spans, threads, imports.
    nodes: []Node,
    lanes: []Lane,
    team: Team,
    pending: ArrayList(u32) = .empty,
    from: ArrayList(u32) = .empty,
    implementations: ArrayList(u32) = .empty,
    schedules: bool = false,
    child: bool = false,
    darwin: bool = false,

    fn deinitScratch(g: *Graph) void {
        g.pending.deinit(general);
        g.from.deinit(general);
        g.implementations.deinit(general);
    }

    fn functions(g: *const Graph) u32 {
        return @intCast(g.m.functions.items.len);
    }

    // Only modules supply defaults. A nested function does not inherit a
    // promise made about its enclosing function.
    fn role(g: *const Graph, lane: *Lane, d: Def) error{ OutOfMemory, GapEffectArguments }!Role {
        if (d == Def.none or d.isMade()) return .ordinary;
        if (lane.known.get(d)) |r| return r;
        const result = try effects.footprint(lane.q, d) orelse inherited: {
            var parent = lane.q.parent(d);
            while (parent) |p| : (parent = lane.q.parent(p)) {
                if (lane.q.kind(p) != .module) continue;
                break :inherited try g.role(lane, p);
            }
            break :inherited .ordinary;
        };
        try lane.known.put(lane.arena.allocator(), d, result);
        return result;
    }

    fn span(g: *const Graph, global: bool, at: u32) ?Edge {
        const base = if (global) g.global_span_start else 0;
        const slice = if (global) g.spans[g.global_span_start..] else g.spans[0..g.global_span_start];
        const n = sort.partitionPoint(Span, slice, at, struct {
            fn before(target: u32, s: Span) bool {
                return s.at <= target;
            }
        }.before);
        if (n == 0) return null;
        const idx = base + n - 1;
        const s = g.spans[idx];
        assert(s.global == global);
        // One past the end is still an address of it.
        if (at - s.at > s.len) return null;
        return .{ .to = g.functions() + @as(u32, @intCast(idx)), .distance = at - s.at };
    }

    fn import(g: *const Graph, sym: u32) Edge {
        return .{ .to = @intCast(g.functions() + g.spans.len + g.threads.len + sym), .distance = 0 };
    }

    fn makeNode(g: *const Graph, lane: *Lane, i: u32) NodeError!Node {
        const n = g.functions();
        const made = if (i < n)
            try g.function(lane, i)
        else blk: {
            const s = i - n;
            if (s < g.spans.len) break :blk try g.data(lane, g.spans[s]);
            const t = s - g.spans.len;
            if (t < g.threads.len) break :blk try g.data(lane, g.threads[t]);
            break :blk try g.imported(lane, @intCast(t - g.threads.len));
        };
        assert(made.ready);
        return made;
    }

    /// When `strict` is false (speculative prebuild behind boundaries or locations),
    /// any node build failure (including `OutOfMemory`) leaves the node unready so
    /// the test walk reproduces it only if a passing test actually visits the node.
    fn buildPending(g: *Graph, comptime strict: bool) if (strict) NodeError!void else void {
        const items = g.pending.items;
        if (items.len == 0) return;
        if (items.len < parallel_min or g.lanes.len <= 1) {
            const lane = &g.lanes[0];
            for (items) |idx| {
                assert(!g.nodes[idx].ready);
                g.nodes[idx] = g.makeNode(lane, idx) catch |err| {
                    if (strict) return err;
                    continue;
                };
            }
            return;
        }
        if (strict) {
            for (g.lanes) |*lane| {
                lane.err = null;
                lane.err_order = math.maxInt(usize);
            }
        }
        const Ctx = struct { g: *Graph, items: []const u32 };
        var ctx: Ctx = .{ .g = g, .items = items };
        g.team.each(items.len, &ctx, struct {
            fn run(c: *Ctx, lane_id: usize, pos: usize) void {
                assert(lane_id < c.g.lanes.len);
                const lane = &c.g.lanes[lane_id];
                const idx = c.items[pos];
                assert(!c.g.nodes[idx].ready);
                c.g.nodes[idx] = c.g.makeNode(lane, idx) catch |err| {
                    if (strict and pos < lane.err_order) {
                        lane.err = err;
                        lane.err_order = pos;
                    }
                    return;
                };
            }
        }.run);
        if (strict) {
            var first_err: ?NodeError = null;
            var first_order: usize = math.maxInt(usize);
            for (g.lanes) |lane| {
                if (lane.err) |err| {
                    if (lane.err_order < first_order) {
                        first_order = lane.err_order;
                        first_err = err;
                    }
                }
            }
            if (first_err) |err| return err;
        }
    }

    /// `slice` must contain unique node indices (as guaranteed by BFS discovery lists).
    fn buildRange(
        g: *Graph,
        slice: []const u32,
        skip_location: bool,
        comptime strict: bool,
    ) if (strict) NodeError!void else void {
        g.pending.clearRetainingCapacity();
        for (slice) |at| {
            if (g.nodes[at].ready) continue;
            if (skip_location and g.kindOf(at) == .location) continue;
            g.pending.append(general, at) catch {
                if (strict) return error.OutOfMemory;
                break;
            };
        }
        return g.buildPending(strict);
    }

    /// Prebuilds every node reachable from the active test roots in wave-parallel passes
    /// so per-test walks can run concurrently against an immutable `g.nodes` array.
    /// Phase 1A (visible graph) is strict; Phases 1B/1C (boundary implementations and
    /// locations) are speculative and stop cleanly on any error so outside-refused tests
    /// cannot fail on unused subgraphs.
    fn prebuildReachable(g: *Graph, roots: []const u32, seen: []u32) NodeError!void {
        var visible_order: ArrayList(u32) = .empty;
        defer visible_order.deinit(general);
        var impl_order: ArrayList(u32) = .empty;
        defer impl_order.deinit(general);
        for (roots) |root| {
            if (seen[root] != 1) {
                seen[root] = 1;
                try visible_order.append(general, root);
            }
        }
        var any_looks = false;
        var impl_oom = false;
        var i: usize = 0;
        var built_end: usize = 0;
        while (i < visible_order.items.len) : (i += 1) {
            if (i == built_end) {
                try g.buildRange(visible_order.items[built_end..], true, true);
                built_end = visible_order.items.len;
            }
            const at = visible_order.items[i];
            if (g.kindOf(at) == .location) continue;
            const n = &g.nodes[at];
            assert(n.ready);
            if (n.implEdges().len != 0 and !impl_oom) {
                impl_order.append(general, at) catch {
                    impl_oom = true;
                };
            }
            any_looks = any_looks or n.looks;
            for (n.visibleEdges()) |e| {
                if (seen[e.to] != 1) {
                    seen[e.to] = 1;
                    try visible_order.append(general, e.to);
                }
            }
        }
        for (impl_order.items) |at| seen[at] = 2;
        i = 0;
        built_end = 0;
        impl_loop: while (i < impl_order.items.len) : (i += 1) {
            if (i == built_end) {
                g.buildRange(impl_order.items[built_end..], true, false);
                built_end = impl_order.items.len;
            }
            const at = impl_order.items[i];
            if (g.kindOf(at) == .location) continue;
            const n = &g.nodes[at];
            if (!n.ready) continue;
            for (n.allEdges()) |e| {
                if (seen[e.to] != 2) {
                    seen[e.to] = 2;
                    impl_order.append(general, e.to) catch break :impl_loop;
                }
            }
        }
        if (any_looks) {
            g.pending.clearRetainingCapacity();
            for (visible_order.items) |at| {
                if (g.kindOf(at) == .location and !g.nodes[at].ready) {
                    g.pending.append(general, at) catch break;
                }
            }
            g.buildPending(false);
            g.pending.clearRetainingCapacity();
            var queued: AutoHashMapUnmanaged(u32, void) = .empty;
            defer queued.deinit(general);
            loc_targets: for (visible_order.items) |at| {
                if (g.kindOf(at) == .location and g.nodes[at].ready) {
                    for (g.nodes[at].visibleEdges()) |e| {
                        if (!g.nodes[e.to].ready) {
                            const entry = queued.getOrPut(general, e.to) catch break :loc_targets;
                            if (!entry.found_existing) {
                                g.pending.append(general, e.to) catch break :loc_targets;
                            }
                        }
                    }
                }
            }
            g.buildPending(false);
        }
    }

    fn imported(g: *const Graph, lane: *Lane, sym: u32) NodeError!Node {
        const text = g.m.extern_syms.items[sym];
        var out: Node = .{ .own = keyOf(text), .ready = true };
        const bare = bareName(ssa.Import.parse(text) catch return error.InvalidSymbol);
        if (system.get(bare)) |entry| {
            out.does.sets = entry.sets;
            out.outside = entry.outside;
        } else {
            const display = mem.cutPrefix(u8, bare, "\x01") orelse bare;
            out.outside = try fmt.allocPrint(lane.arena.allocator(), "it calls `{s}` of the system", .{display});
        }
        return out;
    }

    fn data(g: *const Graph, lane: *Lane, s: Span) NodeError!Node {
        const all = if (s.global) g.m.globals.items else g.m.rodata.items;
        // The module leaves out the zeros at the end of a thread's block. `len` counts them.
        const bytes = if (s.kind == .thread)
            all[@min(s.at, all.len)..@min(s.at + s.len, all.len)]
        else
            all[s.at..][0..s.len];
        lane.edges.clearRetainingCapacity();
        var h: Blake3 = .init(.{});
        h.update(@tagName(s.kind));
        digest.add(&h, @as(u64, s.len));
        h.update(bytes);
        var outside: ?S = null;
        if (s.global) {
            const list = g.m.data_pointers.items;
            var i = sort.partitionPoint(ssa.DataPointer, list, s.at, struct {
                fn before(at: u32, p: ssa.DataPointer) bool {
                    return p.at < at;
                }
            }.before);
            while (i < list.len and list[i].at < s.at + s.len) : (i += 1) {
                digest.add(&h, list[i].at - s.at);
                const to: ?Edge = switch (list[i].target) {
                    .rodata => |at| g.span(false, at),
                    .global => |at| g.span(true, at),
                    .function => |f| .{ .to = f, .distance = 0 },
                    .external => |x| to: {
                        digest.add(&h, x.distance);
                        break :to g.import(x.sym);
                    },
                };
                if (to) |e| try lane.edges.append(general, e) else outside = lost;
            }
        } else {
            var i = sort.partitionPoint(ssa.VtableEntry, g.tables, s.at, struct {
                fn before(at: u32, e: ssa.VtableEntry) bool {
                    return e.rodata_offset < at;
                }
            }.before);
            while (i < g.tables.len and g.tables[i].rodata_offset < s.at + s.len) : (i += 1) {
                digest.add(&h, g.tables[i].rodata_offset - s.at);
                try lane.edges.append(general, .{ .to = g.tables[i].callee, .distance = 0 });
            }
        }
        var out: Node = .{ .own = end(&h), .outside = outside, .ready = true };
        out.setEdges(try lane.keepEdges());
        return out;
    }

    const lost = "it uses data that the compiler cannot place";

    // The number must not escape to a store, phi, return or second argument.
    fn onlyUse(f: *const ssa.Function, value: u32, allowed: ?usize) bool {
        for (f.phi_incomings.items) |p| if (p.value == value) return false;
        var found = false;
        for (0..f.insts.len) |i| {
            const x = f.insts.get(i);
            switch (x.op.operands()) {
                .none => {},
                .lhs => if (x.lhs == value) return false,
                .pair, .triple => {
                    if (x.rhs == value or (x.op.operands() == .triple and x.aux == value)) return false;
                    if (x.lhs == value) {
                        if (allowed != i or found) return false;
                        found = true;
                    }
                },
                .arguments, .indirect => {
                    if (x.op == .call_indirect and x.aux == value) {
                        if (allowed != i or found) return false;
                        found = true;
                    }
                    for (f.callArgsOf(i)) |arg| {
                        if (arg == value) {
                            if (allowed != i or found) return false;
                            found = true;
                        }
                    }
                },
            }
        }
        return found == (allowed != null);
    }

    fn constant(f: *const ssa.Function, v: u32) ?u64 {
        const x = f.insts.get(v);
        return if (x.op == .const_u64) x.constVal() else null;
    }

    // Darwin passes a C int sign extended to a machine word.
    fn intSource(f: *const ssa.Function, v: u32) u32 {
        const right = f.insts.get(v);
        if (right.op != .asr or constant(f, right.rhs) != 32) return v;
        const left = f.insts.get(right.lhs);
        if (left.op != .shl or constant(f, left.rhs) != 32) return v;
        return left.lhs;
    }

    fn calleeRole(g: *const Graph, lane: *Lane, id: u32) error{ OutOfMemory, GapEffectArguments }!Role {
        return if (id < g.owners.len) g.role(lane, g.owners[id]) else .ordinary;
    }

    fn importName(g: *const Graph, f: *const ssa.Function, id: u32) !S {
        const x = f.insts.get(id);
        if (x.op != .extern_addr) return "";
        return bareName(try ssa.Import.parse(g.m.extern_syms.items[x.lhs]));
    }

    // File::open already recorded all bytes before it returned. Only accept
    // a direct borrow from File, never a numeric descriptor or user AsRawFd.
    fn mappedFile(
        g: *const Graph,
        lane: *Lane,
        f: *const ssa.Function,
        i: usize,
    ) error{ OutOfMemory, GapEffectArguments }!bool {
        const args = f.physicalArgs(i);
        if (args.len != 6 or constant(f, intSource(f, args[2])) != 1 or constant(f, intSource(f, args[3])) != 2) {
            return false;
        }
        const source = intSource(f, args[4]);
        if (source != args[4]) {
            const shift = f.insts.get(args[4]).lhs;
            if (!onlyUse(f, source, shift) or !onlyUse(f, shift, args[4])) return false;
        }
        const fd = f.insts.get(source);
        if (fd.op != .call or !onlyUse(f, args[4], i)) return false;
        return try g.calleeRole(lane, fd.aux) == .file_fd;
    }

    fn observedImport(g: *const Graph, lane: *Lane, f: *const ssa.Function, symbol: u32) NodeError!bool {
        if (!g.child or !g.darwin) return false;
        const name = g.importName(f, symbol) catch return error.InvalidSymbol;
        const eql = mem.eql;
        if (eql(u8, name, "gethostname") or eql(u8, name, "munmap")) return true;
        if (!eql(u8, name, "mmap") and !eql(u8, name, "sysconf")) return false;
        for (f.insts.items(.op), f.insts.items(.aux), 0..) |op, callee, i| {
            if (op != .call_indirect or callee != symbol) continue;
            if (!onlyUse(f, symbol, i)) return false;
            if (eql(u8, name, "mmap")) return g.mappedFile(lane, f, i);
            const args = f.physicalArgs(i);
            // Darwin page size, configured and online CPUs, hostname limit.
            return args.len == 1 and switch (constant(f, intSource(f, args[0])) orelse return false) {
                29, 57, 58, 72 => true,
                else => false,
            };
        }
        return false;
    }

    fn descriptorCall(g: *const Graph, lane: *Lane, f: *const ssa.Function, i: u32) NodeError!bool {
        if (!g.child or !g.schedules) return false;
        const role_ = try g.calleeRole(lane, f.insts.get(i).aux);
        if (role_ == .release_fd) return onlyUse(f, i, null);
        if (g.darwin and role_ == .file_fd) {
            for (f.insts.items(.op), f.insts.items(.aux), 0..) |op, callee, j| {
                if (op != .call_indirect or
                    !mem.eql(u8, g.importName(f, callee) catch return error.InvalidSymbol, "mmap"))
                {
                    continue;
                }
                if (try g.mappedFile(lane, f, j) and intSource(f, f.physicalArgs(j)[4]) == i) return true;
            }
        }
        if (role_ == .take_fd) {
            const args = f.physicalArgs(i);
            return args.len == 1 and (constant(f, args[0]) orelse return false) <= 2;
        }
        return false;
    }

    fn function(g: *const Graph, lane: *Lane, i: u32) NodeError!Node {
        const f = &g.m.functions.items[i];
        const owner = if (i < g.owners.len) g.owners[i] else Def.none;
        const is = try g.role(lane, owner);
        var out: Node = .{
            .looks = is == .location,
            .does = .{ .hooks = is == .hooks, .sets = is == .sets, .traces = is == .traces },
            .ready = true,
        };
        var boundary = false;
        out.outside = switch (is) {
            .clock => "it reads the clock",
            .environment => "it reads environment variables",
            .files => "it uses files",
            .random => "it uses random numbers",
            .thread => "it reads a native thread identifier",
            .process => "it depends on the host process",
            .file_time => "it reads a file time",
            .native_process, .inode, .other_metadata => world: {
                out.does.native_process = is == .native_process;
                out.does.inode = is == .inode;
                out.does.metadata = is == .other_metadata;
                boundary = true;
                break :world null;
            },
            .child_input, .child_stream => world: {
                out.does.streams = is == .child_stream;
                if (!g.child or !g.schedules) break :world "the harness does not supply this input";
                boundary = true;
                break :world null;
            },
            .file_fd, .take_fd, .release_fd, .descriptor => "it uses a raw file descriptor or custom open flags",
            .world_clock, .world_environment, .world_files, .world_random, .scheduled, .sets, .traces => world: {
                if (is == .scheduled and !g.schedules) break :world "it uses threads";
                boundary = true;
                break :world null;
            },
            .hidden => {
                var path: std.Io.Writer.Allocating = .init(general);
                defer path.deinit();
                show.path(&path.writer, lane.q, owner) catch return error.OutOfMemory;
                var key: Blake3 = .init(.{});
                digest.add(&key, .{ is, path.written() });
                out.own = end(&key);
                return out;
            },
            .ordinary, .location, .instruction, .hooks, .settled, .sentinel, .compares => null,
        };
        if (f.machine) |machine| {
            out.own = keyOf(machine.code);
            out.outside = "it runs assembly or C";
            return out;
        }
        lane.edges.clearRetainingCapacity();
        var h: Blake3 = .init(.{});
        digest.add(&h, is);
        // Hash the function with every module-local number zeroed in place while streaming.
        const at = f.insts.slice();
        var has_reloc_lhs = false;
        var has_reloc_aux = false;
        for (at.items(.op), at.items(.lhs), at.items(.aux), 0..) |op, place, aux, index| {
            const to: ?Edge = switch (op) {
                .call, .fn_ptr => to: {
                    has_reloc_aux = true;
                    if (op == .call and try g.descriptorCall(lane, f, @intCast(index))) {
                        const via = try g.calleeRole(lane, aux);
                        if (via == .take_fd) out.does.streams = true;
                        digest.add(&h, via);
                        continue;
                    }
                    // The library calls its instructions by functions that the compiler makes.
                    if (is == .instruction and op == .call) {
                        if (g.m.functions.items[aux].machine) |machine| {
                            if (machine.refs.len == 0) {
                                digest.add(&h, machine.code);
                                continue;
                            }
                        }
                    }
                    break :to .{ .to = aux, .distance = 0 };
                },
                .str_ptr, .global_addr, .extern_addr, .thread_addr => to: {
                    has_reloc_lhs = true;
                    if (op == .str_ptr) break :to g.span(false, place);
                    if (op == .extern_addr and try g.observedImport(lane, f, @intCast(index))) {
                        digest.add(&h, g.m.extern_syms.items[place]);
                        continue;
                    }
                    if (op == .extern_addr) break :to g.import(place);
                    if (op == .global_addr) break :to g.span(true, place);
                    break :to if (place < g.threads.len)
                        .{ .to = @intCast(g.functions() + g.spans.len + place), .distance = 0 }
                    else
                        null;
                },
                .syscall => {
                    // The same instruction stands for vectors.
                    if (aux == ssa.SMULH or ssa.VectorOp.decode(aux) != null) continue;
                    out.outside = "it calls the system";
                    continue;
                },
                .vector,
                .v128,
                .vfma,
                .encoded,
                .load128,
                .store128,
                .const_u64,
                .param,
                .add,
                .sub,
                .mul,
                .udiv,
                .sdiv,
                .urem,
                .bit_and,
                .bit_or,
                .bit_xor,
                .shl,
                .lsr,
                .asr,
                .ror,
                .ror32,
                .cmp_eq,
                .cmp_ne,
                .cmp_lt,
                .cmp_le,
                .cmp_ult,
                .cmp_ule,
                .select,
                .stack_alloc,
                .load8,
                .load32,
                .load64,
                .store8,
                .store32,
                .store64,
                .gep,
                .block,
                .jump,
                .branch,
                .phi,
                .ret,
                .memchr,
                .peek128,
                .sfi_load8,
                .sfi_store8,
                .sfi_load64,
                .sfi_store64,
                .copy,
                .nop,
                .umulh,
                .smulh,
                .adds_c,
                .subs_b,
                .call_indirect,
                .fadd,
                .fsub,
                .fmul,
                .fdiv,
                .fcmp_eq,
                .fcmp_ne,
                .fcmp_lt,
                .fcmp_le,
                .fneg,
                .fsqrt,
                .u64_to_f64,
                .i64_to_f64,
                .f64_to_u64,
                .f64_to_i64,
                .atomic_load,
                .atomic_store,
                .atomic_rmw_add,
                .atomic_rmw_sub,
                .atomic_rmw_xchg,
                .atomic_rmw_and,
                .atomic_rmw_or,
                .atomic_rmw_xor,
                .atomic_cas,
                .atomic_fence,
                .load16,
                .store16,
                .float_resize,
                .reinterpret,
                .argument_area,
                .trap,
                .unwind,
                .caught,
                => continue,
            };
            // An address comparison alone does not share the sentinel's contents.
            if (to) |e| {
                if (op == .global_addr and
                    is == .compares and
                    try g.role(lane, g.spans[e.to - g.functions()].def) == .sentinel)
                {
                    continue;
                }
            }
            if (to) |e| {
                try lane.edges.append(general, e);
            } else {
                out.outside = try fmt.allocPrint(
                    lane.arena.allocator(),
                    "`{s}` uses data that the compiler cannot place ({t} at {d})",
                    .{
                        if (owner == Def.none or owner.isMade()) "made code" else lane.q.text(lane.q.name(owner)),
                        op,
                        place,
                    },
                );
            }
        }
        hashBareFunction(&h, f, has_reloc_lhs, has_reloc_aux);
        out.own = end(&h);
        out.setEdges(try lane.keepEdges());
        out.boundary = boundary;
        if (boundary) out.outside = null;
        return out;
    }

    /// Numbers what `root` reaches in the order in which it is found, which no edit elsewhere changes.
    /// Keep the shortest path to each distinct reason, in discovery order.
    fn walk(
        g: *Graph,
        root: u32,
        path: S,
        how: S,
        seen: []u32,
        round: u32,
        number: []u32,
        order: *ArrayList(u32),
    ) NodeError!struct { Key, ?S } {
        order.clearRetainingCapacity();
        g.from.clearRetainingCapacity();
        g.implementations.clearRetainingCapacity();
        var h: Blake3 = .init(.{});
        digest.add(&h, path); // Seed of the test world.
        digest.add(&h, how);
        try order.append(general, root);
        seen[root] = round;
        number[root] = 0;
        // By number, who led to it.
        try g.from.append(general, root);
        var reasons: std.StringArrayHashMapUnmanaged(S) = .empty;
        defer reasons.deinit(g.a);
        var looks = false;
        var i: usize = 0;
        var built_end: usize = 0;
        while (i < order.items.len) : (i += 1) {
            if (i == built_end) {
                try g.buildRange(order.items[built_end..], true, true);
                built_end = order.items.len;
            }
            const at = order.items[i];
            if (g.kindOf(at) == .location) {
                h.update("location");
                continue;
            }
            const n = &g.nodes[at];
            assert(n.ready);
            const refusal = n.outside orelse if (g.child) n.does.refusal() else null;
            if (refusal) |why| {
                const entry = try reasons.getOrPut(g.a, why);
                if (!entry.found_existing) {
                    entry.value_ptr.* = try g.through(&g.lanes[0], g.a, why, at, g.from.items, number);
                }
            }
            if (n.implEdges().len != 0) try g.implementations.append(general, at);
            looks = looks or n.looks;
            h.update(&n.own);
            for (n.visibleEdges()) |e| {
                if (seen[e.to] != round) {
                    seen[e.to] = round;
                    number[e.to] = @intCast(order.items.len);
                    try order.append(general, e.to);
                    try g.from.append(general, at);
                }
                const edge_pair: [2]u32 = .{ number[e.to], e.distance };
                h.update(mem.asBytes(&edge_pair));
            }
        }
        if (reasons.count() != 0) return .{ @splat(0), try mem.join(g.a, "\n  ", reasons.values()) };
        // Finish the visible graph first. A helper reached both directly
        // and behind a boundary must still report its outside effects.
        const visible = order.items.len;
        defer order.items.len = visible;
        i = 0;
        var impl_built_end: usize = 0;
        while (i < g.implementations.items.len) : (i += 1) {
            if (i == impl_built_end) {
                try g.buildRange(g.implementations.items[impl_built_end..], true, true);
                impl_built_end = g.implementations.items.len;
            }
            const at = g.implementations.items[i];
            if (g.kindOf(at) == .location) continue;
            const n = &g.nodes[at];
            assert(n.ready);
            if (number[at] >= visible) h.update(&n.own);
            const edges = n.allEdges();
            if (edges.len == 0) continue;
            digest.add(&h, .{ number[at], edges.len });
            for (edges) |e| {
                if (seen[e.to] != round) {
                    seen[e.to] = round;
                    number[e.to] = @intCast(order.items.len);
                    try order.append(general, e.to);
                    try g.implementations.append(general, e.to);
                }
                const edge_pair: [2]u32 = .{ number[e.to], e.distance };
                h.update(mem.asBytes(&edge_pair));
            }
        }
        if (looks) {
            g.pending.clearRetainingCapacity();
            for (order.items[0..visible]) |at| {
                if (g.kindOf(at) == .location and !g.nodes[at].ready) try g.pending.append(general, at);
            }
            try g.buildPending(true);
            g.pending.clearRetainingCapacity();
            var queued_targets: AutoHashMapUnmanaged(u32, void) = .empty;
            defer queued_targets.deinit(general);
            for (order.items[0..visible]) |at| {
                if (g.kindOf(at) == .location) {
                    for (g.nodes[at].visibleEdges()) |e| {
                        if (!g.nodes[e.to].ready and !(try queued_targets.getOrPut(general, e.to)).found_existing) {
                            try g.pending.append(general, e.to);
                        }
                    }
                }
            }
            try g.buildPending(true);
            for (order.items[0..visible]) |at| {
                if (g.kindOf(at) == .location) {
                    const n = &g.nodes[at];
                    assert(n.ready);
                    h.update(&n.own);
                    // The name of the file.
                    for (n.visibleEdges()) |e| {
                        assert(g.nodes[e.to].ready);
                        h.update(&g.nodes[e.to].own);
                    }
                }
            }
        }
        return .{ end(&h), null };
    }

    /// Walks one test concurrently against `g.nodes` after `prebuildReachable`.
    /// Never mutates `g.nodes`; if speculative prebuild skipped an erroring node,
    /// `makeNode` reproduces the exact error on the local lane.
    fn walkTestReadOnly(
        g: *const Graph,
        lane: *Lane,
        root: u32,
        path: S,
        how: S,
        ignored: bool,
    ) NodeError!WalkResult {
        const round = try lane.ensureWalkScratch(g.nodes.len);
        const seen = lane.seen;
        const number = lane.number;
        const order = &lane.order;
        const from = &lane.from;
        const implementations = &lane.implementations;
        order.clearRetainingCapacity();
        from.clearRetainingCapacity();
        implementations.clearRetainingCapacity();
        var h: Blake3 = .init(.{});
        digest.add(&h, path);
        digest.add(&h, how);
        try order.append(general, root);
        seen[root] = round;
        number[root] = 0;
        try from.append(general, root);
        var reasons: std.StringArrayHashMapUnmanaged(S) = .empty;
        defer reasons.deinit(general);
        const lane_a = lane.arena.allocator();
        var looks = false;
        var i: usize = 0;
        while (i < order.items.len) : (i += 1) {
            const at = order.items[i];
            if (g.kindOf(at) == .location) {
                h.update("location");
                continue;
            }
            const n = &g.nodes[at];
            assert(n.ready);
            const refusal = n.outside orelse if (g.child) n.does.refusal() else null;
            if (refusal) |why| {
                const entry = try reasons.getOrPut(general, why);
                if (!entry.found_existing) entry.value_ptr.* = try g.through(lane, lane_a, why, at, from.items, number);
            }
            if (n.implEdges().len != 0) try implementations.append(general, at);
            looks = looks or n.looks;
            h.update(&n.own);
            for (n.visibleEdges()) |e| {
                if (seen[e.to] != round) {
                    seen[e.to] = round;
                    number[e.to] = @intCast(order.items.len);
                    try order.append(general, e.to);
                    try from.append(general, at);
                }
                const edge_pair: [2]u32 = .{ number[e.to], e.distance };
                h.update(mem.asBytes(&edge_pair));
            }
        }
        const visible = order.items.len;
        var effect: Does = .{};
        var shared_nodes: []const u32 = &.{};
        if (!ignored) {
            lane.shared_scratch.clearRetainingCapacity();
            for (order.items[0..visible]) |node_index| {
                const n = &g.nodes[node_index];
                if (n.ready) effect.add(n.does);
                if (g.kindOf(node_index) == .shared and
                    try g.role(lane, g.spans[node_index - g.functions()].def) != .settled)
                {
                    try lane.shared_scratch.append(general, node_index);
                }
            }
            if (lane.shared_scratch.items.len != 0) {
                shared_nodes = try lane_a.dupe(u32, lane.shared_scratch.items);
            }
        }
        if (reasons.count() != 0) {
            return .{
                .key = @splat(0),
                .why = try mem.join(lane_a, "\n  ", reasons.values()),
                .does = effect,
                .shared_nodes = shared_nodes,
            };
        }
        i = 0;
        while (i < implementations.items.len) : (i += 1) {
            const at = implementations.items[i];
            if (g.kindOf(at) == .location) continue;
            var fallback: Node = undefined;
            const n: *const Node = if (g.nodes[at].ready) &g.nodes[at] else blk: {
                fallback = try g.makeNode(lane, at);
                break :blk &fallback;
            };
            if (number[at] >= visible) h.update(&n.own);
            const edges = n.allEdges();
            if (edges.len == 0) continue;
            digest.add(&h, .{ number[at], edges.len });
            for (edges) |e| {
                if (seen[e.to] != round) {
                    seen[e.to] = round;
                    number[e.to] = @intCast(order.items.len);
                    try order.append(general, e.to);
                    try implementations.append(general, e.to);
                }
                const edge_pair: [2]u32 = .{ number[e.to], e.distance };
                h.update(mem.asBytes(&edge_pair));
            }
        }
        if (looks) {
            for (order.items[0..visible]) |at| {
                if (g.kindOf(at) == .location) {
                    var loc_fallback: Node = undefined;
                    const n: *const Node = if (g.nodes[at].ready) &g.nodes[at] else blk: {
                        loc_fallback = try g.makeNode(lane, at);
                        break :blk &loc_fallback;
                    };
                    h.update(&n.own);
                    // The name of the file.
                    for (n.visibleEdges()) |e| {
                        var target_fallback: Node = undefined;
                        const target: *const Node = if (g.nodes[e.to].ready) &g.nodes[e.to] else blk: {
                            target_fallback = try g.makeNode(lane, e.to);
                            break :blk &target_fallback;
                        };
                        h.update(&target.own);
                    }
                }
            }
        }
        return .{ .key = end(&h), .why = null, .does = effect, .shared_nodes = shared_nodes };
    }

    /// `why`, with the functions that lead from the test to it, the last of them first.
    fn through(g: *const Graph, lane: *Lane, out_a: A, why: S, last: u32, from: []const u32, number: []const u32) !S {
        const q = lane.q;
        var out: std.Io.Writer.Allocating = .init(out_a);
        const w = &out.writer;
        w.writeAll(why) catch return error.OutOfMemory;
        var at = last;
        var n: usize = 0;
        while (number[at] != 0) : (at = from[number[at]]) {
            if (at >= g.owners.len or
                g.owners[at] == Def.none or
                g.owners[at].isMade() or
                q.text(q.name(g.owners[at])).len == 0)
            {
                continue;
            }
            if (n == 12) {
                w.writeAll(" < ..") catch return error.OutOfMemory;
                break;
            }
            w.writeAll(if (n == 0) ": " else " < ") catch return error.OutOfMemory;
            show.path(w, q, g.owners[at]) catch return error.OutOfMemory;
            n += 1;
        }
        return out.written();
    }

    /// Goes on where `walk` stopped, and only finds.
    fn rest(g: *Graph, seen: []u32, round: u32, order: *ArrayList(u32)) NodeError!void {
        var i: usize = 0;
        var built_end: usize = 0;
        while (i < order.items.len) : (i += 1) {
            if (i == built_end) {
                try g.buildRange(order.items[built_end..], false, true);
                built_end = order.items.len;
            }
            const n = &g.nodes[order.items[i]];
            assert(n.ready);
            for (n.visibleEdges()) |e| {
                if (seen[e.to] != round) {
                    seen[e.to] = round;
                    try order.append(general, e.to);
                }
            }
        }
    }

    fn kindOf(g: *const Graph, at: u32) Span.Kind {
        const n = g.functions();
        return if (at < n or at - n >= g.spans.len) .data else g.spans[at - n].kind;
    }
};

/// Hashes `f` bit-identically to `digest.add(h, bare)` where `bare.name == ""` and
/// module-local `lhs`/`aux` operands are zeroed, without cloning `f.insts`.
fn hashBareFunction(h: *Blake3, f: *const ssa.Function, has_reloc_lhs: bool, has_reloc_aux: bool) void {
    inline for (comptime meta.fieldNames(ssa.Function)) |field_name| {
        if (comptime mem.eql(u8, field_name, "name")) {
            digest.add(h, @as(S, ""));
        } else if (comptime mem.eql(u8, field_name, "insts")) {
            hashBareInsts(h, f.insts, has_reloc_lhs, has_reloc_aux);
        } else {
            digest.add(h, @field(f, field_name));
        }
    }
}

fn hashBareInsts(
    h: *Blake3,
    insts: @FieldType(ssa.Function, "insts"),
    has_reloc_lhs: bool,
    has_reloc_aux: bool,
) void {
    const columns = insts.slice();
    digest.add(h, insts.len);
    const zero: u32 = 0;
    const zero_bytes = mem.asBytes(&zero);
    inline for (comptime std.enums.values(meta.FieldEnum(ssa.Inst))) |field| {
        const T = @FieldType(ssa.Inst, @tagName(field));
        const col: []const T = columns.items(field);
        if (comptime field == .lhs) {
            if (has_reloc_lhs) {
                comptime assert(T == u32);
                comptime assert(meta.hasUniqueRepresentation(u32));
                digest.add(h, col.len);
                var start: usize = 0;
                for (columns.items(.op), 0..) |op, idx| {
                    if (op != .str_ptr and op != .global_addr and op != .extern_addr and op != .thread_addr) continue;
                    if (idx > start) h.update(mem.sliceAsBytes(col[start..idx]));
                    h.update(zero_bytes);
                    start = idx + 1;
                }
                if (start < col.len) h.update(mem.sliceAsBytes(col[start..]));
            } else {
                digest.add(h, col);
            }
        } else if (comptime field == .aux) {
            if (has_reloc_aux) {
                comptime assert(T == u32);
                comptime assert(meta.hasUniqueRepresentation(u32));
                digest.add(h, col.len);
                var start: usize = 0;
                for (columns.items(.op), 0..) |op, idx| {
                    if (op != .call and op != .fn_ptr) continue;
                    if (idx > start) h.update(mem.sliceAsBytes(col[start..idx]));
                    h.update(zero_bytes);
                    start = idx + 1;
                }
                if (start < col.len) h.update(mem.sliceAsBytes(col[start..]));
            } else {
                digest.add(h, col);
            }
        } else {
            digest.add(h, col);
        }
    }
}

fn bareName(i: ssa.Import) S {
    return i.name[0 .. mem.findScalar(u8, i.name, '$') orelse i.name.len];
}

fn end(h: *Blake3) Key {
    var out: Key = undefined;
    h.final(&out);
    return out;
}

fn keyOf(text: S) Key {
    var h: Blake3 = .init(.{});
    h.update(text);
    return end(&h);
}

fn find(groups: []u32, i: u32) u32 {
    var at = i;
    while (groups[at] != at) {
        groups[at] = groups[groups[at]];
        at = groups[at];
    }
    return at;
}

fn join(groups: []u32, x: u32, y: u32) void {
    groups[find(groups, x)] = find(groups, y);
}

fn recordShared(
    work: A,
    graph: *const Graph,
    lane: *Lane,
    shared: *AutoHashMapUnmanaged(u32, u32),
    groups: []u32,
    through: []S,
    node_index: u32,
    test_index: u32,
) error{OutOfMemory}!void {
    const first = try shared.getOrPut(work, node_index);
    if (first.found_existing) {
        join(groups, first.value_ptr.*, test_index);
        for ([_]u32{ first.value_ptr.*, test_index }) |i| {
            if (through[i].len == 0) {
                const def = graph.spans[node_index - graph.functions()].def;
                through[i] = if (def == Def.none) "memory" else lane.q.text(lane.q.name(def));
            }
        }
    } else first.value_ptr.* = test_index;
}

/// Gives the tests of a group what each has to know of the others.
fn together(a: A, work: A, tests: []Test, groups: []u32, through: []const S) !void {
    var all: std.array_hash_map.Auto(u32, ArrayList(u32)) = .empty;
    for (0..tests.len) |i| {
        const slot = try all.getOrPut(work, find(groups, @intCast(i)));
        if (!slot.found_existing) slot.value_ptr.* = .empty;
        try slot.value_ptr.append(work, @intCast(i));
    }
    for (all.values(), 0..) |list, number| {
        if (list.items.len == 1) continue;
        const outside: ?u32 = for (list.items) |i| {
            if (tests[i].outside != null) break i;
        } else null;
        // The tests are in the order of their names.
        var h: Blake3 = .init(.{});
        for (list.items) |i| {
            digest.add(&h, tests[i].path);
            h.update(&tests[i].key);
        }
        const sum = end(&h);
        for (list.items) |i| {
            const t = &tests[i];
            t.group = @intCast(number);
            if (outside) |o| {
                if (t.outside == null) {
                    t.outside = try fmt.allocPrint(
                        a,
                        "it shares `{s}` with other tests, and one of them, {s}, runs every time",
                        .{ through[i], tests[o].path },
                    );
                }
                continue;
            }
            var own: Blake3 = .init(.{});
            own.update(&t.key);
            own.update(&sum);
            t.key = end(&own);
        }
    }
}

/// By test of `root`, which is built with a harness. `begins`: some code runs before `main`, and what it does is in no
/// test. `spans` and `threads` are those of `Pool.spans`. `runs`: by test, whether it is to run, or null for all. A
/// walk costs what the test reaches, so the others go without.
pub fn of(
    a: A,
    worker: *Worker,
    root: *const names.Crate,
    module: *const ssa.Module,
    owners: []const Def,
    spans: []const Span,
    threads: []const Span,
    begins: bool,
    runs: ?[]const bool,
) ![]const Test {
    return ofWithTeam(a, worker, root, module, owners, spans, threads, begins, runs, .{});
}

/// Same as `of`, fanning out reachable node construction across `team`.
pub fn ofWithTeam(
    a: A,
    worker: *Worker,
    root: *const names.Crate,
    module: *const ssa.Module,
    owners: []const Def,
    spans: []const Span,
    threads: []const Span,
    begins: bool,
    runs: ?[]const bool,
    team: Team,
) ![]const Test {
    var timer = @import("../../accel/platform.zig").Timer.start();
    assert(root.tests.len == root.cases.len);
    if (runs) |r| assert(r.len == root.tests.len);
    var arena = std.heap.ArenaAllocator.init(general);
    defer arena.deinit();
    const work = arena.allocator();
    const placed = try work.dupe(Span, spans);
    mem.sortUnstable(Span, placed, {}, Span.less);
    const global_span_start = sort.partitionPoint(Span, placed, {}, struct {
        fn isRodata(_: void, s: Span) bool {
            return !s.global;
        }
    }.isRodata);
    const tables = try work.dupe(ssa.VtableEntry, module.vtable_entries.items);
    mem.sortUnstable(ssa.VtableEntry, tables, {}, struct {
        fn less(_: void, x: ssa.VtableEntry, y: ssa.VtableEntry) bool {
            return x.rodata_offset < y.rodata_offset;
        }
    }.less);
    const total = module.functions.items.len + placed.len + threads.len + module.extern_syms.items.len;
    const nodes = try work.alloc(Node, total);
    @memset(nodes, .{});
    // Only fan out when the caller is not recording query reads on `worker`.
    const effective_team: Team = if (worker.reads == null) team else .{};
    const lanes = try work.alloc(Lane, effective_team.size());
    if (worker.reads != null) {
        assert(lanes.len == 1);
        lanes[0].initBorrowed(worker);
    } else {
        const memo_lanes = worker.db.memo.waiting.items.len;
        for (lanes, 0..) |*lane, lane_idx| {
            const db_lane: u32 = if (lane_idx < memo_lanes) @intCast(lane_idx) else try worker.db.memo.join();
            lane.initWorker(worker.db, db_lane);
        }
    }
    defer for (lanes) |*lane| lane.deinit();
    var graph: Graph = .{
        .a = work,
        .m = module,
        .owners = owners,
        .spans = placed,
        .global_span_start = global_span_start,
        .threads = threads,
        .tables = tables,
        .nodes = nodes,
        .lanes = lanes,
        .team = effective_team,
    };
    defer graph.deinitScratch();
    if (root.options.os) |os| {
        graph.darwin = mem.eql(u8, os, "macos");
        graph.schedules = graph.darwin or mem.eql(u8, os, "linux");
    }
    var owner_index: AutoHashMapUnmanaged(Def, u32) = .empty;
    for (root.tests) |d| try owner_index.put(work, d, math.maxInt(u32));
    if (owner_index.count() != 0) {
        for (owners, 0..) |d, i| {
            if (owner_index.getPtr(d)) |to| {
                to.* = @intCast(i);
            }
        }
    }
    const seen = try work.alloc(u32, total);
    @memset(seen, 0);
    const number = try work.alloc(u32, total);
    var order: ArrayList(u32) = .empty;
    defer order.deinit(general);
    if (root.harness == Def.none) {
        graph.child = true;
        // A fresh process has no shared state with the harness. Its main
        // still has to obey the same limits on unrecorded observations.
        const entry = try @import("../items/entry.zig").find(worker, root) orelse return error.MissingMain;
        const one = try a.alloc(Test, 1);
        one[0] = .{ .path = "main", .key = @splat(0), .outside = "unknown startup code" };
        if (!begins) {
            for (owners, 0..) |d, i| {
                if (d == entry) {
                    const key, const why = try graph.walk(@intCast(i), "main", "", seen, 1, number, &order);
                    if (why) |reason| {
                        one[0].outside = try a.dupe(u8, reason);
                        break;
                    }
                    one[0] = .{ .path = "main", .key = key, .fixed = true, .outside = null };
                    for (order.items) |node_index| {
                        const n = &graph.nodes[node_index];
                        if (n.ready and n.does.streams) {
                            one[0].streams = true;
                            break;
                        }
                    }
                    break;
                }
            }
        }
        return one;
    }
    const out = try a.alloc(Test, root.tests.len);
    // By test, another of its group, or itself.
    const groups = try work.alloc(u32, out.len);
    for (groups, 0..) |*to, i| to.* = @intCast(i);
    // By test, the name of something that it shares.
    const through = try work.alloc(S, out.len);
    @memset(through, "");
    // By span, a test that has it.
    var shared: AutoHashMapUnmanaged(u32, u32) = .empty;
    const does = try work.alloc(Does, out.len);
    @memset(does, .{});
    const lane0 = &lanes[0];
    const ActiveTest = struct { index: u32, root: u32 };
    var active: ArrayList(ActiveTest) = .empty;
    defer active.deinit(general);
    timer.lap("footprint index");
    for (out, root.tests, root.cases, 0..) |*to, d, case, idx| {
        const f = owner_index.get(d).?;
        to.* = .{ .path = try a.dupe(u8, case.path), .key = @splat(0), .outside = null };
        if (runs) |r| {
            if (!r[idx]) {
                to.outside = not_read;
                to.unread = true;
                continue;
            }
        }
        if (f == math.maxInt(u32)) {
            to.outside = "the compiler has no code of it";
            continue;
        }
        try active.append(general, .{ .index = @intCast(idx), .root = f });
    }
    // Cap concurrent walking lanes so per-lane seen/number scratch stays bounded.
    const walk_scratch_bytes_max: usize = 64 << 20;
    const walk_pair_bytes = total * @sizeOf(u32) * 2;
    const max_walk_lanes: usize = if (walk_pair_bytes == 0)
        lanes.len
    else
        @max(1, @min(lanes.len, walk_scratch_bytes_max / walk_pair_bytes));
    const walk_workers = @min(active.items.len, max_walk_lanes);
    if (walk_workers >= 2 and effective_team.pool != null) {
        const root_nodes = try work.alloc(u32, active.items.len);
        for (active.items, root_nodes) |item, *slot| slot.* = item.root;
        try graph.prebuildReachable(root_nodes, seen);
        const results = try work.alloc(WalkResult, active.items.len);
        @memset(results, .{});
        const WalkCtx = struct {
            g: *const Graph,
            cases: @TypeOf(root.cases),
            active: []const ActiveTest,
            results: []WalkResult,
            next: std.atomic.Value(usize) = .init(0),
        };
        var walk_ctx: WalkCtx = .{
            .g = &graph,
            .cases = root.cases,
            .active = active.items,
            .results = results,
        };
        defer for (lanes[0..walk_workers]) |*lane| lane.freeWalkScratch();
        effective_team.pool.?.parallelFor(walk_workers, &walk_ctx, struct {
            fn run(c: *WalkCtx, slot: usize, _: *WorkerCtx) void {
                assert(slot < c.g.lanes.len);
                const lane = &c.g.lanes[slot];
                while (true) {
                    const pos = c.next.fetchAdd(1, .monotonic);
                    if (pos >= c.active.len) return;
                    const item = c.active[pos];
                    const case = c.cases[item.index];
                    c.results[pos] = c.g.walkTestReadOnly(
                        lane,
                        item.root,
                        case.path,
                        case.how,
                        case.ignored,
                    ) catch |err| .{ .err = err };
                }
            }
        }.run);
        for (results) |res| if (res.err) |err| return err;
        for (active.items, results) |item, res| {
            const to = &out[item.index];
            const case = root.cases[item.index];
            to.key = res.key;
            if (case.ignored) {
                // --ignored runs it in the same world, but it cannot affect an ordinary run.
                to.fixed = res.why == null and !begins;
                to.outside = "it is ignored";
                continue;
            }
            if (res.why) |w| to.outside = try a.dupe(u8, w);
            does[item.index] = res.does;
            for (res.shared_nodes) |node_index| {
                try recordShared(work, &graph, lane0, &shared, groups, through, node_index, item.index);
            }
        }
    } else {
        for (active.items) |item| {
            const to = &out[item.index];
            const case = root.cases[item.index];
            const key, const why = try graph.walk(
                item.root,
                case.path,
                case.how,
                seen,
                item.index + 1,
                number,
                &order,
            );
            to.key = key;
            if (case.ignored) {
                // --ignored runs it in the same world, but it cannot affect an ordinary run.
                to.fixed = why == null and !begins;
                to.outside = "it is ignored";
                continue;
            }
            if (why) |w| to.outside = try a.dupe(u8, w);
            for (order.items) |node_index| {
                const n = &graph.nodes[node_index];
                if (n.ready) does[item.index].add(n.does);
            }
            for (order.items) |node_index| {
                if (graph.kindOf(node_index) == .shared and
                    try graph.role(lane0, graph.spans[node_index - graph.functions()].def) != .settled)
                {
                    try recordShared(work, &graph, lane0, &shared, groups, through, node_index, item.index);
                }
            }
        }
    }
    // The harness can also reach a test's shared memory through an allocator.
    // Only a settled static is exempt, regardless of its declaring crate.
    // Ensure `last` stays strictly above prebuild's `seen` tags (1 and 2).
    const last: u32 = @max(@as(u32, @intCast(out.len + 1)), 3);
    order.clearRetainingCapacity();
    for (root.tests) |d| {
        if (owner_index.get(d).? != math.maxInt(u32)) {
            seen[owner_index.get(d).?] = last;
        }
    }
    for (owners, 0..) |d, i| {
        if (d == root.harness) {
            seen[i] = last;
            try order.append(general, @intCast(i));
        }
    }
    timer.lap("footprint walks");
    if (order.items.len == 0) return error.MissingMain;
    if (shared.count() != 0) try graph.rest(seen, last, &order);
    for (order.items) |node_index| {
        if (shared.get(node_index)) |i| {
            const def = graph.spans[node_index - graph.functions()].def;
            for (out, 0..) |*t, x| {
                if (find(groups, @intCast(x)) == find(groups, i) and t.outside == null) {
                    t.outside = try fmt.allocPrint(
                        a,
                        "it uses `{s}`, which the harness changes too",
                        .{if (def == Def.none) "memory" else lane0.q.text(lane0.q.name(def))},
                    );
                }
            }
        }
    }
    if (begins) {
        for (out) |*t| {
            if (t.outside == null) {
                t.outside = "some code of the program runs before `main`";
            }
        }
    }
    for (out, does) |*t, effect| {
        if (t.outside == null) t.fixed = true;
        for ([_]Does{
            .{ .metadata = effect.metadata },
            .{ .inode = effect.inode },
            .{ .native_process = effect.native_process },
        }) |part| {
            if (part.refusal()) |why| {
                t.outside = if (t.outside) |prior| try fmt.allocPrint(a, "{s}\n  {s}", .{ prior, why }) else why;
            }
        }
    }
    for (does, 0..) |x, i| {
        if (!x.hooks and !(x.sets and !out[i].fixed)) continue;
        for (out, does) |*t, y| {
            if (t.outside == null) {
                if (x.hooks) t.outside = try fmt.allocPrint(a, "{s} says what a panic does", .{out[i].path});
                if (x.sets and !out[i].fixed and y.traces) {
                    t.outside = try fmt.allocPrint(
                        a,
                        "it asks for a backtrace, and {s} changes the environment",
                        .{out[i].path},
                    );
                }
            }
        }
    }
    try together(a, work, out, groups, through);
    timer.report("footprint groups");
    return out;
}

test "footprint zero-clone bare function hash matches cloned reference" {
    const t = std.testing;
    const Case = struct {
        insts: []const ssa.Inst,
        has_lhs: bool,
        has_aux: bool,
    };
    const cases = [_]Case{
        .{ .insts = &.{}, .has_lhs = false, .has_aux = false },
        .{
            .insts = &.{
                .{ .op = .const_u64, .ty = .u64, .lhs = 7, .rhs = 11, .aux = 13 },
                .{ .op = .add, .ty = .u64, .lhs = 0, .rhs = 0, .aux = 99 },
                .{ .op = .ret, .ty = .u64, .lhs = 1, .rhs = 0, .aux = 42 },
            },
            .has_lhs = false,
            .has_aux = false,
        },
        .{
            .insts = &.{
                .{ .op = .str_ptr, .ty = .ptr, .lhs = 100, .rhs = 1, .aux = 2 },
                .{ .op = .global_addr, .ty = .ptr, .lhs = 200, .rhs = 3, .aux = 4 },
                .{ .op = .add, .ty = .u64, .lhs = 0, .rhs = 1, .aux = 5 },
                .{ .op = .extern_addr, .ty = .ptr, .lhs = 300, .rhs = 6, .aux = 7 },
                .{ .op = .thread_addr, .ty = .ptr, .lhs = 400, .rhs = 8, .aux = 9 },
            },
            .has_lhs = true,
            .has_aux = false,
        },
        .{
            .insts = &.{
                .{ .op = .call, .ty = .u64, .lhs = 10, .rhs = 11, .aux = 500 },
                .{ .op = .fn_ptr, .ty = .ptr, .lhs = 12, .rhs = 13, .aux = 600 },
                .{ .op = .sub, .ty = .u64, .lhs = 0, .rhs = 1, .aux = 700 },
                .{ .op = .call, .ty = .void, .lhs = 14, .rhs = 15, .aux = 800 },
            },
            .has_lhs = false,
            .has_aux = true,
        },
        .{
            .insts = &.{
                .{ .op = .str_ptr, .ty = .ptr, .lhs = 111, .rhs = 1, .aux = 222 },
                .{ .op = .call, .ty = .u64, .lhs = 333, .rhs = 2, .aux = 444 },
                .{ .op = .fn_ptr, .ty = .ptr, .lhs = 555, .rhs = 3, .aux = 666 },
                .{ .op = .global_addr, .ty = .ptr, .lhs = 777, .rhs = 4, .aux = 888 },
                .{ .op = .const_u64, .ty = .u64, .lhs = 999, .rhs = 5, .aux = 1010 },
                .{ .op = .extern_addr, .ty = .ptr, .lhs = 1111, .rhs = 6, .aux = 1212 },
                .{ .op = .thread_addr, .ty = .ptr, .lhs = 1313, .rhs = 7, .aux = 1414 },
                .{ .op = .call, .ty = .void, .lhs = 1515, .rhs = 8, .aux = 1616 },
            },
            .has_lhs = true,
            .has_aux = true,
        },
    };
    for (cases, 0..) |case, idx| {
        var f: ssa.Function = .{
            .name = "some::module::fn_name",
            .param_noalias_mask = @intCast(idx + 1),
            .profile_count = 42 + idx,
            .param_count = 2,
            .ret_type = .u64,
        };
        defer f.deinit(t.allocator);
        f.param_types[0] = .ptr;
        f.param_types[1] = .u64;
        for (case.insts) |inst| try f.insts.append(t.allocator, inst);
        try f.blocks.append(t.allocator, .{
            .inst_start = 0,
            .inst_end = @intCast(case.insts.len),
            .preds_start = 0,
            .preds_len = 0,
        });
        try f.call_args.appendSlice(t.allocator, &.{ 0, 1 });

        var bare = f;
        bare.name = "";
        bare.insts = try f.insts.clone(t.allocator);
        defer bare.insts.deinit(t.allocator);
        const slice = bare.insts.slice();
        for (slice.items(.op), slice.items(.lhs), slice.items(.aux)) |op, *lhs, *aux| {
            switch (op) {
                .call, .fn_ptr => aux.* = 0,
                .str_ptr, .global_addr, .extern_addr, .thread_addr => lhs.* = 0,
                else => {},
            }
        }
        var ref_h: Blake3 = .init(.{});
        digest.add(&ref_h, bare);

        var fast_h: Blake3 = .init(.{});
        hashBareFunction(&fast_h, &f, case.has_lhs, case.has_aux);
        try t.expectEqual(end(&ref_h), end(&fast_h));
    }

    // Verify packed [2]u32 edge pair bytes match `digest.add(&h, .{ u32, u32 })`.
    for ([_][2]u32{ .{ 0, 0 }, .{ 1, 7 }, .{ math.maxInt(u32), 123456 } }) |pair| {
        var ref_h: Blake3 = .init(.{});
        digest.add(&ref_h, .{ pair[0], pair[1] });
        var fast_h: Blake3 = .init(.{});
        fast_h.update(mem.asBytes(&pair));
        try t.expectEqual(end(&ref_h), end(&fast_h));
    }
}

test "footprint split span lookup matches full Span.less search" {
    const t = std.testing;
    var spans = [_]Span{
        .{ .at = 0, .len = 8, .global = false, .kind = .data },
        .{ .at = 16, .len = 0, .global = false, .kind = .location },
        .{ .at = 16, .len = 12, .global = false, .kind = .data },
        .{ .at = 4, .len = 4, .global = true, .kind = .shared },
        .{ .at = 20, .len = 10, .global = true, .kind = .data },
    };
    mem.sortUnstable(Span, &spans, {}, Span.less);
    const split = sort.partitionPoint(Span, &spans, {}, struct {
        fn isRodata(_: void, s: Span) bool {
            return !s.global;
        }
    }.isRodata);
    var m: ssa.Module = .{};
    const g: Graph = .{
        .a = t.allocator,
        .m = &m,
        .owners = &.{},
        .spans = &spans,
        .global_span_start = split,
        .threads = &.{},
        .tables = &.{},
        .nodes = &.{},
        .lanes = &.{},
        .team = .{},
    };
    for ([_]bool{ false, true }) |global| {
        for (0..40) |addr| {
            const at: u32 = @intCast(addr);
            const n = sort.partitionPoint(
                Span,
                &spans,
                Span{ .at = at, .len = math.maxInt(u32), .global = global, .kind = .shared },
                struct {
                    fn before(x: Span, s: Span) bool {
                        return !Span.less({}, x, s);
                    }
                }.before,
            );
            const expected: ?Edge = if (n == 0)
                null
            else blk: {
                const s = spans[n - 1];
                break :blk if (s.global != global or at - s.at > s.len)
                    null
                else
                    .{ .to = @intCast(n - 1), .distance = at - s.at };
            };
            try t.expectEqual(expected, g.span(global, at));
        }
    }
}

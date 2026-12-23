//! What each test of a program can reach: the content of every function, constant and static, whatever its number or its
//! address, and whether any of it asks something that is not in the program. Two equal keys mean that a test does the
//! same again, as long as `outside` is null.
//!
//! It goes by what code could do, never by what a run did, so what nobody here knows counts as outside. Three things
//! are left out, because no test that passes can tell: the runtime's own part of a panic and of `print!` (`closed`, whose
//! arguments still count), what the unwinder does, and where a panic says that it is (`Kind.location`), as long as the
//! test does not read that itself. An address as a number is not seen: a test that depends on one is not repeatable.
const std = @import("std");
const ids = @import("../ids.zig");
const ssa = @import("../../ir/ssa/mod.zig");
const digest = @import("digest.zig");
const names = @import("../names/crate.zig");
const show = @import("../types/show.zig");
const Worker = @import("../items/mod.zig").CrateDatabase.Worker;
const Blake3 = std.crypto.hash.Blake3;
const Def = ids.Def;
const A = std.mem.Allocator;
const S = []const u8;

pub const Key = [16]u8;
/// `outside`: why it has to run every time.
pub const Test = struct { path: S, key: Key, outside: ?S };

/// A piece of the module's data that belongs together. Whoever has an address in it can read all of it.
pub const Span = struct {
    at: u32,
    len: u32,
    global: bool,
    kind: Kind,
    /// The static that it is.
    def: Def = Def.none,

    pub const Kind = enum {
        data,
        /// The program can write to it, so tests can see each other through it.
        shared,
        /// Each thread has its own, and so each test.
        thread,
        /// What `Location::caller` gives. Every line above moves it.
        location,
    };

    pub fn less(_: void, x: Span, y: Span) bool {
        if (x.global != y.global) return y.global;
        if (x.at != y.at) return x.at < y.at;
        // The one that says the most is the last, which `Graph.span` finds.
        if (x.len != y.len) return x.len < y.len;
        return @backingInt(order(x.kind)) < @backingInt(order(y.kind));
    }
    fn order(k: Kind) enum(u2) { location, data, thread, shared } {
        return switch (k) {
            .location => .location,
            .data => .data,
            .thread => .thread,
            .shared => .shared,
        };
    }
};

/// Functions of the library that take no code of the program but by an argument, and do nothing that a passing test can see.
const closed = [_]S{
    "std::panicking::panic_with_hook", "std::panicking::resume_unwind", "std::panicking::rust_panic", "std::panicking::panicking",
    "std::panicking::panic_count::increase", "std::panicking::panic_count::decrease", "std::panicking::panic_count::get_count", "std::panicking::panic_count::count_is_zero",
    "std::panicking::panic_count::is_zero_slow_path", "std::panicking::panic_count::finished_panic_hook", "std::panicking::catch_unwind::cleanup", "std::io::stdio::_print",
    "std::io::stdio::_eprint", "std::alloc::rust_oom", "std::alloc::default_alloc_error_hook", "std::process::abort",
};

/// C functions whose answer depends on their arguments and the memory behind them alone, on one version of the system.
const plain = std.StaticStringMap(void).initComptime(blk: {
    const words = "malloc calloc realloc reallocf free posix_memalign aligned_alloc memcpy memmove memset memcmp bcmp memchr memrchr strlen abort " ++
        "_tlv_atexit __cxa_thread_atexit_impl _Unwind_RaiseException _Unwind_Resume _Unwind_DeleteException " ++
        "acos asin atan atan2 cbrt ceil copysign cos cosh erf erfc exp exp2 expm1 fabs fdim floor fma fmax fmin fmod hypot ldexp log log10 log1p log2 pow rint round sin sinh sqrt tan tanh tgamma trunc " ++
        "acosf asinf atanf atan2f cbrtf ceilf copysignf cosf coshf erff erfcf expf exp2f expm1f fabsf fdimf floorf fmaf fmaxf fminf fmodf hypotf ldexpf logf log10f log1pf log2f powf rintf roundf sinf sinhf sqrtf tanf tanhf tgammaf truncf";
    var out: []const struct { S } = &.{};
    var it = std.mem.tokenizeScalar(u8, words, ' ');
    @setEvalBranchQuota(20_000);
    while (it.next()) |w| out = out ++ .{.{w}};
    break :blk out;
});

const Asked = struct { S, []const S };
const asked = [_]Asked{
    .{ "it reads the clock", &.{ "clock_gettime", "clock_gettime_nsec_np", "gettimeofday", "mach_absolute_time", "time" } },
    .{ "it uses random numbers, as a HashMap does", &.{ "CCRandomGenerateBytes", "getrandom", "getentropy", "arc4random_buf" } },
    .{ "it uses threads", &.{ "pthread_create", "pthread_join", "__ulock_wait", "__ulock_wake_any", "__ulock_wake_all", "os_sync_wait_on_address", "os_sync_wake_by_address_any", "pthread_self" } },
    .{ "it reads environment variables", &.{ "getenv", "setenv", "unsetenv", "environ", "_NSGetEnviron" } },
    .{ "it uses files", &.{ "open", "open64", "openat", "stat", "stat64", "fstat", "fstat64", "lstat", "statx", "mkdir", "unlink", "unlinkat", "rename", "opendir", "readdir_r", "readdir64", "realpath", "getcwd", "read", "write", "writev" } },
    .{ "it uses the network", &.{ "socket", "connect", "bind", "getaddrinfo" } },
    .{ "it starts programs", &.{ "fork", "posix_spawnp", "posix_spawn", "execvp" } },
};

const Edge = struct { to: u32, distance: u32 };
/// `own` has all that it says but for what the edges lead to.
const Node = struct { own: Key, edges: []const Edge, outside: ?S = null, looks: bool = false };

const Graph = struct {
    a: A,
    q: *Worker,
    m: *const ssa.Module,
    owners: []const Def,
    /// By place. Those of threads are not here but in `threads`.
    spans: []const Span,
    threads: []const Span,
    tables: []const ssa.VtableEntry,
    /// Functions, spans, threads, imports.
    nodes: []?Node,
    /// By definition of the library.
    known: std.AutoHashMapUnmanaged(Def, Role) = .empty,
    std_: ?u32,
    core: ?u32,

    const Role = enum { ordinary, closed, looks };

    fn functions(g: *const Graph) u32 {
        return @intCast(g.m.functions.items.len);
    }
    fn role(g: *Graph, d: Def) !Role {
        if (d.isMade() or (d.crate != g.std_ and d.crate != g.core)) return .ordinary;
        const slot = try g.known.getOrPut(g.a, d);
        if (slot.found_existing) return slot.value_ptr.*;
        slot.value_ptr.* = role: {
            if (g.q.langOf(d) == .panic_impl) break :role .closed;
            var out: std.Io.Writer.Allocating = .init(g.a);
            defer out.deinit();
            show.path(&out.writer, g.q, d) catch return error.OutOfMemory;
            const text = out.written();
            for (closed) |c| if (std.mem.eql(u8, c, text)) break :role .closed;
            // Also through an impl, whose own name is in the way.
            var at = d;
            while (g.q.parent(at)) |up| : (at = up) if (g.q.kind(up) == .module) {
                out.clearRetainingCapacity();
                show.path(&out.writer, g.q, up) catch return error.OutOfMemory;
                if (!std.mem.eql(u8, out.written(), "core::panic::location")) break;
                const name = g.q.text(g.q.name(d));
                break :role if (std.mem.eql(u8, name, "caller") or std.mem.eql(u8, name, "internal_constructor")) .ordinary else .looks;
            };
            break :role .ordinary;
        };
        return slot.value_ptr.*;
    }

    fn span(g: *const Graph, global: bool, at: u32) ?Edge {
        const n = std.sort.partitionPoint(Span, g.spans, Span{ .at = at, .len = std.math.maxInt(u32), .global = global, .kind = .shared }, struct {
            fn before(x: Span, s: Span) bool {
                return !Span.less({}, x, s);
            }
        }.before);
        if (n == 0) return null;
        const s = g.spans[n - 1];
        // One past the end is still an address of it.
        if (s.global != global or at - s.at > s.len) return null;
        return .{ .to = g.functions() + @as(u32, @intCast(n - 1)), .distance = at - s.at };
    }
    fn import(g: *const Graph, sym: u32) Edge {
        return .{ .to = @intCast(g.functions() + g.spans.len + g.threads.len + sym), .distance = 0 };
    }

    fn node(g: *Graph, i: u32) !*const Node {
        const slot = &g.nodes[i];
        if (slot.* == null) slot.* = made: {
            const n = g.functions();
            if (i < n) break :made try g.function(i);
            const s = i - n;
            if (s < g.spans.len) break :made try g.data(g.spans[s]);
            const t = s - g.spans.len;
            if (t < g.threads.len) break :made try g.data(g.threads[t]);
            break :made try g.imported(@intCast(t - g.threads.len));
        };
        return &slot.*.?;
    }

    fn imported(g: *Graph, sym: u32) !Node {
        const text = g.m.extern_syms.items[sym];
        var out: Node = .{ .own = keyOf(text), .edges = &.{} };
        const name = (ssa.Import.parse(text) catch return error.InvalidSymbol).name;
        const bare = name[0 .. std.mem.findScalar(u8, name, '$') orelse name.len];
        if (plain.has(bare)) return out;
        for (asked) |row| for (row[1]) |x| if (std.mem.eql(u8, x, bare)) {
            out.outside = row[0];
            return out;
        };
        out.outside = try std.fmt.allocPrint(g.a, "it calls `{s}` of the system", .{bare});
        return out;
    }

    fn data(g: *Graph, s: Span) !Node {
        const bytes = (if (s.global) g.m.globals.items else g.m.rodata.items)[s.at..][0..s.len];
        var edges: std.ArrayList(Edge) = .empty;
        var h: Blake3 = .init(.{});
        h.update(@tagName(s.kind));
        digest.add(&h, @as(u64, s.len));
        h.update(bytes);
        var outside: ?S = if (s.kind == .shared) try std.fmt.allocPrint(g.a, "it uses `{s}`, which other tests can change", .{if (s.def == Def.none) "memory" else g.q.text(g.q.name(s.def))}) else null;
        if (s.global) {
            const list = g.m.data_pointers.items;
            var i = std.sort.partitionPoint(ssa.DataPointer, list, s.at, struct {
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
                if (to) |e| try edges.append(g.a, e) else outside = lost;
            }
        } else {
            var i = std.sort.partitionPoint(ssa.VtableEntry, g.tables, s.at, struct {
                fn before(at: u32, e: ssa.VtableEntry) bool {
                    return e.rodata_offset < at;
                }
            }.before);
            while (i < g.tables.len and g.tables[i].rodata_offset < s.at + s.len) : (i += 1) {
                digest.add(&h, g.tables[i].rodata_offset - s.at);
                try edges.append(g.a, .{ .to = g.tables[i].callee, .distance = 0 });
            }
        }
        return .{ .own = end(&h), .edges = edges.items, .outside = outside };
    }

    const lost = "it uses data that the compiler cannot place";

    fn function(g: *Graph, i: u32) !Node {
        const f = &g.m.functions.items[i];
        const owner = if (i < g.owners.len) g.owners[i] else Def.none;
        const is = if (owner == Def.none) .ordinary else try g.role(owner);
        if (is == .closed) return .{ .own = keyOf(g.q.text(g.q.name(owner))), .edges = &.{} };
        var out: Node = .{ .own = undefined, .edges = &.{}, .looks = is == .looks };
        if (f.machine != null) {
            out.own = @splat(0);
            out.outside = "it runs assembly or C";
            return out;
        }
        var edges: std.ArrayList(Edge) = .empty;
        // The same function with every number of the module gone.
        var bare = f.*;
        bare.name = "";
        bare.insts = try f.insts.clone(g.a);
        defer bare.insts.deinit(g.a);
        const at = bare.insts.slice();
        for (at.items(.op), at.items(.lhs), at.items(.aux)) |op, *lhs, *aux| {
            const to: ?Edge = switch (op) {
                .call, .fn_ptr => to: {
                    defer aux.* = 0;
                    break :to .{ .to = aux.*, .distance = 0 };
                },
                .str_ptr, .global_addr, .extern_addr, .thread_addr => to: {
                    defer lhs.* = 0;
                    break :to switch (op) {
                        .str_ptr => g.span(false, lhs.*),
                        .global_addr => g.span(true, lhs.*),
                        .extern_addr => g.import(lhs.*),
                        else => if (lhs.* < g.threads.len) .{ .to = @intCast(g.functions() + g.spans.len + lhs.*), .distance = 0 } else null,
                    };
                },
                .syscall => {
                    out.outside = "it calls the system";
                    continue;
                },
                else => continue,
            };
            if (to) |e| try edges.append(g.a, e) else out.outside = lost;
        }
        var h: Blake3 = .init(.{});
        digest.add(&h, bare);
        out.own = end(&h);
        out.edges = edges.items;
        return out;
    }

    /// Numbers what `root` reaches in the order in which it is found, which no edit elsewhere changes.
    fn walk(g: *Graph, root: u32, how: S, seen: []u32, round: u32, number: []u32, order: *std.ArrayList(u32)) !struct { Key, ?S } {
        order.clearRetainingCapacity();
        var h: Blake3 = .init(.{});
        digest.add(&h, how);
        try order.append(g.a, root);
        seen[root] = round;
        number[root] = 0;
        var looks = false;
        var i: usize = 0;
        while (i < order.items.len) : (i += 1) {
            const at = order.items[i];
            if (g.kindOf(at) == .location) {
                h.update("location");
                continue;
            }
            const n = try g.node(at);
            if (n.outside) |why| return .{ @splat(0), why };
            looks = looks or n.looks;
            h.update(&n.own);
            for (n.edges) |e| {
                if (seen[e.to] != round) {
                    seen[e.to] = round;
                    number[e.to] = @intCast(order.items.len);
                    try order.append(g.a, e.to);
                }
                digest.add(&h, .{ number[e.to], e.distance });
            }
        }
        if (looks) for (order.items) |at| if (g.kindOf(at) == .location) {
            const n = try g.node(at);
            h.update(&n.own);
            // The name of the file.
            for (n.edges) |e| h.update(&(try g.node(e.to)).own);
        };
        return .{ end(&h), null };
    }
    fn kindOf(g: *const Graph, at: u32) Span.Kind {
        const n = g.functions();
        return if (at < n or at - n >= g.spans.len) .data else g.spans[at - n].kind;
    }
};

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

/// By test of `root`, which is built with a harness. `spans` and `threads` are those of `Pool.spans`.
pub fn of(a: A, q: *Worker, root: *const names.Crate, m: *const ssa.Module, owners: []const Def, spans: []const Span, threads: []const Span) ![]const Test {
    std.debug.assert(root.tests.len == root.cases.len);
    var arena = std.heap.ArenaAllocator.init(@import("../../fast/general.zig").general);
    defer arena.deinit();
    const work = arena.allocator();
    const placed = try work.dupe(Span, spans);
    std.mem.sortUnstable(Span, placed, {}, Span.less);
    const tables = try work.dupe(ssa.VtableEntry, m.vtable_entries.items);
    std.mem.sortUnstable(ssa.VtableEntry, tables, {}, struct {
        fn less(_: void, x: ssa.VtableEntry, y: ssa.VtableEntry) bool {
            return x.rodata_offset < y.rodata_offset;
        }
    }.less);
    const total = m.functions.items.len + placed.len + threads.len + m.extern_syms.items.len;
    const nodes = try work.alloc(?Node, total);
    @memset(nodes, null);
    var g: Graph = .{ .a = work, .q = q, .m = m, .owners = owners, .spans = placed, .threads = threads, .tables = tables, .nodes = nodes, .std_ = null, .core = null };
    for (root.options.libraries) |l| {
        if (std.mem.eql(u8, l.options.name, "std")) g.std_ = @backingInt(l.options.id);
        if (std.mem.eql(u8, l.options.name, "core")) g.core = @backingInt(l.options.id);
    }
    var by: std.AutoHashMapUnmanaged(Def, u32) = .empty;
    for (root.tests) |d| try by.put(work, d, std.math.maxInt(u32));
    for (owners, 0..) |d, i| if (by.getPtr(d)) |to| {
        to.* = @intCast(i);
    };
    const seen = try work.alloc(u32, total);
    @memset(seen, 0);
    const number = try work.alloc(u32, total);
    var order: std.ArrayList(u32) = .empty;
    const out = try a.alloc(Test, root.tests.len);
    for (out, root.tests, root.cases, 1..) |*to, d, case, round| {
        const f = by.get(d).?;
        const key, const why = if (f == std.math.maxInt(u32)) .{ @as(Key, @splat(0)), @as(?S, "the compiler has no code of it") } else try g.walk(f, case.how, seen, @intCast(round), number, &order);
        to.* = .{ .path = try a.dupe(u8, case.path), .key = key, .outside = if (why) |w| try a.dupe(u8, w) else null };
    }
    return out;
}

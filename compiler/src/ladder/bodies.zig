const std = @import("std");
const ty = @import("../rust/types/ty.zig");
const defs = @import("../rust/names/defs.zig");
const tree = @import("../rust/syntax/tree.zig");
const Symbols = @import("../rust/symbols.zig").Symbols;
const body = @import("../rust/body/mod.zig");
const now = @import("../accel/platform.zig").now;
const A = std.mem.Allocator;
const ladder = @import("mod.zig");

pub const Counts = struct {
    total: u64 = 0,
    checked: u64 = 0,
    no_call: u64 = 0,
    initializers: u64 = 0,
    initialized: u64 = 0,
    checked_no_call: u64 = 0,
    bytes: u64 = 0,
    lines: u64 = 0,
    ns: u64 = 0,

    pub fn add(self: *Counts, other: Counts) void {
        inline for (comptime std.meta.fieldNames(Counts)) |f| @field(self, f) += @field(other, f);
    }

    pub fn print(self: Counts, w: *std.Io.Writer, wall: u64, threads: usize) !void {
        try w.print("bodies: {d}/{d} known functions checked, {d}/{d} without explicit calls\n", .{ self.checked, self.total, self.checked_no_call, self.no_call });
        try w.print("{d}/{d} named constant and static initializers checked\n", .{ self.initialized, self.initializers });
        try w.print("wall {d:.1} ms on {d} threads; per core on checked functions including signature queries: {d:.2} MB/s, {d:.3} M lines/s ({d} bytes, {d} lines)\n", .{ @as(f64, @floatFromInt(wall)) / 1e6, threads, ladder.rate(self.bytes, self.ns), ladder.rate(self.lines, self.ns), self.bytes, self.lines });
    }
};

// Prefix data makes the measurement independent of the size and nesting
// of earlier bodies in the same file.
const Index = struct {
    line: u32,
    calls: u32,
    close: u32 = 0,
};

fn positions(a: A, src: *const defs.Source, bytes: []const u8) ![]Index {
    const starts = src.tokens.starts.?;
    const pos = try a.alloc(Index, starts.len);
    var braces: std.ArrayList(u32) = .empty;
    var line: u32 = 1;
    var last: u32 = 0;
    for (starts, src.tokens.tags, 0..) |start, tag, i| {
        line += @intCast(std.mem.countScalar(u8, bytes[last..start], '\n'));
        last = start;
        pos[i] = .{ .line = line, .calls = 0 };
        switch (tag) {
            .l_brace => try braces.append(a, @intCast(i)),
            .r_brace => pos[braces.pop() orelse return error.UnpairedBodyBrace].close = @intCast(i),
            else => {},
        }
    }
    for (src.tree.rows.items(.tag), src.tree.rows.items(.token)) |tag, token| switch (tag) {
        .expr_call, .expr_method => pos[@backingInt(token)].calls += 1,
        else => {},
    };
    var calls: u32 = 0;
    for (pos) |*p| {
        calls += p.calls;
        p.calls = calls;
    }
    return pos;
}

const rust = @import("../rust/mod.zig");
const inputs = @import("body_inputs.zig");
const pool = @import("../fast/work_pool.zig");
const Str = []const u8;
const Cache = @import("../rust/types/solve/root.zig").Cache;
const DB = rust.items.Database(rust.names.Crate);
const Example = struct { path: Str = "", line: u32 = 0, text: Str = "", lines: u32 = 0, calls: bool = true };
const Group = struct {
    example: Example,
    count: usize = 0,
    crates: usize = 0,
    sole: usize = 0,
    fn replace(g: *Group, x: Example) bool {
        if (x.text.len == 0) return false;
        if ((g.example.line == 0) != (x.line == 0)) return x.line != 0;
        return g.example.text.len == 0 or x.text.len < g.example.text.len;
    }
};
const Groups = std.StringArrayHashMapUnmanaged(Group);

const Result = struct {
    counts: Counts = .{},
    issues: Groups = .empty,
    failed: ?anyerror = null,

    fn note(r: *Result, a: A, reason: Str, x: Example) !void {
        const g = if (r.issues.getPtr(reason)) |p| p else blk: {
            const key = try a.dupe(u8, reason);
            try r.issues.put(a, key, .{ .example = .{} });
            break :blk r.issues.getPtr(key).?;
        };
        g.count += 1;
        if (g.replace(x)) g.example = .{ .path = try a.dupe(u8, x.path), .line = x.line, .text = try a.dupe(u8, x.text[0..@min(180, x.text.len)]) };
    }

    // A duplicated language item cannot be chosen by input order. Keep the
    // crate incomplete and let unrelated bodies use unambiguous identities.
    fn langInputs(r: *Result, a: A, keep: A, crates: []const *const rust.names.Crate) ![]const *const rust.names.Crate {
        var counts = std.EnumArray(rust.query.LangItem, u32).initFill(0);
        var duplicates = false;
        for (crates) |c| for (c.langItems()) |item| {
            const key = std.meta.stringToEnum(rust.query.LangItem, c.text(item.name)) orelse continue;
            const n = counts.getPtr(key);
            n.* += 1;
            if (n.* == 2) {
                duplicates = true;
                const p = c.row(item.def).place;
                const src = c.sources()[@backingInt(p.buffer)];
                try r.note(keep, "duplicate language item", .{ .path = if (src.from == .file) src.from.file else c.options.file, .text = c.text(item.name) });
            }
        };
        if (!duplicates) return crates;
        const views = try a.dupe(*const rust.names.Crate, crates);
        for (views) |*slot| {
            const c = slot.*;
            if (c.langItems().len == 0) continue;
            const view = try a.create(rust.names.Crate);
            view.* = c.*;
            view.langs = .empty;
            for (c.langItems()) |item| {
                if (std.meta.stringToEnum(rust.query.LangItem, c.text(item.name))) |key| if (counts.get(key) > 1) continue;
                try view.langs.append(a, item);
            }
            slot.* = view;
        }
        return views;
    }

    fn measure(r: *Result, lanes: []Lane, team: ?*pool.WorkPool, io: std.Io, pkg: inputs.Package, unlocked: bool) !void {
        const l = &lanes[0];
        const a = l.arena.allocator();
        const keep = l.keep.allocator();
        const symbols = if (pkg.libraries.len != 0) pkg.libraries[0].symbols else try a.create(Symbols);
        const shared = if (team != null) std.heap.smp_allocator else a;
        if (pkg.libraries.len == 0) try symbols.init(shared);
        defer if (team != null and pkg.libraries.len == 0) symbols.deinit();
        const input = try inputs.load(a, io, pkg, symbols, unlocked);
        const root = input.root;
        if (input.incomplete) |reason| try r.note(keep, reason, .{});
        const sizes = try a.alloc(usize, input.crates.len);
        for (input.crates, sizes) |crate, *size| {
            size.* = crate.rows.len;
            for (crate.faults()) |f| {
                const reason = if (f.code == .gap) f.text else @tagName(f.code);
                const src = &crate.sources()[@backingInt(f.place.buffer)];
                const path = if (src.from == .file) src.from.file else pkg.root;
                try r.note(keep, reason, .{ .path = path, .text = f.text });
            }
            if (crate.total != crate.resolved and crate.faults().len == 0) try r.note(keep, "incomplete resolution", .{});
        }
        const indexes = try a.alloc(?[]Index, root.sources().len);
        @memset(indexes, null);
        var functions: std.ArrayList(rust.ids.Def) = .empty;
        for (root.rows.items(.kind), 0..) |kind, i| {
            if (kind != .fn_ and kind != .assoc_fn and kind != .const_ and kind != .assoc_const and kind != .static) continue;
            const d = try rust.ids.Def.init(root.options.id, @intCast(i));
            const p = root.row(d).place;
            const tr = root.ast(p.buffer);
            if (kind != .fn_ and kind != .assoc_fn) {
                const value = switch (tr.get(p.node)) {
                    inline .item_const, .item_static => |x| x.value,
                    else => return error.InitializerOrigin,
                };
                if (value != .none) {
                    r.counts.initializers += 1;
                    try functions.append(a, d);
                }
                continue;
            }
            if (tr.tag(p.node) != .item_fn) {
                try r.note(keep, "function origin", .{});
                continue;
            }
            if (tr.as(.item_fn, p.node).body == .none) continue;
            try functions.append(a, d);
        }
        r.counts.total = functions.items.len - r.counts.initializers;
        const global = try a.create(ty.Global);
        try global.init(shared);
        defer if (team != null) global.deinit();
        const crates = try r.langInputs(a, keep, input.crates);
        var db = try DB.init(a, symbols, global, crates, sizes, @intCast(lanes.len));
        var q = db.worker(a, 0);
        q.current = root.options.id;
        q.buildIndex() catch |err| switch (err) {
            error.OutOfMemory => return err,
            error.Cycle, error.Reported => try r.note(keep, "incomplete impl index", .{}),
        };
        for (q.faults.items) |f| {
            const p = q.row(f.def).place;
            const src = q.src(f.def, p);
            const name = symbols.get(q.name(f.def));
            try r.note(keep, f.reason, .{ .path = if (src.from == .file) src.from.file else pkg.root, .text = if (name.len == 0) @tagName(q.kind(f.def)) else name });
        }
        const workers = try a.alloc(DB.Worker, lanes.len);
        for (workers, 0..) |*worker, i| {
            worker.* = db.worker(lanes[i].arena.allocator(), @intCast(i));
            worker.current = root.options.id;
        }
        var cache: Cache = .{};
        const tasks: Tasks = .{ .cache = &cache, .root = root, .global = global, .workers = workers, .lanes = lanes, .defs = functions.items, .out = try a.alloc(Outcome, functions.items.len) };
        if (team) |pool_| pool_.parallelForSteal(tasks.out.len, &tasks, Tasks.work) else {
            for (tasks.out, 0..) |*dest, i| dest.* = tasks.compute(i, 0);
        }
        for (functions.items, tasks.out) |d, outcome| {
            const p = root.row(d).place;
            const is_fn = q.kind(d) == .fn_ or q.kind(d) == .assoc_fn;
            const x = if (is_fn) try example(a, root, indexes, p) else Example{ .text = symbols.get(q.name(d)), .path = pkg.root };
            r.counts.no_call += @intFromBool(!x.calls);
            const elapsed = switch (outcome) {
                .ok => |ns| ns,
                .oom => return error.OutOfMemory,
                .fault => |reason| {
                    try r.note(keep, reason, if (x.line != 0) x else try excerpt(root, p, x));
                    continue;
                },
            };
            if (!is_fn) {
                r.counts.initialized += 1;
                continue;
            }
            r.counts.checked += 1;
            r.counts.checked_no_call += @intFromBool(!x.calls);
            if (x.text.len != 0) {
                r.counts.ns += elapsed;
                r.counts.bytes += x.text.len;
                r.counts.lines += x.lines;
            }
        }
        if (r.issues.count() == 0) {
            for (db.definitions) |d| {
                q.current = d.owner();
                q.answer(d) catch |err| switch (err) {
                    error.OutOfMemory => return err,
                    error.Cycle, error.Reported => try r.note(keep, "incomplete item", .{}),
                };
                inline for (.{ rust.items.check.orphan, rust.items.check.coherence, rust.items.check.wellFormed }) |pass| {
                    pass(&q, d) catch |err| switch (err) {
                        error.OutOfMemory => return err,
                        error.Cycle, error.Reported => try r.note(keep, "item check", .{}),
                    };
                }
            }
            for (q.faults.items) |f| try r.note(keep, f.reason, .{});
        }
    }
};
const Outcome = union(enum) { ok: u64, fault: Str, oom };
const Tasks = struct {
    cache: *Cache,
    root: *const rust.names.Crate,
    global: *ty.Global,
    workers: []DB.Worker,
    lanes: []Lane,
    defs: []const rust.ids.Def,
    out: []Outcome,
    fn work(tasks: *const Tasks, i: usize, worker: *pool.WorkerCtx) void {
        tasks.out[i] = tasks.compute(i, worker.worker_id);
    }
    fn compute(tasks: *const Tasks, i: usize, lane: usize) Outcome {
        const l = &tasks.lanes[lane];
        const q = &tasks.workers[lane];
        _ = l.scratch.reset(.{ .retain_with_limit = 1 << 20 });
        const before = q.faults.items.len;
        const start = now();
        const result = one(l.scratch.allocator(), .{ .global = tasks.global, .local = &l.local }, q, tasks.root, tasks.defs[i], tasks.cache) catch |err| {
            if (err == error.OutOfMemory) return .oom;
            return .{ .fault = if (q.faults.items.len > before) q.faults.items[before].reason else @errorName(err) };
        };
        if (result.faults.len != 0) return .{ .fault = @tagName(result.faults[0].code) };
        return .{ .ok = now() - start };
    }
};

fn one(a: A, ts: ty.Types, q: *DB.Worker, root: *const rust.names.Crate, d: rust.ids.Def, cache: *Cache) !rust.typed.Typed {
    const b = try body.lower(a, root, d, root.symbols);
    return body.checkCached(a, ts, q, &b, root.options.edition, cache);
}

// Expanded bodies have no source-byte throughput. Report the outer call site
// without counting the invocation once per generated definition.
fn excerpt(c: *const rust.names.Crate, place: defs.Place, fallback: Example) !Example {
    var p = place;
    for (0..256) |_| {
        const i = @backingInt(p.buffer);
        const src = &c.sources()[i];
        if (src.from == .call) {
            p = src.from.call;
            continue;
        }
        const starts = src.tokens.starts orelse return fallback;
        const bytes = c.data.items[i].src;
        const token = @backingInt(src.tree.token(p.node));
        if (token >= starts.len or starts[token] >= bytes.len) return fallback;
        const at = starts[token];
        const line = bytes[at..@min(bytes.len, @as(usize, at) + 180)];
        const text = std.mem.trim(u8, line[0 .. std.mem.indexOfScalar(u8, line, '\n') orelse line.len], " \t\r");
        if (text.len == 0) return fallback;
        return .{ .path = src.from.file, .text = text };
    }
    return error.ExpansionTraceDepth;
}

fn example(a: A, c: *const rust.names.Crate, indexes: []?[]Index, p: defs.Place) !Example {
    const i = @backingInt(p.buffer);
    const src = &c.sources()[i];
    if (src.from != .file or src.tokens.starts == null or src.tree.errors.items.len != 0) return .{};
    const bytes = c.data.items[i].src;
    if (indexes[i] == null) indexes[i] = try positions(a, src, bytes);
    const pos = indexes[i].?;
    const tr = &src.tree;
    const first = @backingInt(tr.token(p.node));
    const open = @backingInt(tr.token(tr.as(.item_fn, p.node).body));
    if (first > open or open >= pos.len) return .{};
    const close = pos[open].close;
    if (close <= open) return .{};
    const starts = src.tokens.starts.?;
    return .{ .path = src.from.file, .line = pos[first].line, .text = bytes[starts[first] .. starts[close] + 1], .lines = pos[close].line - pos[first].line + 1, .calls = pos[close].calls != pos[open].calls };
}

const Lane = struct {
    arena: std.heap.ArenaAllocator,
    keep: std.heap.ArenaAllocator,
    scratch: std.heap.ArenaAllocator,
    local: ty.Types.Local,
};
const Batch = struct {
    io: std.Io,
    pkgs: []const inputs.Package,
    lanes: []Lane,
    out: []Result,
    unlocked: bool,
    fn work(batch: *const Batch, i: usize, worker: *pool.WorkerCtx) void {
        const lane = &batch.lanes[worker.worker_id];
        _ = lane.arena.reset(.{ .retain_with_limit = 16 << 20 });
        const result = &batch.out[i];
        result.* = .{};
        result.measure(@as(*[1]Lane, @ptrCast(lane)), null, batch.io, batch.pkgs[i], batch.unlocked) catch |err| {
            result.failed = err;
        };
    }
};

pub fn run(a: A, io: std.Io, roots: []const Str, opts: ladder.Options, w: *std.Io.Writer) !u8 {
    if (opts.all_files or opts.oracle) return error.BodiesRequirePackageRoots;
    const shared = if (opts.names_root != null) try a.create(Symbols) else null;
    if (shared) |symbols| try symbols.init(std.heap.smp_allocator);
    defer if (shared) |symbols| symbols.deinit();
    const packages = if (opts.names_root) |base| try inputs.withLibraries(a, io, roots, base, shared.?) else try inputs.collect(a, io, roots);
    if (packages.len == 0) return error.EmptyCorpus;
    const lease = try pool.acquirePool(io, opts.jobs);
    defer lease.release();
    const lanes = try a.alloc(Lane, lease.pool.threadCount());
    var ready: usize = 0;
    defer for (lanes[0..ready]) |*l| {
        l.arena.deinit();
        l.scratch.deinit();
        l.keep.deinit();
        l.local.deinit();
    };
    for (lanes) |*l| {
        const heap = std.heap.smp_allocator;
        l.arena = .init(heap);
        l.scratch = .init(heap);
        l.keep = .init(heap);
        try l.local.init(heap);
        ready += 1;
    }
    const results = try a.alloc(Result, packages.len);
    const batch: Batch = .{ .io = io, .pkgs = packages, .lanes = lanes, .out = results, .unlocked = opts.unlocked };
    const start = now();
    if (results.len == 1 and lanes.len > 1) {
        results[0] = .{};
        results[0].measure(lanes, lease.pool, io, packages[0], opts.unlocked) catch |err| {
            results[0].failed = err;
        };
    } else lease.pool.parallelForSteal(results.len, &batch, Batch.work);
    const wall = now() - start;
    var clusters: Groups = .empty;
    var sum: Counts = .{};
    var passed: usize = 0;
    var failed: usize = 0;
    for (packages, results) |pkg, *r| {
        sum.add(r.counts);
        if (r.failed) |err| {
            if (err == error.OutOfMemory) return err;
            try r.note(a, @errorName(err), .{});
            failed += 1;
        }
        if (r.issues.count() == 0 and r.counts.checked == r.counts.total and r.counts.initialized == r.counts.initializers) passed += 1;
        for (r.issues.keys(), r.issues.values()) |key, g| {
            const entry = try clusters.getOrPut(a, key);
            const c = entry.value_ptr;
            if (!entry.found_existing) c.* = .{ .example = .{ .path = pkg.root } };
            if (c.replace(g.example)) c.example = g.example;
            c.count += g.count;
            c.crates += 1;
            c.sole += @intFromBool(r.issues.count() == 1);
            if (opts.failures) try w.print("{s}: {s} ({d}) {s}\n", .{ pkg.root, key, g.count, g.example.text });
        }
    }
    clusters.sort(struct {
        groups: *Groups,
        pub fn lessThan(ctx: @This(), i: usize, j: usize) bool {
            const x = ctx.groups.values()[i];
            const y = ctx.groups.values()[j];
            if (x.sole != y.sole) return x.sole > y.sole;
            if (x.crates != y.crates) return x.crates > y.crates;
            if (x.count != y.count) return x.count > y.count;
            return std.mem.lessThan(u8, ctx.groups.keys()[i], ctx.groups.keys()[j]);
        }
    }{ .groups = &clusters });
    try sum.print(w, wall, lanes.len);
    try w.print("{d}/{d} root crates clear through function bodies, {d} aborted before finishing enumeration\n", .{ passed, packages.len, failed });
    for (clusters.keys()[0..@min(opts.top, clusters.count())], 0..) |key, i| {
        const c = clusters.values()[i];
        try w.print("{d} sole, {d} crates, {d} failures: {s}\n    {s}:{d}: {s}\n", .{ c.sole, c.crates, c.count, key, c.example.path, c.example.line, c.example.text });
    }
    return @intFromBool(passed != packages.len);
}

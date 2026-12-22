//! zig build ladder -- --rung=names <package|directory of packages>...
//! Pass the directory containing top5000.tsv to plan each root offline in download order.
//! For a ranked subset, copy the first rows of top5000.tsv and symlink src and index.
//! Names, items, bodies and flow load the pinned sysroot once. A library
//! workspace selects all reachable units. Subdirectories select individual
//! results from that same plan. --names-root can specify the workspace.
//! Planned roots reaching compile_error retry once with docs.rs features.
//! The rate includes reading the crate. Discovery and clustering stay off
//! the per-core clock. The denominator includes missing inputs.
const std = @import("std");
const Io = std.Io;
const A = std.mem.Allocator;
const path = std.fs.path;
const manifest = @import("../rust/package/manifest.zig");
const pool = @import("../fast/work_pool.zig");
const now = @import("../accel/platform.zig").now;
const graph = @import("../rust/package/mod.zig");
const names = @import("../rust/names/crate.zig");

const Session = @import("../rust/session.zig").Session;
const items = @import("items.zig");
const ledger = @import("ledger.zig");
const Keys = @import("keys.zig").Keys;
const defs = @import("../rust/names/defs.zig");
const Rung = @import("mod.zig").Rung;
const Team = @import("team.zig").Team;
pub const Reader = struct {
    io: Io,
    base: []const u8,
    /// Files that build scripts generated.
    outputs: ?[]const u8 = null,

    fn contains(self: Reader, file: []const u8) bool {
        for ([_]?S{ self.base, self.outputs }) |root| {
            const dir = root orelse continue;
            if (file.len > dir.len and std.mem.startsWith(u8, file, dir) and path.isSep(file[dir.len])) return true;
        }
        return false;
    }

    fn canonical(self: Reader, a: A, file: []const u8) ![]const u8 {
        if (std.mem.indexOfScalar(u8, file, 0) != null or !path.isAbsolute(file)) return error.InvalidPath;
        const clean = try path.resolveAlloc(a, &.{file});
        if (!self.contains(clean)) return error.OutsideSourceRoot;
        const real = try Io.Dir.cwd().realPathFileAlloc(self.io, file, a);
        if (!self.contains(real)) return error.OutsideSourceRoot;
        return real;
    }

    pub fn read(a: A, file: []const u8) anyerror![]const u8 {
        const self = current orelse return error.NoSourceRoot;
        const real = try self.canonical(a, file);
        const cwd = Io.Dir.cwd();
        const stat = try cwd.statFile(self.io, real, .{ .follow_symlinks = false });
        if (stat.kind != .file) return error.NotRegularFile;
        return cwd.readFileAlloc(self.io, real, a, .limited(64 << 20));
    }
};

// The file callback has no context parameter. One synchronous build owns
// the callback on a worker, and no result retains it.
threadlocal var current: ?Reader = null;

/// Readies a thread of `Session.Plan.all`.
const Entry = struct {
    reader: Reader,
    pub fn enter(e: Entry) void {
        current = e.reader;
    }
    pub fn leave(_: Entry) void {
        current = null;
    }
};

/// Sets the root for `Reader.read` on this thread and returns the previous one.
pub fn enter(reader: ?Reader) ?Reader {
    defer current = reader;
    return current;
}

pub const Package = struct {
    root: []const u8,
    base: []const u8,
};

pub fn isVendored(a: A, io: Io, base: []const u8) !bool {
    if (!try hasFile(io, try path.join(a, &.{ base, "Cargo.lock" }))) return false;
    const info = Io.Dir.cwd().statFile(io, try path.join(a, &.{ base, "vendor" }), .{ .follow_symlinks = false }) catch |err| switch (err) {
        error.FileNotFound => return false,
        else => return err,
    };
    return info.kind == .directory;
}

pub fn hasFile(io: Io, file: []const u8) !bool {
    const stat = Io.Dir.cwd().statFile(io, file, .{ .follow_symlinks = false }) catch |err| switch (err) {
        error.FileNotFound => return false,
        else => return err,
    };
    return stat.kind == .file;
}

fn collect(a: A, io: Io, root: []const u8, packages: *std.ArrayList(Package)) !void {
    const base = try Io.Dir.cwd().realPathFileAlloc(io, root, a);
    const cargo = try path.join(a, &.{ base, "Cargo.toml" });
    if (try hasFile(io, cargo)) {
        const doc = try Io.Dir.cwd().readFileAlloc(io, cargo, a, .limited(16 << 20));
        const m = try manifest.parse(a, doc);
        if (m.package.name.len != 0 or !m.has_workspace) {
            try packages.append(a, .{ .root = base, .base = base });
            return;
        }
    }
    var dir = try Io.Dir.cwd().openDir(io, base, .{ .iterate = true });
    defer dir.close(io);
    var it = dir.iterate();
    const start = packages.items.len;
    while (try it.next(io)) |entry| {
        if (entry.kind != .directory) continue;
        const child = try path.join(a, &.{ base, entry.name });
        if (!try hasFile(io, try path.join(a, &.{ child, "Cargo.toml" }))) continue;
        try packages.append(a, .{ .root = child, .base = base });
    }
    std.mem.sortUnstable(Package, packages.items[start..], {}, struct {
        fn before(_: void, x: Package, y: Package) bool {
            return std.mem.lessThan(u8, x.root, y.root);
        }
    }.before);
}

const Meter = @import("meter.zig").Meter;

pub const Result = struct {
    graph_ns: u64 = 0,
    graph_instructions: u64 = 0,
    name_faults: usize = 0,
    item_faults: usize = 0,
    source: ?*const names.Crate = null,
    bodies: @import("bodies.zig").Counts = .{},
    code: @import("code.zig").Counts = .{},
    flow: @import("flow.zig").Counts = .{},
    definitions: usize = 0,
    answered: usize = 0,
    query_ns: u64 = 0,
    query_instructions: u64 = 0,
    bytes: usize = 0,
    resolved: usize = 0,
    total: usize = 0,
    ns: u64 = 0,
    instructions: u64 = 0,
    counts: std.StringArrayHashMapUnmanaged(usize) = .empty,
    failed: ?anyerror = null,
    compile_error: bool = false,
    docs_retry: bool = false,
    show_sites: bool = false,
    checking: bool = false,
    sources: usize = 0,
    lexed: usize = 0,
    parsed: usize = 0,
    rows: ledger.Rows = .{},
    incomplete: bool = false,
    diagnostics: std.ArrayList(S) = .empty,
    sites: std.AutoHashMapUnmanaged(usize, S) = .empty,

    /// What is wrong with the crate as a whole.
    pub fn whole(self: *Result, keep: A, rung: Rung, mark: ledger.Mark, reason: S) !void {
        try self.count(keep, reason);
        try self.rows.bad.append(keep, .{ .key = std.hash.Wyhash.hash(0, reason), .rung = rung, .mark = mark, .reason = try keep.dupe(u8, reason) });
    }

    fn at(self: *Result, keep: A, rung: Rung, mark: ledger.Mark, reason: S, c: *const names.Crate, place: defs.Place, token: ?u32) !void {
        const x = try @import("bodies.zig").excerpt(c, place, token, .{ .path = c.options.file });
        const file = try keep.dupe(u8, x.path);
        try self.rows.bad.append(keep, .{
            .key = std.hash.Wyhash.hash(std.hash.Wyhash.hash(0, reason), file),
            .rung = rung,
            .mark = mark,
            .reason = try keep.dupe(u8, reason),
            .file = file,
            .line = x.line,
            .detail = try keep.dupe(u8, x.text[0..@min(x.text.len, 120)]),
        });
    }

    fn files(self: *Result, keep: A, c: *const names.Crate) !void {
        for (c.sources(), 0..) |*src, i| {
            if (src.from != .file) continue;
            self.sources += 1;
            const buffer: defs.Place = .{ .buffer = @fromBackingInt(@as(u32, @intCast(i))), .node = .none };
            if (std.mem.indexOfScalar(@import("../rust/syntax/tokens.zig").Tag, src.tokens.tags, .invalid)) |token| {
                try self.at(keep, .lex, .wrong, "invalid token", c, buffer, @intCast(token));
                continue;
            }
            self.lexed += 1;
            if (src.tree.errors.items.len == 0) self.parsed += 1 else {
                const err = src.tree.errors.items[0];
                try self.at(keep, .syntax, .wrong, err.message, c, buffer, @backingInt(err.token));
            }
        }
    }

    pub fn countAt(self: *Result, keep: A, key: S, c: *const names.Crate, place: defs.Place, token: ?u32) !void {
        if (self.checking) {
            const x = try @import("bodies.zig").excerptAt(c, place, token, .{ .path = c.options.file }, false);
            try self.diagnostics.append(keep, try std.fmt.allocPrint(keep, "{s} byte {d}: {s}  {s}", .{ x.path, x.offset, key, x.text }));
        }
        const index = self.counts.count();
        try self.count(keep, key);
        if (!self.show_sites or index == self.counts.count()) return;
        const x = try @import("bodies.zig").excerpt(c, place, token, .{});
        if (x.text.len == 0) return;
        const site = try std.fmt.allocPrint(keep, "{s} byte {d}  {s}", .{ x.path, x.offset, x.text });
        for (site) |*ch| if (ch.* < 32 or ch.* == 127) {
            ch.* = '?';
        };
        try self.sites.put(keep, index, site);
    }

    pub fn count(self: *Result, keep: A, key: []const u8) !void {
        if (self.counts.getPtr(key)) |n| {
            n.* += 1;
        } else try self.counts.put(keep, try keep.dupe(u8, key), 1);
    }

    /// Adds what one lane measured of this package's bodies.
    pub fn join(self: *Result, keep: A, part: *const Result) !void {
        self.incomplete = self.incomplete or part.incomplete;
        for (part.diagnostics.items) |line| try self.diagnostics.append(keep, try keep.dupe(u8, line));
        try self.bodies.join(keep, &part.bodies);
        self.flow.add(part.flow);
        try self.rows.copy(keep, &part.rows);
        for (part.counts.keys(), part.counts.values()) |key, n| {
            if (self.counts.getPtr(key)) |old| old.* += n else try self.counts.put(keep, try keep.dupe(u8, key), n);
        }
    }

    fn report(self: *Result, keep: A, c: *const names.Crate) !void {
        self.definitions = c.rows.len;
        for (c.faults()) |fault| {
            if (fault.code == .compile_error) self.compile_error = true;
            if (fault.code == .gap) self.incomplete = true;
            const code = @tagName(fault.code);
            var buffer: [256]u8 = undefined;
            const label = try std.fmt.bufPrint(&buffer, "{s}: {s}", .{ code, fault.text[0..@min(200, fault.text.len)] });
            for (label) |*ch| if (ch.* < 32 or ch.* == 127) {
                ch.* = '?';
            };
            try self.countAt(keep, label, c, fault.place, @backingInt(fault.token));
            if (!self.checking) try self.at(keep, .names, .of(fault.code.state()), label, c, fault.place, @backingInt(fault.token));
        }
        if (self.counts.count() == 0 and self.total != self.resolved) return error.UnreportedPath;
    }
};

const Database = @import("../rust/session.zig").Database;
const Lane = struct {
    base: ?*const Database = null,
    scratch: std.heap.ArenaAllocator,
    keep: std.heap.ArenaAllocator,
    registry: std.heap.ArenaAllocator,
    cache: ?graph.Cache = null,
    /// Keys of `libraries`, which every root shares.
    keys: []const ?[]const u64 = &.{},
    libraries: []const *const names.Crate = &.{},
    unlocked: bool = false,
    team: Team = .{},
    scripts: ?scripts.Replay = null,
    stage: Stage,
    report: ?*scoring.Report = null,

    fn planned(l: *Lane, pkg: Package, r: *Result) !void {
        const cache = &l.cache.?;
        if (l.registry.queryCapacity() > 64 << 20) {
            _ = l.registry.reset(.free_all);
            cache.* = .{ .a = l.registry.allocator(), .io = cache.io, .src_dir = cache.src_dir, .index_dir = cache.index_dir };
        }
        const defaults: graph.Options = .{ .use_lock = !l.unlocked };
        _ = try l.attempt(pkg, r, defaults, null);
        if (!r.compile_error) return;
        const a = l.scratch.allocator();
        const reader: Reader = .{ .io = cache.io, .base = pkg.base };
        const file = try reader.canonical(a, try path.join(a, &.{ pkg.root, "Cargo.toml" }));
        const doc = try Io.Dir.cwd().readFileAlloc(cache.io, file, a, .limited(16 << 20));
        const opts = try @import("graph.zig").docsOptions(a, doc, try cache.readPublished(pkg.root), defaults) orelse return;
        var retry: Result = .{ .docs_retry = true };
        r.docs_retry = true;
        _ = try l.attempt(pkg, &retry, opts, null);
        r.* = retry;
    }

    fn attempt(l: *Lane, pkg: Package, root_result: *Result, opts: graph.Options, check: ?*Io.Writer) !u8 {
        const a = l.scratch.allocator();
        const keep = l.keep.allocator();
        const cache = &l.cache.?;
        const start_graph = now();
        const graph_meter = Meter.start(.thread);
        const units = try graph.plan(a, cache, pkg.root, opts);
        if (units.len == 0) return error.NoTargets;
        const root = if (check != null) units.len - 1 else try session_mod.libraryUnit(units, pkg.root);
        root_result.graph_ns = @max(1, now() - start_graph);
        root_result.graph_instructions = graph_meter.spent();
        var plan = try Session.Plan.init(a, units, root);
        // For check the plan covers all default targets, including binaries.
        if (check != null) @memset(plan.needed, true);
        plan.scoring = true;
        if (l.scripts) |*replay| try replay.outputs(a, &plan, .corpus);
        var frontend = try Session.init(a, l.libraries);
        frontend.base = l.base;
        const previous = current;
        defer current = previous;
        current = .{ .io = cache.io, .base = pkg.base, .outputs = if (l.scripts) |s| s.store.home else null };
        if (check == null) for (l.libraries) |lib| {
            if (lib.faults().len != 0) {
                try root_result.whole(keep, .names, .blocked, "gap: incomplete sysroot");
                break;
            }
        };
        const targets = try a.alloc(?*Result, frontend.crates.items.len + plan.units.len);
        @memset(targets, null);
        while (plan.cursor <= root) {
            const start = now();
            const meter = Meter.start(.thread);
            if (check != null) current.?.base = units[plan.cursor].package.dir;
            const c = try plan.next(&frontend, Reader.read) orelse return error.InvalidBuildOrder;
            const i = plan.cursor - 1;
            const r = if (check != null) blk: {
                const result = try a.create(Result);
                result.* = .{ .checking = true };
                break :blk result;
            } else root_result;
            if (plan.missingOutput(i)) {
                r.incomplete = true;
                try r.whole(keep, .names, .gap, "gap: build outputs");
                if (check != null) try r.diagnostics.append(keep, try std.fmt.allocPrint(keep, "{s}: gap: build outputs from {s}", .{ units[i].root, units[units[i].build_script.?].root }));
            }
            if (check == null and i != root) {
                if (c.faults().len != 0 or c.total != c.resolved) try r.whole(keep, .names, .blocked, "gap: incomplete dependency");
                continue;
            }
            r.ns = now() - start;
            r.instructions = meter.spent();
            r.bytes = c.bytes;
            r.resolved = c.resolved;
            r.total = c.total;
            try r.report(keep, c);
            r.name_faults = r.counts.count();
            r.source = c;
            targets[@backingInt(c.options.id)] = r;
        }
        if (l.stage != .names) {
            var db = try frontend.queries(l.team.size());
            try items.score(&frontend, &db, keep, l.scratch.child_allocator, targets[0..frontend.crates.items.len], l.stage, l.team, l.keys);
        }
        var status: u8 = 0;
        if (check) |w| for (targets) |target| {
            const r = target orelse continue;
            if (r.counts.count() == 0 and r.answered == r.definitions and r.flow.done() == r.flow.total() and r.total == r.resolved) continue;
            if (r.diagnostics.items.len == 0) {
                const why = if (r.counts.count() != 0) r.counts.keys()[0] else "incomplete queries";
                try w.print("{s}: {s}\n", .{ r.source.?.options.file, why });
                r.incomplete = true;
            }
            // Lane assignment is nondeterministic.
            std.mem.sortUnstable(S, r.diagnostics.items, {}, struct {
                fn less(_: void, x: S, y: S) bool {
                    return std.mem.lessThan(u8, x, y);
                }
            }.less);
            for (r.diagnostics.items) |line| try w.print("{s}\n", .{line});
            status = @max(status, if (r.incomplete) @as(u8, 2) else 1);
        };
        return status;
    }
};

const Batch = struct {
    io: Io,
    packages: []const Package,
    results: []Result,
    lanes: []Lane,

    fn work(self: *const Batch, i: usize, worker: *pool.WorkerCtx) void {
        const lane = &self.lanes[worker.worker_id];
        _ = lane.scratch.reset(.{ .retain_with_limit = 8 << 20 });
        const result = &self.results[i];
        result.* = .{};
        {
            lane.planned(self.packages[i], result) catch |err| {
                if (err == error.MissingRegistrySource and lane.cache.?.last_missing != null) {
                    const keep = lane.keep.allocator();
                    const key = std.fmt.allocPrint(keep, "MissingRegistrySource {s}", .{path.basename(lane.cache.?.last_missing.?)}) catch {
                        result.failed = error.OutOfMemory;
                        return;
                    };
                    result.whole(keep, .graph, .gap, key) catch {
                        result.failed = error.OutOfMemory;
                    };
                } else result.failed = err;
            };
            if (lane.report != null) if (result.source) |c| {
                result.files(lane.keep.allocator(), c) catch |err| {
                    result.failed = err;
                };
            };
            result.source = null;
        }
    }
};

pub fn run(a: A, io: Io, roots: []const []const u8, top: usize, names_root: ?[]const u8, jobs: u32, unlocked: bool, failures: bool, w: *Io.Writer) !u8 {
    return runStage(a, io, roots, top, names_root, jobs, unlocked, .names, failures, w);
}

const scoring = @import("score.zig");
const session_mod = @import("../rust/session.zig");
const scripts = @import("scripts.zig");
pub const Stage = enum { names, items, bodies, flow, code, score, check };
const S = []const u8;

pub fn runStage(_: A, io: Io, roots: []const S, top: usize, boundary: ?S, jobs: u32, unlocked: bool, stage: Stage, failures: bool, w: *Io.Writer) !u8 {
    return execute(io, roots, top, boundary, jobs, unlocked, stage, failures, w, null, std.math.maxInt(usize));
}

pub fn score(_: A, io: Io, corpus: S, limit: usize, jobs: u32, report: *scoring.Report) !void {
    var buffer: [512]u8 = undefined;
    var discard = Io.Writer.Discarding.init(&buffer);
    _ = try execute(io, &.{corpus}, 0, null, jobs, true, .score, false, &discard.writer, report, limit);
}

/// Appends the first rows of DIR/top5000.tsv. False when DIR has none.
pub fn ranked(a: A, io: Io, dir: S, limit: usize, packages: *std.ArrayList(Package)) !bool {
    const tsv = try path.join(a, &.{ dir, "top5000.tsv" });
    if (!try hasFile(io, tsv)) return false;
    const src = try Io.Dir.cwd().realPathFileAlloc(io, try path.join(a, &.{ dir, "src" }), a);
    const rows = try Io.Dir.cwd().readFileAlloc(io, tsv, a, .limited(16 << 20));
    var lines = std.mem.tokenizeAny(u8, rows, "\r\n");
    while (lines.next()) |line| {
        if (packages.items.len == limit) break;
        if (std.mem.indexOfAny(u8, line, "/\\") != null) return error.BadCorpusRow;
        const first = std.mem.indexOfScalar(u8, line, '\t') orelse return error.BadCorpusRow;
        const last = std.mem.lastIndexOfScalar(u8, line, '\t').?;
        const name = try std.fmt.allocPrint(a, "{s}-{s}", .{ line[0..first], line[last + 1 ..] });
        try packages.append(a, .{ .root = try path.join(a, &.{ src, name }), .base = src });
    }
    return true;
}

pub fn sysrootPlan(a: A, io: Io, dir: S) !Session.Plan {
    const previous = current;
    defer current = previous;
    current = .{ .io = io, .base = dir };
    var plan = try Session.sysroot(a, io, dir, Reader.read);
    plan.scoring = true;
    return plan;
}

fn record(out: *scoring.Report, group: ledger.Group, pkg: Package, r: *Result) !void {
    var root: ledger.Root = .{ .dir = pkg.root, .rows = r.rows };
    const planned = r.graph_ns != 0;
    root.cells.set(.graph, .{ .measured = true, .done = @intFromBool(planned), .total = 1, .ns = r.graph_ns, .instructions = r.graph_instructions });
    if (r.ns != 0) {
        root.cells.set(.lex, .{ .measured = true, .done = r.lexed, .total = r.sources });
        root.cells.set(.syntax, .{ .measured = true, .done = r.parsed, .total = r.sources });
        root.cells.set(.names, .{ .measured = true, .done = r.resolved, .total = r.total, .ns = r.ns, .instructions = r.instructions });
        root.cells.set(.items, .{ .measured = true, .done = r.answered, .total = r.definitions, .ns = r.query_ns, .instructions = r.query_instructions });
        root.cells.set(.bodies, .{ .measured = true, .done = r.bodies.done(), .total = r.bodies.total(), .ns = r.bodies.ns, .instructions = r.bodies.instructions });
        root.cells.set(.flow, .{ .measured = true, .done = r.flow.done(), .total = r.flow.total(), .ns = r.flow.ns, .instructions = r.flow.instructions });
        root.cells.set(.code, .{ .measured = true, .done = r.code.stats.count, .total = r.code.total, .ns = r.code.ns, .instructions = r.code.instructions });
    }
    const base = pkg.root;
    for (root.rows.bad.items) |*row| {
        if (row.file.len > base.len and std.mem.startsWith(u8, row.file, base) and path.isSep(row.file[base.len])) row.file = row.file[base.len + 1 ..];
    }
    try out.record(group, &root);
}

fn execute(io: Io, roots: []const S, top: usize, boundary: ?S, jobs: u32, unlocked: bool, stage: Stage, failures: bool, w: *Io.Writer, report: ?*scoring.Report, limit: usize) !u8 {
    if (roots.len == 0) return error.EmptyCorpus;
    var budget = items.Budget.init(std.heap.smp_allocator, 6_000_000_000);
    const backing = budget.allocator();
    var arena = std.heap.ArenaAllocator.init(backing);
    defer arena.deinit();
    const a = arena.allocator();
    var packages: std.ArrayList(Package) = .empty;
    var corpus: ?[]const u8 = null;
    {
        const dir = try Io.Dir.cwd().realPathFileAlloc(io, roots[roots.len - 1], a);
        if (stage != .check and try ranked(a, io, dir, limit, &packages)) corpus = dir;
    }
    const explicit = roots[0 .. roots.len - @as(usize, @intFromBool(corpus != null))];
    var base: ?S = if (boundary) |dir| try Io.Dir.cwd().realPathFileAlloc(io, dir, a) else null;
    if (stage != .check and base == null and explicit.len != 0) {
        const dir = try Io.Dir.cwd().realPathFileAlloc(io, explicit[0], a);
        if (try isVendored(a, io, dir)) base = dir else if (path.dirname(dir)) |parent| {
            if (try isVendored(a, io, parent)) base = parent;
        }
    }
    const vendored = if (base) |dir| try isVendored(a, io, dir) else false;
    const started = now();
    const graph_meter = Meter.start(.process);
    const shared = try a.create(names.Symbols);
    try shared.init(backing);
    defer shared.deinit();
    // Tests score only what they wrote.
    const dir_scripts: ?S = corpus orelse if (@import("builtin").is_test) null else try @import("graph.zig").defaultHome(a);
    var libraries: []const *const names.Crate = &.{};
    var prefix: ?*Database = null;
    var known: []const ?[]const u64 = &.{};
    const lease = try pool.acquirePool(io, jobs);
    defer lease.release();
    const whole: Team = .{ .pool = lease.pool };
    if (vendored or !@import("builtin").is_test) {
        const dir = if (vendored) base.? else try session_mod.pinned(a);
        const previous = current;
        defer current = previous;
        var plan = try sysrootPlan(a, io, dir);
        var replay = if (dir_scripts) |home| try scripts.Replay.open(a, io, home) else null;
        defer if (replay) |*r| r.close();
        if (replay) |*r| try r.outputs(a, &plan, .library);
        current = .{ .io = io, .base = dir, .outputs = if (replay) |r| r.store.home else null };
        const graph_ns = now() - started;
        const graph_instructions = graph_meter.spent();
        var front: Session = .{ .a = a, .symbols = shared, .libraries = &.{}, .lane = .init(backing) };
        defer front.lane.deinit();
        var requested: std.StringHashMapUnmanaged(void) = .empty;
        var all = corpus != null;
        if (vendored) for (explicit) |root| {
            const absolute = try Io.Dir.cwd().realPathFileAlloc(io, root, a);
            if (std.mem.eql(u8, absolute, dir)) all = true else try requested.put(a, absolute, {});
        };
        const units = plan.units;
        const results = try a.alloc(Result, units.len);
        var pkgs: std.ArrayList(Package) = .empty;
        const targets = try a.alloc(?*Result, units.len);
        @memset(targets, null);
        @memset(results, .{});
        const blocked = try a.alloc(bool, units.len);
        const scripted = try a.alloc(bool, units.len);
        @memset(blocked, false);
        @memset(scripted, false);
        // This thread takes part too, and leaves with no reader.
        const reader = current.?;
        const names_meter = Meter.start(.process);
        try plan.all(&front, lease.pool, Reader.read, Entry{ .reader = reader });
        const names_instructions = names_meter.spent();
        current = reader;
        while (plan.cursor < units.len) {
            const c = try plan.next(&front, Reader.read) orelse break;
            const elapsed = plan.ns[plan.cursor - 1];
            const unit = units[plan.cursor - 1];
            const index = plan.cursor - 1;
            scripted[index] = plan.missingOutput(index);
            for (unit.dependencies) |dep| {
                blocked[index] = blocked[index] or blocked[dep.unit];
                scripted[index] = scripted[index] or scripted[dep.unit];
            }
            const incomplete = blocked[index];
            blocked[index] = incomplete or c.faults().len != 0 or c.total != c.resolved;
            const selected = requested.remove(unit.package.dir);
            if (!all and !selected) continue;
            const r = &results[pkgs.items.len];
            try pkgs.append(a, .{ .root = unit.package.dir, .base = dir });
            if (report != null) try r.files(a, c);
            targets[@backingInt(c.options.id)] = r;
            r.ns = elapsed;
            r.bytes = c.bytes;
            r.resolved = c.resolved;
            r.total = c.total;
            if (scripted[index]) try r.whole(a, .names, .gap, "gap: build outputs");
            if (incomplete) try r.whole(a, .names, .blocked, "gap: incomplete dependency");
            r.show_sites = report == null and (stage == .items or stage == .names);
            try r.report(a, c);
            r.name_faults = r.counts.count();
        }
        if (requested.count() != 0) return error.OutsideDependencyPlan;
        libraries = front.crates.items;
        const sys = results[0..pkgs.items.len];
        if (stage != .names and stage != .check) {
            var keys = try Keys.init(a, libraries, &.{});
            for (0..libraries.len) |i| try keys.make(i);
            known = keys.made;
        }
        if (stage != .names) {
            const db = try a.create(Database);
            db.* = try front.queries(whole.size());
            if (report != null or (vendored and corpus == null)) {
                try items.score(&front, db, a, backing, targets[0..libraries.len], stage, whole, known);
            } else {
                var q = db.worker(a, 0);
                q.query_scratch = backing;
                defer @import("../rust/body/mod.zig").stored.release(&q);
                q.buildIndex() catch |err| switch (err) {
                    error.OutOfMemory => return err,
                    error.Reported, error.Cycle => if (!db.indexed) return error.IncompleteLibraryIndex,
                };
                if (corpus != null) try w.print("sysroot index: {d} faults, {d} unplaced impls outside root counts\n", .{ q.faults.items.len, db.index.unplaced.items.len });
            }
            prefix = db;
        }
        if (report) |out| for (pkgs.items, sys) |pkg, *r| {
            r.graph_ns = @max(1, graph_ns / sys.len);
            r.graph_instructions = graph_instructions / sys.len;
            // Units are read side by side, so only their sum is known.
            r.instructions = names_instructions / sys.len;
            try record(out, .sysroot, pkg, r);
        };
        if (vendored and corpus == null) return items.summarize(a, pkgs.items, sys, now() - started, if (stage == .names) 1 else whole.size(), stage, true, false, budget.exceeded(), top, failures, w);
    }
    if (stage == .check) {
        const root = try Io.Dir.cwd().realPathFileAlloc(io, roots[0], a);
        const dir = try @import("graph.zig").defaultHome(a);
        var lane: Lane = .{
            .stage = stage,
            .scratch = .init(backing),
            .keep = .init(backing),
            .registry = .init(backing),
            .team = whole,
            .libraries = libraries,
            .base = prefix,
            .cache = .{
                .a = a,
                .io = io,
                .src_dir = try path.join(a, &.{ dir, "src" }),
                .index_dir = try path.join(a, &.{ dir, "index" }),
            },
        };
        defer lane.scratch.deinit();
        defer lane.keep.deinit();
        defer lane.registry.deinit();
        var result: Result = .{};
        return lane.attempt(.{ .root = root, .base = root }, &result, .{}, w) catch |err| {
            try w.print("{s}: {s}\n", .{ lane.cache.?.last_missing orelse root, @errorName(err) });
            return 2;
        };
    }
    if (corpus == null) for (roots) |root| {
        try collect(a, io, root, &packages);
    };
    if (packages.items.len == 0) return error.EmptyCorpus;
    if (corpus == null) if (dir_scripts) |home| {
        // A published crate reads its dependencies, which lie beside it.
        const src = try path.join(a, &.{ home, "src" });
        for (packages.items) |*pkg| if ((Reader{ .io = io, .base = src }).contains(pkg.root)) {
            pkg.base = src;
        };
    };
    const lanes = try a.alloc(Lane, lease.pool.threadCount());
    for (lanes) |*lane| lane.* = .{ .stage = stage, .report = report, .scratch = .init(backing), .keep = .init(backing), .registry = .init(backing) };
    const dir = corpus orelse try @import("graph.zig").defaultHome(a);
    for (lanes) |*lane| {
        lane.unlocked = unlocked;
        // One package runs on the calling thread, so it may use the pool itself.
        lane.team = if (packages.items.len == 1) whole else .{};
        lane.libraries = libraries;
        lane.base = prefix;
        lane.keys = known;
        if (dir_scripts) |home| lane.scripts = try scripts.Replay.open(lane.keep.allocator(), io, home);
        lane.cache = .{ .a = lane.registry.allocator(), .io = io, .src_dir = if (corpus != null) packages.items[0].base else try path.join(a, &.{ dir, "src" }), .index_dir = try path.join(a, &.{ dir, "index" }) };
    }
    defer for (lanes) |*lane| {
        if (lane.scripts) |*replay| replay.close();
        lane.scratch.deinit();
        lane.keep.deinit();
        lane.registry.deinit();
    };
    const results = try a.alloc(Result, packages.items.len);
    const batch: Batch = .{ .io = io, .packages = packages.items, .results = results, .lanes = lanes };
    const start = now();
    lease.pool.parallelForSteal(results.len, &batch, Batch.work);
    const elapsed = now() - start;

    if (report) |out| for (packages.items, results) |pkg, *r| {
        if (r.failed) |err| try r.whole(a, if (r.graph_ns == 0) .graph else .names, .of(.of(err)), @errorName(err));
        try record(out, .corpus, pkg, r);
    };
    return items.summarize(a, packages.items, results, elapsed, lanes.len, stage, true, corpus != null, budget.exceeded(), top, failures, w);
}

test "rust.names ladder restricts module reads to the corpus" {
    const t = std.testing;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    try tmp.dir.createDirPath(t.io, "inside");
    try tmp.dir.writeFile(t.io, .{ .sub_path = "inside/lib.rs", .data = "mod a;" });
    try tmp.dir.writeFile(t.io, .{ .sub_path = "outside", .data = "" });
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const base = try tmp.dir.realPathFileAlloc(t.io, "inside", a);
    current = .{ .io = t.io, .base = base };
    defer current = null;
    try t.expectEqualStrings("mod a;", try Reader.read(a, try path.join(a, &.{ base, "lib.rs" })));
    try t.expectError(error.OutsideSourceRoot, Reader.read(a, try path.join(a, &.{ base, "..", "outside" })));
    try t.expectError(error.FileNotFound, Reader.read(a, try path.join(a, &.{ base, "missing.rs" })));
}

test "rust.builtin root compile errors alone request one docs.rs replan" {
    const t = std.testing;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    try tmp.dir.writeFile(t.io, .{ .sub_path = "top5000.tsv", .data = "first\t0\t0\t1.0.0\nsecond\t0\t0\t1.0.0\nthird\t0\t0\t1.0.0\n" });
    inline for (.{ "first", "second", "third" }, 0..) |name, i| {
        const dir = "src/" ++ name ++ "-1.0.0";
        try tmp.dir.createDirPath(t.io, dir ++ "/src");
        try tmp.dir.writeFile(t.io, .{ .sub_path = dir ++ "/Cargo.toml", .data = "[package]\nname='" ++ name ++ "'\nversion='1.0.0'\n[workspace]\n[features]\nextra=[]\n[package.metadata.docs.rs]\nfeatures=['extra']\n" });
        const condition = switch (i) {
            0 => "not(feature=\"extra\")",
            1 => "all()",
            2 => "feature=\"extra\"",
            else => unreachable,
        };
        try tmp.dir.writeFile(t.io, .{ .sub_path = dir ++ "/src/lib.rs", .data = "#[rustc_builtin_macro(compile_error)] macro_rules! stop {()=>{}}\n#[cfg(" ++ condition ++ ")] stop!(\"blocked\");\n" });
    }
    var out = Io.Writer.Allocating.init(a);
    const base = try tmp.dir.realPathFileAlloc(t.io, ".", a);
    try t.expectEqual(1, try run(a, t.io, &.{base}, 10, null, 1, true, true, &out.writer));
    try t.expect(std.mem.indexOf(u8, out.written(), "docs.rs features: 2 roots retried, 1 still blocked by compile_error") != null);
    try t.expect(std.mem.indexOf(u8, out.written(), "first-1.0.0 (docs.rs): resolved") != null);
    try t.expect(std.mem.indexOf(u8, out.written(), "second-1.0.0 (docs.rs): compile_error") != null);
    try t.expect(std.mem.indexOf(u8, out.written(), "  1 compile_error: blocked") != null);
}

test "rust.session directory and explicit workspace select the same dependency closure" {
    const t = std.testing;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    for ([_]S{ "vendor", "sysroot/src", "leaf/src", "extra/src" }) |dir| try tmp.dir.createDirPath(t.io, dir);
    try tmp.dir.writeFile(t.io, .{ .sub_path = "Cargo.toml", .data = "[workspace]\nmembers=['sysroot','leaf','extra']\n" });
    try tmp.dir.writeFile(t.io, .{ .sub_path = "Cargo.lock", .data = "version = 4\n[[package]]\nname = \"extra\"\nversion = \"1.0.0\"\n[[package]]\nname = \"leaf\"\nversion = \"1.0.0\"\n[[package]]\nname = \"sysroot\"\nversion = \"1.0.0\"\ndependencies = [\"leaf\"]\n" });
    try tmp.dir.writeFile(t.io, .{ .sub_path = "UPSTREAM", .data = "commit c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0\n" });
    inline for (.{ "sysroot", "leaf", "extra" }, 0..) |dir, i| {
        const extra = if (i == 0) "[dependencies]\nleaf={path='../leaf'}\n" else "";
        try tmp.dir.writeFile(t.io, .{ .sub_path = dir ++ "/Cargo.toml", .data = "[package]\nname='" ++ dir ++ "'\nversion='1.0.0'\nedition='2021'\n" ++ extra });
        try tmp.dir.writeFile(t.io, .{ .sub_path = dir ++ "/src/lib.rs", .data = switch (i) {
            0 => "pub fn identity(x:leaf::T)->leaf::T{x}",
            1 => "pub type T=u8;",
            else => "fn ignored(_:Missing){}",
        } });
    }
    const root = try tmp.dir.realPathFileAlloc(t.io, ".", a);
    for ([_]?S{ null, root }) |boundary| {
        var out = Io.Writer.Allocating.init(a);
        errdefer std.debug.print("{s}", .{out.written()});
        try t.expectEqual(0, try runStage(a, t.io, &.{root}, 5, boundary, 1, false, .items, true, &out.writer));
        try t.expect(std.mem.indexOf(u8, out.written(), "items: 2/2 crates complete, 4/4 known definitions answered") != null);
    }
    try tmp.dir.writeFile(t.io, .{ .sub_path = "sysroot/src/lib.rs", .data = "fn bad(_: Missing) {}" });
    var bad = Io.Writer.Allocating.init(a);
    try t.expectEqual(1, try runStage(a, t.io, &.{root}, 5, null, 1, false, .names, false, &bad.writer));
    try t.expect(std.mem.indexOf(u8, bad.written(), "lib.rs byte 10  ") != null);
}

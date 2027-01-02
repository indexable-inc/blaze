//! zig build ladder -- --rung=names <package|directory of packages>...
//! Pass the directory containing top5000.tsv to plan each root offline in download order.
//! For a ranked subset, copy the first rows of top5000.tsv and symlink src and index.
//! Names, items, bodies and flow load the pinned sysroot once. A library
//! workspace selects all reachable units. Subdirectories select individual
//! results from that same plan. --names-root can specify the workspace.
//! Planned roots reaching compile_error retry once with docs.rs features. So do roots that miss a name of their
//! own, but that attempt counts only when it finds every name. When a dependency reaches it,
//! the root also turns on its own features that request the dependency's docs.rs ones.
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

const Session = session_mod.Session;
const Plan = session_mod.Plan;
const items = @import("items.zig");
const ledger = @import("ledger.zig");
const sample = @import("sample.zig");
const Keys = @import("keys.zig").Keys;
const defs = @import("../rust/names/defs.zig");
const Rung = @import("mod.zig").Rung;
const Options = @import("mod.zig").Options;
const Team = @import("../fast/team.zig").Team;
const ArrayList = std.ArrayList;
const debug = std.debug;
const fmt = std.fmt;
const fs = std.fs;
const heap = std.heap;
const mem = std.mem;
pub const Package = struct {
    root: []const u8,
    /// Where its sources lie, with the corpus.
    base: []const u8,
    /// Of a project, whose plan says where the sources lie.
    planned: bool = false,
};

pub fn isVendored(a: A, io: Io, base: []const u8) !bool {
    if (!try files.hasFile(io, try path.join(a, &.{ base, "Cargo.lock" }))) return false;
    const info = Io.Dir.cwd().statFile(io, try path.join(
        a,
        &.{ base, "vendor" },
    ), .{ .follow_symlinks = false }) catch |err| switch (err) {
        error.FileNotFound => return false,
        else => return err,
    };
    return info.kind == .directory;
}

fn collect(a: A, io: Io, root: []const u8, packages: *ArrayList(Package)) !void {
    const base = try Io.Dir.cwd().realPathFileAlloc(io, root, a);
    var cache: graph.Cache = .{ .a = a, .io = io, .src_dir = "", .index_dir = "", .until = null };
    if (try graph.packagesIn(a, &cache, base)) |found| {
        for (found) |x| try packages.append(a, .{ .root = x.dir, .base = base, .planned = true });
        return;
    }
    const cargo = try path.join(a, &.{ base, "Cargo.toml" });
    if (try files.hasFile(io, cargo)) {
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
        if (!try files.hasFile(io, try path.join(a, &.{ child, "Cargo.toml" }))) continue;
        try packages.append(a, .{ .root = child, .base = base });
    }
    mem.sortUnstable(Package, packages.items[start..], {}, struct {
        fn before(_: void, x: Package, y: Package) bool {
            return mem.lessThan(u8, x.root, y.root);
        }
    }.before);
}

pub const no_outputs = "gap: build outputs";

fn label(buffer: *[256]u8, fault: defs.Fault) !S {
    const text = try fmt.bufPrint(buffer, "{t}: {s}", .{ fault.code, fault.text[0..@min(200, fault.text.len)] });
    for (text) |*ch| {
        if (ch.* < 32 or ch.* == 127) {
            ch.* = '?';
        }
    }
    return text;
}

pub const Result = struct {
    graph_ns: u64 = 0,
    graph_instructions: u64 = 0,
    name_faults: usize = 0,
    item_faults: usize = 0,
    roots: []const *const names.Crate = &.{},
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
    /// A file of the root itself says `compile_error!`, outside any macro that could have taken a wrong arm.
    refuses: bool = false,
    /// The root uses a name that is not there, and no missing output explains it.
    misses: bool = false,
    class: ledger.Class = .ours,
    /// Some crate of the plan, or the root, has no output of its build script.
    starved: bool = false,
    /// The root's features that turn on what a dependency with a compile error needs.
    requests: []const S = &.{},
    docs_retry: bool = false,
    show_sites: bool = false,
    sources: usize = 0,
    lexed: usize = 0,
    parsed: usize = 0,
    rows: ledger.Rows = .{},
    costs: ArrayList(ledger.Cost) = .empty,
    inputs: u64 = 0,
    /// Its row in the score that this one takes code rows over from.
    before: ?*const ledger.Root = null,
    /// See `ledger.Root`.
    built: u64 = 0,
    carried: bool = false,
    /// Where the forms of its code go, under this name.
    forms: ?struct { file: *sample.File, name: S } = null,
    without: S = "",
    needs: ledger.Needs = .initFill(&.{}),
    peak: u64 = 0,
    /// Where a scoring worker says which rung it is on.
    slot: ?*parts.Slot = null,
    /// Checked bodies and graphs of the crates above the library: made, and read from `--bodies`.
    made: u32 = 0,
    read: u32 = 0,
    sites: std.AutoHashMapUnmanaged(usize, S) = .empty,

    /// Whether it cannot be built with these features.
    fn stopped(self: *const Result) bool {
        return self.compile_error or self.requests.len != 0 and !self.starved;
    }

    pub fn enter(self: *const Result, rung: Rung) void {
        if (self.slot) |s| s.enter(rung);
    }

    /// What is wrong with the crate as a whole.
    pub fn whole(self: *Result, keep: A, rung: Rung, mark: ledger.Mark, reason: S) !void {
        try self.count(keep, reason);
        try self.rows.bad.append(keep, .{
            .key = std.hash.Wyhash.hash(0, reason),
            .rung = rung,
            .mark = mark,
            .reason = try keep.dupe(u8, reason),
        });
    }

    fn at(
        self: *Result,
        keep: A,
        rung: Rung,
        mark: ledger.Mark,
        reason: S,
        c: *const names.Crate,
        place: defs.Place,
        token: ?u32,
    ) !void {
        try self.placed(keep, "", rung, mark, reason, c, place, token);
    }

    fn placed(
        self: *Result,
        keep: A,
        crate: S,
        rung: Rung,
        mark: ledger.Mark,
        reason: S,
        c: *const names.Crate,
        place: defs.Place,
        token: ?u32,
    ) !void {
        const x = try @import("bodies.zig").excerpt(c, place, token, .{ .path = c.options.file });
        const file = try keep.dupe(u8, x.path);
        try self.rows.bad.append(keep, .{
            .key = std.hash.Wyhash.hash(std.hash.Wyhash.hash(0, reason), file),
            .rung = rung,
            .mark = mark,
            .path = try keep.dupe(u8, crate),
            .reason = try keep.dupe(u8, reason),
            .file = file,
            .line = x.line,
            .detail = try keep.dupe(u8, x.text[0..@min(x.text.len, 120)]),
        });
    }

    /// A crate that this one needs is not whole. `lack` is why that crate can miss names. The row has the first cause
    /// in the words of that crate's own row, so that the plan counts both as one. A crate without a script's output has
    /// other faults for want of it.
    fn waits(self: *Result, keep: A, crate: S, c: *const names.Crate, lack: ?Lack, outputs_missing: bool) !void {
        var buffer: [256]u8 = undefined;
        const fault: ?defs.Fault = if (outputs_missing) null else for (c.faults()) |f| {
            if (lack == null or !missesName(f)) break f;
        } else null;
        // Every fault follows from the lack, which has a row.
        if (fault == null and !outputs_missing and c.faults().len != 0) return;
        const cause = if (outputs_missing)
            no_outputs
        else if (fault) |f|
            try label(&buffer, f)
        else if (c.total != c.resolved)
            "gap: a path without a fault"
        else
            return;
        const reason = try fmt.allocPrint(keep, "blocked by names: {s}", .{cause});
        try self.count(keep, reason);
        const place: defs.Place, const token: ?u32 = if (fault) |f|
            .{ f.place, @backingInt(f.token) }
        else
            .{ .{ .buffer = @fromBackingInt(0), .node = .none }, 0 };
        try self.placed(keep, crate, .names, .blocked, reason, c, place, token);
    }

    fn sourcesOf(self: *Result, keep: A, c: *const names.Crate) !void {
        for (c.sources(), 0..) |*src, i| {
            if (src.from != .file) continue;
            self.sources += 1;
            const buffer: defs.Place = .{ .buffer = @fromBackingInt(@as(u32, @intCast(i))), .node = .none };
            if (mem.indexOfScalar(@import("../rust/syntax/tokens.zig").Tag, src.tokens.tags, .invalid)) |token| {
                try self.at(keep, .lex, .wrong, "invalid token", c, buffer, @intCast(token));
                continue;
            }
            self.lexed += 1;
            if (src.tree.faults().len == 0) self.parsed += 1 else {
                const err = src.tree.faults()[0];
                try self.at(keep, .syntax, .wrong, err.message, c, buffer, @backingInt(err.token));
            }
        }
    }

    pub fn countAt(self: *Result, keep: A, key: S, c: *const names.Crate, place: defs.Place, token: ?u32) !void {
        const index = self.counts.count();
        try self.count(keep, key);
        if (!self.show_sites or index == self.counts.count()) return;
        const x = try @import("bodies.zig").excerpt(c, place, token, .{});
        if (x.text.len == 0) return;
        const site = try fmt.allocPrint(keep, "{s} byte {d}  {s}", .{ x.path, x.offset, x.text });
        for (site) |*ch| {
            if (ch.* < 32 or ch.* == 127) {
                ch.* = '?';
            }
        }
        try self.sites.put(keep, index, site);
    }

    pub fn count(self: *Result, keep: A, key: []const u8) !void {
        if (self.counts.getPtr(key)) |n| {
            n.* += 1;
        } else try self.counts.put(keep, try keep.dupe(u8, key), 1);
    }

    /// Adds what one lane measured of this package's bodies.
    pub fn join(self: *Result, keep: A, part: *const Result) !void {
        try self.bodies.join(keep, &part.bodies);
        self.flow.add(part.flow);
        try self.rows.copy(keep, &part.rows);
        for (part.costs.items) |cost| {
            var own = cost;
            own.path = try keep.dupe(u8, cost.path);
            own.file = try keep.dupe(u8, cost.file);
            try self.costs.append(keep, own);
        }
        for (part.counts.keys(), part.counts.values()) |key, n| {
            if (self.counts.getPtr(key)) |old| old.* += n else try self.counts.put(keep, try keep.dupe(u8, key), n);
        }
    }

    /// A name that is not found while some macro has no output is no fault yet: that output can hold it.
    fn report(self: *Result, keep: A, c: *const names.Crate, lack: ?Lack, unit: usize) !void {
        self.definitions += c.rows.len;
        for (c.faults()) |fault| {
            if (fault.code == .compile_error) self.compile_error = true;
            if (lack) |l| if (l.explains(unit, fault)) continue;
            if (missesName(fault)) self.misses = true;
            if (fault.code == .compile_error and c.sources()[@backingInt(fault.place.buffer)].from == .file) {
                // A procedural macro that reports an error has this code too.
                const x = try @import("bodies.zig").excerpt(c, fault.place, @backingInt(fault.token), .{});
                if (mem.indexOf(u8, x.text, "compile_error!") != null) self.refuses = true;
            }
            var buffer: [256]u8 = undefined;
            const text = try label(&buffer, fault);
            try self.countAt(keep, text, c, fault.place, @backingInt(fault.token));
            try self.at(keep, .names, .of(fault.code.state()), text, c, fault.place, @backingInt(fault.token));
        }
        // After the rows of the gaps themselves, which show the place to look at.
        if (lack) |l| {
            for (c.faults()) |fault| {
                if (!l.explains(unit, fault)) continue;
                var buffer: [256]u8 = undefined;
                const text = try fmt.allocPrint(
                    keep,
                    "blocked by names: {s}",
                    .{if (l.fault) |f| try label(&buffer, f) else no_outputs},
                );
                try self.countAt(keep, text, c, fault.place, @backingInt(fault.token));
                // A row about the crate itself names no other crate.
                try self.placed(
                    keep,
                    if (l.unit == unit) "" else l.crate,
                    .names,
                    .blocked,
                    text,
                    c,
                    fault.place,
                    @backingInt(fault.token),
                );
            }
        }
        if (self.counts.count() == 0 and self.total != self.resolved) return error.UnreportedPath;
    }
};

const Database = session_mod.Database;
const Arena = @import("../fast/arena.zig");
const Lane = struct {
    library: ?*const Library = null,
    scratch: Arena,
    keep: Arena,
    /// Holds `scripts` for the whole run.
    outputs: Arena,
    registry: Arena,
    cache: ?graph.Cache = null,
    /// Keys of the library's crates, which every root shares.
    keys: []const ?[]const u64 = &.{},
    faces: ?*Faces = null,
    unlocked: bool = false,
    target: S,
    /// Counts what the arenas hold, in a scoring worker.
    budget: ?*Budget = null,
    team: Team = .{},
    /// What other lanes built too. Null when there is one crate to score.
    held: ?Shared.Held = null,
    /// The inputs with which the next crate need not run.
    unless: u64 = 0,
    scripts: ?Replay = null,
    stage: Stage,
    part: ?*parts.Part = null,
    store: ?*stored.Store = null,
    kept: ?*stored.Kept = null,
    answers: ?*carry.Answers = null,
    before: ?*const ledger.Table = null,
    forms: ?*sample.File = null,

    /// After a crate that got no memory, which can have stopped halfway in any of these.
    fn empty(l: *Lane) void {
        l.scratch.reset(0);
        l.keep.reset(0);
        l.forget();
    }

    fn forget(l: *Lane) void {
        const cache = &l.cache.?;
        l.registry.reset(0);
        cache.* = .{
            .until = cache.until,
            .a = l.registry.allocator(),
            .io = cache.io,
            .src_dir = cache.src_dir,
            .index_dir = cache.index_dir,
            .together = cache.together,
        };
    }

    fn planned(l: *Lane, pkg: Package, r: *Result) !void {
        const cache = &l.cache.?;
        if (l.registry.capacity() > 64 << 20) l.forget();
        // The score of the corpus takes its newest versions, and macro programs exist for those: a
        // run of one of its crates asks the same question, and not its own lockfile's.
        const own = mem.startsWith(u8, pkg.root, cache.src_dir) and
            pkg.root.len > cache.src_dir.len and
            pkg.root[cache.src_dir.len] == '/';
        const defaults: graph.Options = .{
            .use_lock = !l.unlocked and !own,
            .host = graph.machine,
            .target = l.target,
        };
        r.show_sites = l.part == null and (l.stage == .items or l.stage == .names);
        var other: ?graph.Options = null;
        try l.attempt(pkg, r, defaults, .{ .first = &other });
        const opts = other orelse return;
        const stopped = r.stopped();
        var retry: Result = .{ .docs_retry = true, .slot = r.slot, .show_sites = r.show_sites };
        const inputs = r.inputs;
        r.docs_retry = stopped;
        l.unless = 0;
        const better = if (l.attempt(pkg, &retry, opts, .{ .second = .{ .stopped = stopped, .starved = r.starved } }))
            retry.class != .tried_features or stopped
        else |err| failed: {
            if (stopped or err == error.OutOfMemory) return err;
            break :failed false;
        };
        if (!better) {
            // Only features differ between the two. A name that both lack is not a matter of features.
            retry = .{ .slot = r.slot, .show_sites = r.show_sites, .class = .tried_features };
            if (l.stage != .names) try l.attempt(pkg, &retry, defaults, .last) else {
                r.class = .tried_features;
                return;
            }
        }
        // The first attempt decides whether there is this one.
        retry.inputs = inputs;
        r.* = retry;
    }

    /// Which of the plans of a root one is. All that chooses between them is known once names are, so the rungs after
    /// that, most of the work, run for one of them.
    const Plans = union(enum) {
        /// With the defaults. Stops after names when others are worth a try, and leaves them here.
        first: *?graph.Options,
        /// Stops after names when it is no better than the first, of which these are.
        second: struct { stopped: bool, starved: bool },
        last,
    };

    fn requests(l: *Lane, plan: *const Plan, roots: []const usize, defaults: graph.Options) ![]const S {
        const a = l.scratch.allocator();
        var stops: ArrayList(Stop) = .empty;
        for (plan.built, 0..) |built, i| {
            const c = built orelse continue;
            if (plan.missingOutput(i)) {
                try stops.append(a, .{ .unit = i, .script = true });
                continue;
            }
            if (mem.findScalar(usize, roots, i) != null) continue;
            for (c.faults()) |f| {
                if (f.code == .compile_error) break;
            } else continue;
            try stops.append(a, .{ .unit = i, .script = false });
        }
        return featuresFor(a, &l.cache.?, plan.units, roots, stops.items, defaults);
    }

    fn measure(lane: *Lane, pkg: Package, result: *Result) void {
        lane.scratch.reset(8 << 20);
        if (lane.held) |*h| h.release();
        // What the crate before it had is given back by now.
        if (lane.budget) |b| b.begin(result.slot.?.crate);
        lane.planned(pkg, result) catch |err| {
            if (err == error.MissingRegistrySource and lane.cache.?.last_missing != null) {
                const keep = lane.keep.allocator();
                const key = fmt.allocPrint(
                    keep,
                    "MissingRegistrySource {s}",
                    .{path.basename(lane.cache.?.last_missing.?)},
                ) catch {
                    result.failed = error.OutOfMemory;
                    return;
                };
                result.whole(keep, .graph, .gap, key) catch {
                    result.failed = error.OutOfMemory;
                };
            } else result.failed = err;
        };
        if (lane.part != null) {
            for (result.roots) |c| {
                result.sourcesOf(lane.keep.allocator(), c) catch |err| {
                    result.failed = err;
                };
            }
        }
        result.roots = &.{};
    }

    fn attempt(l: *Lane, pkg: Package, r: *Result, opts: graph.Options, which: Plans) !void {
        const a = l.scratch.allocator();
        const keep = l.keep.allocator();
        var p = try project.Package.open(a, l.library, &l.cache.?, if (l.scripts) |*s| .{ .stored = s } else null, .{
            .dir = pkg.root,
            .backing = l.scratch.child_allocator,
            .roots = if (pkg.planned) &.{} else &.{ pkg.base, l.cache.?.src_dir },
            .goal = .main,
            .graph = opts,
            .pool = l.team.pool,
            .held = if (l.held) |*h| h else null,
            .faces = l.faces,
            .unless = l.unless,
        });
        defer p.release();
        r.inputs = p.inputs;
        var lacks_libraries = Io.Writer.Allocating.init(keep);
        for (try p.without(a), 0..) |lack, i| {
            try lacks_libraries.writer.print("{s}{s} ({s})", .{ if (i == 0) "" else ", ", lack.library, lack.crate });
        }
        r.without = lacks_libraries.written();
        r.enter(.names);
        r.graph_ns = p.graph_ns;
        r.graph_instructions = p.graph_instructions;
        if (l.library) |library| {
            const plan = &library.plan.?;
            const starved = try wanting(a, plan);
            const lacks = try lacking(a, plan);
            var names_needed: ArrayList(S) = .empty;
            for (plan.units, plan.built, 0..) |unit, built, i| {
                const c = built orelse continue;
                // `core` alone for a crate that asks for no more.
                const loaded = for (p.plan.built) |user| {
                    if (user) |u| if (u.loads(c.options.id)) break true;
                } else false;
                if (!loaded) continue;
                try names_needed.append(keep, try keep.dupe(u8, path.basename(unit.package.dir)));
                if (!starved[i]) try r.waits(keep, unit.package.name, c, lacks[i], plan.missingOutput(i));
            }
            r.needs.set(.sysroot, names_needed.items);
        } else for (p.front.libraries) |lib| try r.waits(keep, lib.options.name, lib, null, false);
        r.needs.set(.corpus, try packagesOf(keep, &p.plan, pkg.root));
        const starved = try wanting(a, &p.plan);
        const lacks = try lacking(a, &p.plan);
        for (p.plan.built, 0..) |built, i| {
            const c = built orelse continue;
            const missing = p.plan.missingOutput(i);
            if (mem.findScalar(usize, p.roots, i) == null) {
                if (!starved[i]) try r.waits(keep, path.basename(p.plan.units[i].package.dir), c, lacks[i], missing);
            } else if (missing and i == p.roots[0]) try r.whole(keep, .names, .gap, no_outputs);
        }
        const roots = try a.alloc(*const names.Crate, p.roots.len);
        for (roots, p.roots) |*root, i| {
            const c = p.plan.built[i].?;
            root.* = c;
            r.ns += p.plan.ns[i];
            r.instructions += p.plan.instructions[i];
            r.bytes += c.bytes;
            r.resolved += c.resolved;
            r.total += c.total;
            try r.report(keep, c, lacks[i], i);
        }
        for (p.plan.built, 0..) |built, i| r.starved = r.starved or built != null and p.plan.missingOutput(i);
        if (!r.docs_retry) r.requests = try l.requests(&p.plan, p.roots, opts);
        r.name_faults = r.counts.count();
        r.roots = roots;
        switch (which) {
            .first => |other| if (r.stopped() or r.misses or r.starved) {
                other.* = try otherwise(a, &l.cache.?, pkg.root, r.requests, opts);
                if (other.* != null) return;
            },
            .second => |first| {
                r.class = if (r.name_faults != 0 or r.starved)
                    .tried_features
                else if (first.starved)
                    .script_features
                else
                    .other_features;
                if (!first.stopped and r.class == .tried_features) return;
            },
            .last => {},
        }
        if (l.stage == .names) return;
        const targets = try a.alloc(?*Result, p.front.crates.items.len);
        @memset(targets, null);
        for (roots) |c| targets[@backingInt(c.options.id)] = r;
        if (l.store) |s| {
            for (roots) |c| {
                try stored.compare(
                    s,
                    a,
                    l.scratch.child_allocator,
                    &p,
                    path.basename(pkg.root),
                    l.library.?.front.crates.items.len,
                    c,
                    l.target,
                    l.team,
                );
            }
            return;
        }
        const watch = if (l.answers) |s|
            try s.watch(a, &p.plan, p.keys, p.front.crates.items, l.library.?.front.crates.items.len)
        else
            null;
        if (l.forms) |f| r.forms = .{ .file = f, .name = path.basename(pkg.root) };
        if (watch) |x| {
            p.front.above = &x.above;
            r.built = x.token(targets, r);
            if (l.before) |all| r.before = all.getPtrConst(.corpus).getPtr(path.basename(pkg.root));
        }
        var db = try p.front.queries(l.team.size());
        const judged = try a.alloc(bool, targets.len);
        const opens = if (depthOf(l.stage)) |depth| depth.opens() else false;
        for (targets, judged) |target, *one| one.* = target != null and opens;
        var programs: u32 = 0;
        for (targets) |target| programs += @intFromBool(target != null);
        var waiting: @TypeOf(db.passing.?).Memory = .init(l.scratch.child_allocator);
        defer waiting.deinit();
        db.passing = .{ .until = .{ .readers = .{ .memory = &waiting, .judged = judged, .programs = programs } } };
        const backing = l.scratch.child_allocator;
        var bodies: ?@import("../project/bodies.zig").Bodies = if (l.kept == null or depthOf(l.stage) == null)
            null
        else
            try l.kept.?.open(a, backing, &p, &db, l.library.?.front.crates.items.len, l.team);
        defer if (bodies) |*b| b.close();
        try items.score(&p.front, &db, keep, backing, targets, l.stage, l.target, l.team, l.keys, watch);
        if (bodies) |*b| try l.kept.?.keep(backing, b, l.team);
        r.made = db.memo.bodies.load(.monotonic);
        r.read = db.memo.read.load(.monotonic);
        if (r.slot) |slot| {
            slot.made += r.made;
            slot.read += r.read;
            if (r.carried) {
                slot.carried += r.code.total;
                slot.saved += r.code.instructions;
            } else slot.instances += r.code.total;
        }
    }
};

/// A crate that does not build with its defaults. `script`: because its build script gave no output.
pub const Stop = struct { unit: usize, script: bool };

/// By these names a crate builds the library that it binds from its own sources, and asks the system for none.
const from_source = [_]S{ "vendored", "bundled" };

/// The features of the roots that turn on what a stopped crate needs: those with which docs.rs builds it, or its
/// library built from source.
pub fn featuresFor(
    a: A,
    cache: *graph.Cache,
    units: []const graph.Unit,
    roots: []const usize,
    stops: []const Stop,
    defaults: graph.Options,
) ![]const S {
    var found: std.StringArrayHashMapUnmanaged(void) = .empty;
    for (stops) |stop| {
        const package = units[stop.unit].package;
        var wanted: ArrayList(S) = .empty;
        // The root's own are in `otherwise`.
        if (mem.findScalar(usize, roots, stop.unit) == null) {
            if (try documented(a, cache, package.dir, package, defaults)) |docs| {
                try wanted.appendSlice(a, docs.features);
            }
        }
        if (stop.script) {
            for (from_source) |name| {
                for (package.features) |f| if (mem.eql(u8, f.name, name)) try wanted.append(a, name);
            }
        }
        if (wanted.items.len == 0) continue;
        var search: Requests = .{ .a = a, .units = units, .stopped = stop.unit, .wanted = wanted.items };
        for (roots) |root| {
            for (units[root].package.features) |feature| {
                if (try search.reaches(root, feature.name)) try found.put(a, feature.name, {});
            }
        }
    }
    return found.keys();
}

/// The second plan of a root that does not build with its defaults: as docs.rs builds it, and with `requests`.
pub fn otherwise(a: A, cache: *graph.Cache, root: S, requests: []const S, defaults: graph.Options) !?graph.Options {
    // A project has no other features to try.
    if (try graph.locateProject(a, cache, root) != null) return null;
    const docs = try documented(a, cache, root, try cache.readPublished(root), defaults);
    if (docs == null and requests.len == 0) return null;
    var opts = docs orelse defaults;
    opts.features = try mem.concat(a, S, &.{ opts.features, requests });
    return opts;
}

/// How docs.rs builds the package in `dir`, when not with its defaults.
pub fn documented(
    a: A,
    cache: *graph.Cache,
    dir: S,
    published: @import("../rust/package/model.zig").Package,
    defaults: graph.Options,
) !?graph.Options {
    const reader: files.Reader = .{ .io = cache.io, .roots = &.{ dir, cache.src_dir } };
    const file = try reader.canonical(a, try path.join(a, &.{ dir, "Cargo.toml" }));
    const doc = try Io.Dir.cwd().readFileAlloc(cache.io, file, a, .limited(16 << 20));
    return @import("graph.zig").docsOptions(a, doc, published, defaults);
}

/// Which features of a crate turn on a wanted one of the dependency that stopped.
const Requests = struct {
    a: A,
    units: []const graph.Unit,
    stopped: usize,
    wanted: []const S,
    seen: std.StringHashMapUnmanaged(bool) = .empty,

    fn reaches(s: *Requests, unit: usize, feature: S) !bool {
        if (unit == s.stopped) for (s.wanted) |w| if (mem.eql(u8, w, feature)) return true;
        const slot = try s.seen.getOrPut(s.a, try fmt.allocPrint(s.a, "{d}/{s}", .{ unit, feature }));
        // A feature that waits for itself adds nothing.
        if (slot.found_existing) return slot.value_ptr.*;
        slot.value_ptr.* = false;
        const key = slot.key_ptr.*;
        const package = s.units[unit].package;
        const values = for (package.features) |f| {
            if (mem.eql(u8, f.name, feature)) break f.values;
        } else return false;
        for (values) |value| {
            const found = if (mem.indexOfScalar(u8, value, '/')) |cut|
                try s.dependency(unit, mem.trimEnd(u8, value[0..cut], "?"), value[cut + 1 ..])
            else
                try s.reaches(unit, value);
            if (!found) continue;
            try s.seen.put(s.a, key, true);
            return true;
        }
        return false;
    }

    fn dependency(s: *Requests, unit: usize, name: S, feature: S) anyerror!bool {
        for (s.units[unit].package.deps) |dep| {
            if (!mem.eql(u8, dep.name, name)) continue;
            for (s.units[unit].dependencies) |edge| {
                if (mem.eql(u8, s.units[edge.unit].package.name, dep.package) and try s.reaches(edge.unit, feature)) {
                    return true;
                }
            }
        }
        return false;
    }
};

/// The packages of a plan by the names that they have in a ledger, without the one in `root`.
fn packagesOf(keep: A, plan: *const Plan, root: S) ![]const S {
    var found: std.StringArrayHashMapUnmanaged(void) = .empty;
    const own = path.basename(root);
    for (plan.units, plan.built) |unit, built| {
        const name = path.basename(unit.package.dir);
        if (built == null or mem.eql(u8, name, own) or found.contains(name)) continue;
        try found.put(keep, try keep.dupe(u8, name), {});
    }
    return found.keys();
}

/// The crates that need one without its script's output. Their faults may be for want of it, and
/// that crate has a row, so they are not named as a cause.
fn wanting(a: A, plan: *const Plan) ![]const bool {
    const out = try a.alloc(bool, plan.units.len);
    for (plan.units, out, 0..) |unit, *needs, i| {
        needs.* = for (unit.dependencies) |dep| {
            debug.assert(dep.unit < i);
            if (out[dep.unit] or plan.built[dep.unit] != null and plan.missingOutput(dep.unit)) break true;
        } else false;
    }
    for (out, 0..) |*needs, i| {
        if (plan.missingOutput(i)) {
            needs.* = false;
        }
    }
    return out;
}

/// Why a crate can miss names: a macro call or an import without a result, or a script without its
/// output (no `fault`), in the crate itself or else in one that it needs.
const Lack = struct {
    unit: usize,
    crate: S,
    fault: ?defs.Fault,

    /// Whether `f` of the crate `unit` can be for want of this. A script also gives its own crate variables,
    /// files, and the cfgs without which it can refuse to build.
    fn explains(l: Lack, unit: usize, f: defs.Fault) bool {
        if (missesName(f)) return true;
        if (l.fault != null or l.unit != unit) return false;
        return switch (f.code) {
            .compile_error, .missing_file, .missing_env => true,
            else => false,
        };
    }
};

fn missesName(f: defs.Fault) bool {
    return switch (f.code) {
        .unresolved_import, .unresolved_path, .unresolved_unstable, .unresolved_macro => true,
        .syntax,
        .outer_parameter,
        .outer_label,
        .outer_local,
        .constant_local,
        .later_parameter,
        .generic_operation,
        .generic_discriminant,
        .shadowed,
        .no_module,
        .unrelated_module,
        .dependent_parameter,
        .module_arguments,
        .needless_visibility,
        .parameter_pattern,
        .dotted_range,
        .lifetime_name,
        .no_rule_matched,
        .ambiguous,
        .private,
        .duplicate,
        .missing_file,
        .refused_file,
        .recursion_limit,
        .invalid_attribute,
        .malformed_attribute,
        .attribute_arguments,
        .attribute_count,
        .attribute_twice,
        .attribute_alignment,
        .attribute_reason,
        .attribute_since,
        .attribute_feature,
        .compile_error,
        .feature_gate,
        .missing_library,
        .missing_env,
        .gap,
        => false,
    };
}

fn lacking(a: A, plan: *const Plan) ![]const ?Lack {
    const out = try a.alloc(?Lack, plan.units.len);
    for (plan.units, out, 0..) |unit, *lack, i| {
        lack.* = null;
        const c = plan.built[i] orelse continue;
        const crate = path.basename(unit.package.dir);
        if (plan.missingOutput(i)) {
            lack.* = .{ .unit = i, .crate = crate, .fault = null };
            continue;
        }
        lack.* = for (c.faults()) |f| {
            if (f.code == .gap) break .{ .unit = i, .crate = crate, .fault = f };
        } else for (unit.dependencies) |dep| {
            // What a macro crate lacks shows at the calls of its macros.
            if (plan.units[dep.unit].target.kind != .proc_macro) if (out[dep.unit]) |l| break l;
        } else null;
    }
    return out;
}

const Batch = struct {
    io: Io,
    packages: []const Package,
    results: []Result,
    lanes: []Lane,

    fn work(self: *const Batch, i: usize, worker: *pool.WorkerCtx) void {
        const lane = &self.lanes[worker.worker_id];
        const result = &self.results[i];
        result.* = .{};
        const part = lane.part orelse return lane.measure(self.packages[i], result);
        if (part.drain.load(.monotonic)) return;
        const slot = &part.slots[worker.worker_id];
        slot.beginCrate(i);
        defer slot.end();
        result.slot = slot;
        lane.unless = part.unless[i];
        lane.measure(self.packages[i], result);
        if (slot.late() and lane.budget.?.exceeded()) {
            // Whatever it says is for want of memory.
            lane.budget.?.begin(0);
            lane.empty();
            result.* = .{ .slot = slot };
            const row = parts.overtime(lane.keep.allocator(), slot.at(), part.limit / 1_000_000_000) catch |e|
                return part.fail(e);
            result.rows.bad.append(lane.keep.allocator(), row) catch |e| return part.fail(e);
        }
        if (result.failed) |err| {
            if (err == error.Unchanged) {
                var same: ledger.Root = .{ .dir = self.packages[i].root, .age = 1 };
                return part.record(.corpus, &same) catch |e| part.fail(e);
            } else if (err == error.OutOfMemory) {
                // The lane is full, and the row needs some.
                lane.empty();
                result.* = .{ .slot = slot };
                result.whole(lane.keep.allocator(), slot.at(), .gap, "memory") catch |e| return part.fail(e);
            }
        }
        result.peak = lane.budget.?.peak();
        record(lane.keep.allocator(), part, .corpus, self.packages[i], result) catch |err| part.fail(err);
        // The journal has it all.
        result.* = .{};
        lane.keep.reset(8 << 20);
    }
};

const parts = @import("parts.zig");
const together_mod = @import("together.zig");
const stored = @import("stored.zig");
const carry = @import("carry.zig");
const Budget = @import("../fast/budget.zig").Budget;
const Faces = @import("../project/faces.zig").Faces;
const Shared = @import("../project/shared.zig").Shared;
const session_mod = @import("../rust/session.zig");
const files = @import("../project/files.zig");
const Library = @import("../project/library.zig").Library;
const Replay = @import("../project/replay.zig").Replay;
const project = @import("../project/package.zig");
/// Where a score stops. Each has all before it: a body that types can stand on an item that is wrong, and code is made
/// only of what something instantiates. `twice` is `code` that also makes every shared instance in its program and
/// refuses a difference.
pub const Stage = enum { names, items, bodies, flow, code, twice };
const S = []const u8;

/// With `opts.stored` see stored.zig: the directory with the files, which a second run finds full.
pub fn runStage(_: A, io: Io, roots: []const S, opts: Options, stage: Stage, w: *Io.Writer) !u8 {
    return execute(io, roots, opts, stage, w, null);
}

/// Scores what a parent asked for in `dir`.
pub fn work(a: A, io: Io, corpus: S, dir: S, jobs: u32, stage: Stage, opts: Options) !u8 {
    var part = try parts.Part.open(a, io, dir, stage);
    const watch = try std.Thread.spawn(.{}, parts.Part.watch, .{&part});
    defer {
        part.finished.store(true, .release);
        watch.join();
    }
    var buffer: [512]u8 = undefined;
    var discard = Io.Writer.Discarding.init(&buffer);
    _ = try execute(
        io,
        &.{corpus},
        .{
            .top = 0,
            .jobs = jobs,
            .unlocked = true,
            .target = opts.target,
            .bodies = opts.bodies,
            .seed_only = opts.seed_only,
            .together = opts.together,
            .from = opts.from,
            .forms = opts.forms,
        },
        stage,
        &discard.writer,
        &part,
    );
    if (part.failed) |err| return err;
    return 0;
}

/// The exit code when no crate got as far as a plan, so that a run without a verdict cannot look like one.
pub const nothing_checked: u8 = 2;

/// How far a score at `stage` checks each body. Null: it checks none one by one.
pub fn depthOf(stage: Stage) ?@import("../rust/check.zig").Depth {
    if (covers(stage, .code)) return .graph;
    if (covers(stage, .flow)) return .flow;
    return if (covers(stage, .bodies)) .types else null;
}

/// Whether a score that stops at `stage` measures `rung`.
pub fn covers(stage: Stage, rung: Rung) bool {
    const first: Stage = switch (rung) {
        .graph, .lex, .syntax, .names => .names,
        .items => .items,
        .bodies => .bodies,
        .flow => .flow,
        .code => .code,
        .run, .reject, .tests => return false,
    };
    return @backingInt(stage) >= @backingInt(first);
}

/// Appends the first rows of DIR/top5000.tsv. False when DIR has none.
pub fn ranked(a: A, io: Io, dir: S, limit: usize, packages: *ArrayList(Package)) !bool {
    const tsv = try path.join(a, &.{ dir, "top5000.tsv" });
    if (!try files.hasFile(io, tsv)) return false;
    const src = try Io.Dir.cwd().realPathFileAlloc(io, try path.join(a, &.{ dir, "src" }), a);
    const rows = try Io.Dir.cwd().readFileAlloc(io, tsv, a, .limited(16 << 20));
    var lines = mem.tokenizeAny(u8, rows, "\r\n");
    while (lines.next()) |line| {
        if (packages.items.len == limit) break;
        if (mem.indexOfAny(u8, line, "/\\") != null) return error.BadCorpusRow;
        const first = mem.indexOfScalar(u8, line, '\t') orelse return error.BadCorpusRow;
        const last = mem.lastIndexOfScalar(u8, line, '\t').?;
        const name = try fmt.allocPrint(a, "{s}-{s}", .{ line[0..first], line[last + 1 ..] });
        try packages.append(a, .{ .root = try path.join(a, &.{ src, name }), .base = src });
    }
    return true;
}

fn record(a: A, part: *parts.Part, group: ledger.Group, pkg: Package, r: *Result) !void {
    if (r.failed) |err| try r.whole(a, if (r.graph_ns == 0) .graph else .names, .of(.of(err)), @errorName(err));
    var root: ledger.Root = .{
        .dir = pkg.root,
        .rows = r.rows,
        .costs = r.costs,
        .peak = r.peak,
        .inputs = r.inputs,
        .built = if (r.failed != null or r.code.offered != 0 or r.code.panicking != 0) 0 else r.built,
        .without = r.without,
        .needs = r.needs,
        .class = r.class,
    };
    if (r.refuses) {
        // A gap can be why the source got there.
        root.class = for (r.rows.bad.items) |row| {
            if (row.mark == .gap and (row.rung == .graph or row.rung == .names)) break r.class;
        } else .source;
    }
    // Such a name can also be there once a gap is closed or a script has run, and then other rows say so.
    var toolchain = false;
    for (r.rows.bad.items) |row| {
        if (row.rung != .graph and row.rung != .names) continue;
        toolchain = mem.startsWith(u8, row.reason, @tagName(defs.Code.unresolved_unstable) ++ ": ");
        if (!toolchain) break;
    }
    if (toolchain and group == .corpus) root.class = .toolchain;
    root.cells.set(.graph, .{
        .measured = true,
        .done = @intFromBool(r.graph_ns != 0),
        .total = 1,
        .ns = r.graph_ns,
        .instructions = r.graph_instructions,
    });
    if (r.ns != 0) {
        for (std.enums.values(Rung)) |rung| {
            if (!covers(part.stage, rung)) continue;
            root.cells.set(rung, switch (rung) {
                .graph => continue,
                .lex => .{ .measured = true, .done = r.lexed, .total = r.sources },
                .syntax => .{ .measured = true, .done = r.parsed, .total = r.sources },
                .names => .{
                    .measured = true,
                    .done = r.resolved,
                    .total = r.total,
                    .ns = r.ns,
                    .instructions = r.instructions,
                },
                .items => .{
                    .measured = true,
                    .done = r.answered,
                    .total = r.definitions,
                    .ns = r.query_ns,
                    .instructions = r.query_instructions,
                },
                .bodies => .{
                    .measured = true,
                    .done = r.bodies.done(),
                    .total = r.bodies.total(),
                    .ns = r.bodies.ns,
                    .instructions = r.bodies.instructions,
                },
                .flow => .{
                    .measured = true,
                    .done = r.flow.done(),
                    .total = r.flow.total(),
                    .ns = r.flow.ns,
                    .instructions = r.flow.instructions,
                },
                .code => .{
                    .measured = true,
                    .done = r.code.stats.count,
                    .total = r.code.total,
                    .ns = r.code.ns,
                    .instructions = r.code.instructions,
                },
                .run, .reject, .tests => unreachable,
            });
        }
    }
    const shown = @import("../rust/paths.zig").shown;
    for (root.rows.bad.items) |*row| row.file = try shown(a, pkg.root, row.file);
    for (root.costs.items) |*cost| cost.file = try shown(a, pkg.root, cost.file);
    if (part.answers) |s| try s.flush();
    try part.record(group, &root);
}

fn execute(io: Io, roots: []const S, opts: Options, stage: Stage, out: *Io.Writer, part: ?*parts.Part) !u8 {
    const target = opts.target;
    if (roots.len == 0) return error.EmptyCorpus;
    var budget = Budget.init(heap.smp_allocator, 6_000_000_000);
    const backing = budget.allocator();
    var arena = heap.ArenaAllocator.init(backing);
    defer arena.deinit();
    const a = arena.allocator();
    var packages: ArrayList(Package) = .empty;
    var corpus: ?[]const u8 = null;
    {
        const dir = try Io.Dir.cwd().realPathFileAlloc(io, roots[roots.len - 1], a);
        if (part) |p| {
            const src = try Io.Dir.cwd().realPathFileAlloc(io, try path.join(a, &.{ dir, "src" }), a);
            for (p.names) |name| try packages.append(a, .{ .root = try path.join(a, &.{ src, name }), .base = src });
            corpus = dir;
        } else if (try ranked(a, io, dir, std.math.maxInt(usize), &packages)) corpus = dir;
    }
    if (opts.corpus != null and corpus != null) return error.TwoCorpora;
    const explicit = roots[0 .. roots.len - @as(usize, @intFromBool(corpus != null))];
    var base: ?S = if (opts.names_root) |dir| try Io.Dir.cwd().realPathFileAlloc(io, dir, a) else null;
    if (base == null and explicit.len != 0) {
        const dir = try Io.Dir.cwd().realPathFileAlloc(io, explicit[0], a);
        if (try isVendored(a, io, dir)) base = dir else if (path.dirname(dir)) |parent| {
            if (try isVendored(a, io, parent)) base = parent;
        }
    }
    const vendored = if (base) |dir| try isVendored(a, io, dir) else false;
    const started = now();
    // Tests score only what they wrote.
    const home: ?S = corpus orelse opts.corpus orelse if (@import("builtin").is_test) null else try files.corpus(a);
    var base_library: ?*Library = null;
    var known: []const ?[]const u64 = &.{};
    var before: ?*ledger.Table = null;
    var forms: ?sample.File = if (opts.forms) |location| try .open(a, io, location) else null;
    defer if (forms) |*x| x.file.close(io);
    defer if (part) |p| if (p.answers) |s| s.close();
    const lease = try pool.acquirePool(io, opts.jobs);
    defer lease.release();
    const whole: Team = .{ .pool = lease.pool };
    if (part) |p| {
        if (lease.pool.threadCount() > p.slots.len) return error.TooManyJobs;
        p.slots[0].beginSysroot();
    }
    const score_library = if (part) |p| p.sysroot else false;
    if (vendored or !@import("builtin").is_test) {
        const dir = if (vendored) base.? else try session_mod.pinned(a);
        const library = try a.create(Library);
        library.* = try .open(a, backing, io, dir, .to(target), home, lease.pool);
        base_library = library;
        defer {
            if (library.db) |db| @import("../rust/mod.zig").body.stored.dismiss(db);
            library.front.lane.deinit();
        }
        const plan = &library.plan.?;
        const graph_ns = @max(1, library.graph_ns);
        var requested: std.StringHashMapUnmanaged(void) = .empty;
        var all = corpus != null;
        if (vendored) {
            for (explicit) |root| {
                const absolute = try Io.Dir.cwd().realPathFileAlloc(io, root, a);
                if (mem.eql(u8, absolute, dir)) all = true else try requested.put(a, absolute, {});
            }
        }
        const units = plan.units;
        const results = try a.alloc(Result, units.len);
        var pkgs: ArrayList(Package) = .empty;
        const targets = try a.alloc(?*Result, units.len);
        @memset(targets, null);
        @memset(results, .{});
        // By unit: the crates that are not whole among those it needs, and itself.
        const broken = try a.alloc(std.bit_set.DynamicBitSetUnmanaged, units.len);
        // By unit: all that it needs, and itself.
        const reached = try a.alloc(std.bit_set.DynamicBitSetUnmanaged, units.len);
        const starved = try wanting(a, plan);
        const lacks = try lacking(a, plan);
        for (units, 0..) |unit, index| {
            broken[index] = try .initEmpty(a, units.len);
            reached[index] = try .initEmpty(a, units.len);
            const built_crate = plan.built[index] orelse continue;
            const elapsed = plan.ns[index];
            const missing = plan.missingOutput(index);
            for (unit.dependencies) |dep| {
                broken[index].setUnion(broken[dep.unit]);
                reached[index].setUnion(reached[dep.unit]);
            }
            defer reached[index].set(index);
            broken[index].setValue(
                index,
                missing or built_crate.faults().len != 0 or built_crate.total != built_crate.resolved,
            );
            const selected = requested.remove(unit.package.dir);
            if (!all and !selected) continue;
            const result = &results[pkgs.items.len];
            try pkgs.append(a, .{ .root = unit.package.dir, .base = dir });
            if (part) |p| result.slot = &p.slots[0];
            if (score_library) try result.sourcesOf(a, built_crate);
            targets[@backingInt(built_crate.options.id)] = result;
            result.ns = elapsed;
            result.bytes = built_crate.bytes;
            result.resolved = built_crate.resolved;
            result.total = built_crate.total;
            const needs = try a.alloc(S, reached[index].count());
            var each = reached[index].iterator(.{});
            for (needs) |*name| name.* = path.basename(units[each.next().?].package.dir);
            result.needs.set(.sysroot, needs);
            if (missing) try result.whole(a, .names, .gap, no_outputs);
            var unwhole = broken[index].iterator(.{});
            while (unwhole.next()) |i| {
                if (i != index and !starved[i]) {
                    try result.waits(a, units[i].package.name, plan.built[i].?, lacks[i], plan.missingOutput(i));
                }
            }
            result.show_sites = part == null and (stage == .items or stage == .names);
            try result.report(a, built_crate, lacks[index], index);
            result.name_faults = result.counts.count();
        }
        if (requested.count() != 0) return error.OutsideDependencyPlan;
        const libraries = library.front.crates.items;
        const sys = results[0..pkgs.items.len];
        if (stage != .names) {
            var keys = try Keys.init(a, libraries, &.{});
            for (0..libraries.len) |i| try keys.make(i);
            known = keys.made;
        }
        if (stage != .names) {
            var watch: ?*carry.Watch = null;
            if (part) |p| {
                if (p.answers_at) |location| {
                    const old: ?ledger.All = if (opts.from) |file| try ledger.loadAll(a, io, file) else null;
                    const answers = try a.create(carry.Answers);
                    const taken: ?carry.Old = if (old) |x| try .open(a, x.answers) else null;
                    answers.* = try .init(
                        heap.smp_allocator,
                        io,
                        location,
                        libraries,
                        target,
                        if (taken) |x| x else null,
                    );
                    p.answers = answers;
                    watch = try answers.watchLibrary(a, libraries.len);
                    library.front.above = &watch.?.above;
                    if (old) |x| {
                        before = try a.create(ledger.Table);
                        before.?.* = x.table;
                    }
                    for (pkgs.items, sys) |pkg, *result| {
                        result.built = watch.?.token(targets[0..libraries.len], result);
                        if (before) |table| result.before = table.getPtrConst(.sysroot).getPtr(path.basename(pkg.root));
                    }
                }
            }
            if (forms) |*x| {
                for (sys) |*result| {
                    result.forms = .{ .file = x, .name = sample.library };
                }
            }
            if (score_library or (vendored and corpus == null)) {
                const db = try a.create(Database);
                db.* = try library.front.queries(whole.size());
                library.db = db;
                try items.score(
                    &library.front,
                    db,
                    a,
                    backing,
                    targets[0..libraries.len],
                    stage,
                    target,
                    whole,
                    known,
                    watch,
                );
            } else {
                const q = try library.index(a, backing, whole.size());
                if (corpus != null) {
                    try out.print("sysroot index: {d} faults, {d} unplaced impls outside root counts\n", .{
                        q.faults.items.len,
                        library.db.?.index.unplaced.items.len,
                    });
                }
            }
        }
        if (score_library) {
            for (pkgs.items, sys) |pkg, *result| {
                result.graph_ns = @max(1, graph_ns / sys.len);
                result.graph_instructions = library.graph_instructions / sys.len;
                // Units are read side by side, so only their sum is known.
                result.instructions = library.names_instructions / sys.len;
                try record(a, part.?, .sysroot, pkg, result);
            }
        }
        if (vendored and corpus == null) {
            return items.summarize(
                a,
                pkgs.items,
                sys,
                now() - started,
                if (stage == .names) 1 else whole.size(),
                stage,
                true,
                false,
                budget.exceeded(),
                opts.top,
                opts.failures,
                out,
            );
        }
    }
    if (corpus == null) {
        for (roots) |root| {
            try collect(a, io, root, &packages);
        }
    }
    if (part) |p| p.slots[0].end();
    if (packages.items.len == 0) return if (part != null) 0 else error.EmptyCorpus;
    const dir = home orelse try files.corpus(a);
    // Where the sources really lie: that is in the keys of their outputs, and a copy of the store links to them.
    const src = Io.Dir.cwd().realPathFileAlloc(io, try path.join(a, &.{ dir, "src" }), a) catch |err| switch (err) {
        error.FileNotFound => if (opts.corpus == null)
            try path.join(a, &.{ dir, "src" })
        else
            return error.CorpusWithoutSources,
        else => return err,
    };
    if (corpus == null and home != null) {
        // A published crate reads its dependencies, which lie beside it.
        for (packages.items) |*pkg| {
            if ((files.Reader{ .io = io, .roots = &.{src} }).contains(pkg.root)) {
                pkg.base = src;
            }
        }
    }

    const lanes = try a.alloc(Lane, lease.pool.threadCount());
    // A crate that needs more than its lane may have costs no other crate its verdict.
    const budgets = try a.alloc(Budget, if (part != null) lanes.len else 0);
    for (budgets) |*b| b.* = .init(heap.smp_allocator, 4_000_000_000);
    if (part) |p| p.budgets = budgets;
    for (lanes, 0..) |*lane, i| {
        const b = if (part != null) &budgets[i] else null;
        const from = if (b) |own| own.allocator() else backing;
        lane.* = .{
            .stage = stage,
            .target = target,
            .part = part,
            .budget = b,
            .scratch = .init(from),
            .keep = .init(from),
            .outputs = .init(from),
            .registry = .init(from),
        };
    }
    var shared: ?Shared = if (base_library != null and packages.items.len != 1)
        try .init(a, io, &base_library.?.front, .within(try @import("../accel/platform.zig").available(io)))
    else
        null;
    defer if (shared) |*s| s.deinit();
    var files_of: ?stored.Store = if (opts.stored) |location|
        try .init(a, io, location, base_library.?.front.crates.items, &budget, out)
    else
        null;
    var faces: Faces = .{
        .io = io,
        .dir = if (base_library == null) null else try session_mod.pinned(a),
        .home = home,
    };
    defer faces.deinit();
    var kept: ?stored.Kept = if (opts.bodies) |location|
        try .init(a, backing, io, location, base_library.?.front.crates.items, if (opts.seed_only) null else 24 << 30)
    else
        null;
    const together: ?together_mod.Together = if (opts.together) |file| try together_mod.load(a, io, file) else null;
    for (lanes, 0..) |*lane, i| {
        lane.faces = &faces;
        lane.kept = if (kept) |*x| x else null;
        lane.answers = if (part) |p| p.answers else null;
        lane.before = before;
        lane.forms = if (forms) |*x| x else null;
        lane.store = if (files_of) |*x| x else null;
        lane.unlocked = opts.unlocked or opts.stored != null;
        // One package runs on the calling thread, so it may use the pool itself.
        lane.team = if (packages.items.len == 1) whole else .{};
        lane.library = base_library;
        lane.keys = known;
        if (shared) |*s| lane.held = .{ .shared = s, .wait = if (part) |p| &p.slots[i].wait else null };
        if (home) |location| lane.scripts = try Replay.open(lane.outputs.allocator(), io, location, null);
        lane.cache = .{
            .until = graph.corpus_date,
            .a = lane.registry.allocator(),
            .io = io,
            .src_dir = src,
            .index_dir = try path.join(a, &.{ dir, "index" }),
            .together = if (together) |*all| &all.features else null,
        };
    }
    if (home != null and lanes[0].scripts == null) {
        try out.writeAll(
            "no build script outputs with the keys of this source, so their crates are blocked; run: zig build host-scripts && zig-out/bin/blaze-ladder-dev --scripts ~/.blaze/corpus\n",
        );
    }
    defer for (lanes) |*lane| {
        if (lane.held) |*h| h.deinit();
        if (lane.scripts) |*replay| replay.close();
        lane.scratch.deinit();
        lane.keep.deinit();
        lane.outputs.deinit();
        lane.registry.deinit();
    };
    const results = try a.alloc(Result, packages.items.len);
    const batch: Batch = .{ .io = io, .packages = packages.items, .results = results, .lanes = lanes };
    const start = now();
    lease.pool.parallelForSteal(results.len, &batch, Batch.work);
    const elapsed = now() - start;

    if (part != null) return 0;
    if (kept != null) {
        var made: usize = 0;
        var read: usize = 0;
        for (results) |*result| {
            made += result.made;
            read += result.read;
        }
        try out.print("{d} checked bodies and graphs were made, and {d} read from the store\n", .{ made, read });
    }
    if (files_of) |*x| {
        for (packages.items, results) |pkg, result| {
            if (result.failed) |err| {
                try out.print("stored: {s} was not made: {t}\n", .{ path.basename(pkg.root), err });
            }
        }
        return x.end();
    }
    return items.summarize(
        a,
        packages.items,
        results,
        elapsed,
        lanes.len,
        stage,
        true,
        corpus != null,
        budget.exceeded(),
        opts.top,
        opts.failures,
        out,
    );
}

test "rust.builtin compile errors of a root and of its dependencies request one docs.rs replan" {
    const t = std.testing;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    try tmp.dir.writeFile(t.io, .{
        .sub_path = "top5000.tsv",
        .data = "first\t0\t0\t1.0.0\nsecond\t0\t0\t1.0.0\nthird\t0\t0\t1.0.0\nfourth\t0\t0\t1.0.0\nfifth\t0\t0\t1.0.0\nsixth\t0\t0\t1.0.0\n",
    });
    inline for (.{ "first", "second", "third", "fifth", "sixth" }, 0..) |name, i| {
        const dir = "src/" ++ name ++ "-1.0.0";
        try tmp.dir.createDirPath(t.io, dir ++ "/src");
        try tmp.dir.writeFile(t.io, .{
            .sub_path = dir ++ "/Cargo.toml",
            .data = "[package]\nname='" ++
                name ++
                "'\nversion='1.0.0'\n[workspace]\n[features]\nextra=[]\n[package.metadata.docs.rs]\nfeatures=['extra']\n",
        });
        const condition = switch (i) {
            0 => "not(feature=\"extra\")",
            1 => "all()",
            2 => "feature=\"extra\"",
            3, 4 => "any()",
            else => unreachable,
        };
        // One name is there with the feature, the other never.
        const more = switch (i) {
            3 => "#[cfg(feature=\"extra\")] mod m { pub struct X; }\npub use m::X;\n",
            4 => "pub use m::X;\n",
            else => "",
        };
        try tmp.dir.writeFile(t.io, .{
            .sub_path = dir ++ "/src/lib.rs",
            .data = "#[rustc_builtin_macro(compile_error)] macro_rules! stop {()=>{}}\n#[cfg(" ++
                condition ++
                ")] stop!(\"blocked\");\n" ++
                more,
        });
    }
    // It has no docs.rs features, and one of its own turns on what `first` needs.
    try tmp.dir.createDirPath(t.io, "src/fourth-1.0.0/src");
    try tmp.dir.writeFile(t.io, .{
        .sub_path = "src/fourth-1.0.0/Cargo.toml",
        .data = "[package]\nname='fourth'\nversion='1.0.0'\n[workspace]\n[features]\nother=[]\npass=['more']\nmore=['first/extra']\n[dependencies]\nfirst='1'\n",
    });
    try tmp.dir.writeFile(t.io, .{
        .sub_path = "src/fourth-1.0.0/src/lib.rs",
        .data = "#[rustc_builtin_macro(compile_error)] macro_rules! stop {()=>{}}\n#[cfg(feature=\"other\")] stop!(\"on\");\n",
    });
    try tmp.dir.createDirPath(t.io, "index");
    try tmp.dir.writeFile(t.io, .{
        .sub_path = "index/first",
        .data = "{\"name\":\"first\",\"vers\":\"1.0.0\",\"deps\":[],\"features\":{\"extra\":[]},\"yanked\":false,\"pubtime\":\"2025-01-01T00:00:00Z\"}\n",
    });
    var out = Io.Writer.Allocating.init(a);
    const base = try tmp.dir.realPathFileAlloc(t.io, ".", a);
    try t.expectEqual(
        1,
        try runStage(
            a,
            t.io,
            &.{base},
            .{ .top = 10, .jobs = 1, .unlocked = true, .failures = true },
            .names,
            &out.writer,
        ),
    );
    try t.expect(mem.indexOf(
        u8,
        out.written(),
        "docs.rs features: 4 roots retried, 1 still blocked by compile_error",
    ) != null);
    try t.expect(mem.indexOf(u8, out.written(), "first-1.0.0 (docs.rs): resolved") != null);
    try t.expect(mem.indexOf(u8, out.written(), "fourth-1.0.0 (docs.rs): resolved") != null);
    try t.expect(mem.indexOf(u8, out.written(), "second-1.0.0 (docs.rs): compile_error") != null);
    try t.expect(mem.indexOf(u8, out.written(), "fifth-1.0.0 (docs.rs): resolved") != null);
    try t.expect(mem.indexOf(u8, out.written(), "sixth-1.0.0") != null and
        mem.indexOf(u8, out.written(), "sixth-1.0.0 (docs.rs)") == null);
    try t.expect(mem.indexOf(u8, out.written(), "  1 compile_error: blocked") != null);
}

test "rust.session a crate whose script needs a system library asks its root for the one built from source" {
    const t = std.testing;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    for ([_][2]S{
        .{ "z-sys", "[features]\nvendored=[]\nextra=[]\n[package.metadata.docs.rs]\nfeatures=['extra']\n" },
        .{
            "app",
            "[features]\nstatic=['z-sys/vendored']\nshow=['z-sys/extra']\nother=[]\n[dependencies]\nz-sys='1'\n",
        },
    }) |crate| {
        const dir = try fmt.allocPrint(a, "src/{s}-1.0.0", .{crate[0]});
        try tmp.dir.createDirPath(t.io, try path.join(a, &.{ dir, "src" }));
        try tmp.dir.writeFile(t.io, .{
            .sub_path = try path.join(a, &.{ dir, "Cargo.toml" }),
            .data = try fmt.allocPrint(a, "[package]\nname='{s}'\nversion='1.0.0'\n[workspace]\n{s}", .{
                crate[0],
                crate[1],
            }),
        });
        try tmp.dir.writeFile(t.io, .{ .sub_path = try path.join(a, &.{ dir, "src", "lib.rs" }), .data = "" });
    }
    try tmp.dir.createDirPath(t.io, "index");
    try tmp.dir.writeFile(t.io, .{
        .sub_path = "index/z-sys",
        .data = "{\"name\":\"z-sys\",\"vers\":\"1.0.0\",\"deps\":[],\"features\":{\"vendored\":[],\"extra\":[]},\"yanked\":false,\"pubtime\":\"2025-01-01T00:00:00Z\"}\n",
    });
    const base = try tmp.dir.realPathFileAlloc(t.io, ".", a);
    var cache: graph.Cache = .{
        .until = null,
        .a = a,
        .io = t.io,
        .src_dir = try path.join(a, &.{ base, "src" }),
        .index_dir = try path.join(a, &.{ base, "index" }),
    };
    const root = try path.join(a, &.{ base, "src", "app-1.0.0" });
    const defaults: graph.Options = .{ .use_lock = false, .host = graph.machine, .target = graph.machine };
    const units = try graph.plan(a, &cache, root, defaults);
    try t.expectEqual(2, units.len);
    for ([_]bool{ true, false }, [_][]const S{ &.{ "static", "show" }, &.{"show"} }) |script, want| {
        const found = try featuresFor(a, &cache, units, &.{1}, &.{.{ .unit = 0, .script = script }}, defaults);
        try t.expectEqual(want.len, found.len);
        for (want) |name| {
            for (found) |f| {
                if (mem.eql(u8, f, name)) break;
            } else return error.MissingFeature;
        }
    }
    // The crate itself is a root too.
    try t.expectEqualDeep(
        @as([]const S, &.{"vendored"}),
        try featuresFor(a, &cache, units, &.{0}, &.{.{ .unit = 0, .script = true }}, defaults),
    );
}

test "rust.session directory and explicit workspace select the same dependency closure" {
    const t = std.testing;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    for ([_]S{ "vendor", "sysroot/src", "leaf/src", "extra/src" }) |dir| try tmp.dir.createDirPath(t.io, dir);
    try tmp.dir.writeFile(t.io, .{
        .sub_path = "Cargo.toml",
        .data = "[workspace]\nmembers=['sysroot','leaf','extra']\n",
    });
    try tmp.dir.writeFile(t.io, .{
        .sub_path = "Cargo.lock",
        .data = "version = 4\n[[package]]\nname = \"extra\"\nversion = \"1.0.0\"\n[[package]]\nname = \"leaf\"\nversion = \"1.0.0\"\n[[package]]\nname = \"sysroot\"\nversion = \"1.0.0\"\ndependencies = [\"leaf\"]\n",
    });
    try tmp.dir.writeFile(t.io, .{
        .sub_path = "UPSTREAM",
        .data = "commit c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0\n",
    });
    inline for (.{ "sysroot", "leaf", "extra" }, 0..) |dir, i| {
        const extra = if (i == 0)
            "[features]\nbacktrace=[]\nwindows_raw_dylib=[]\n[dependencies]\nleaf={path='../leaf'}\n"
        else
            "";
        try tmp.dir.writeFile(t.io, .{
            .sub_path = dir ++ "/Cargo.toml",
            .data = "[package]\nname='" ++ dir ++ "'\nversion='1.0.0'\nedition='2021'\n" ++ extra,
        });
        try tmp.dir.writeFile(t.io, .{ .sub_path = dir ++ "/src/lib.rs", .data = switch (i) {
            0 => "pub fn identity(x:leaf::T)->leaf::T{x}",
            1 => "pub type T=u8;",
            else => "fn ignored(_:Missing){}",
        } });
    }
    const root = try tmp.dir.realPathFileAlloc(t.io, ".", a);
    for ([_]?S{ null, root }) |boundary| {
        var out = Io.Writer.Allocating.init(a);
        errdefer debug.print("{s}", .{out.written()});
        try t.expectEqual(
            0,
            try runStage(
                a,
                t.io,
                &.{root},
                .{ .top = 5, .jobs = 1, .names_root = boundary, .failures = true },
                .items,
                &out.writer,
            ),
        );
        try t.expect(mem.indexOf(
            u8,
            out.written(),
            "items: 2/2 crates complete, 4/4 known definitions answered",
        ) != null);
    }
    // A crate that waits says for whom and why, in the words of that crate's own row.
    try tmp.dir.writeFile(t.io, .{ .sub_path = "leaf/src/lib.rs", .data = "pub type T=Absent;" });
    var waits = Io.Writer.Allocating.init(a);
    errdefer debug.print("{s}", .{waits.written()});
    try t.expectEqual(
        1,
        try runStage(a, t.io, &.{root}, .{ .top = 5, .jobs = 1, .failures = true }, .items, &waits.writer),
    );
    for ([_]S{
        "unresolved_path: Absent",
        "blocked items refused name",
        "blocked names blocked by names: unresolved_path: Absent  leaf  ",
        "leaf" ++ path.sep_str ++ "src" ++ path.sep_str ++ "lib.rs:1: pub type T=Absent;",
    }) |text|
        try t.expect(mem.indexOf(u8, waits.written(), text) != null);
    // An impl for the type or of the trait that is not there waits, too: one cause has one wrong row.
    try tmp.dir.writeFile(t.io, .{
        .sub_path = "leaf/src/lib.rs",
        .data = "impl Absent{} impl Absent for u8{} pub type T=Absent;",
    });
    var impls = Io.Writer.Allocating.init(a);
    errdefer debug.print("{s}", .{impls.written()});
    try t.expectEqual(
        1,
        try runStage(a, t.io, &.{root}, .{ .top = 5, .jobs = 1, .failures = true }, .items, &impls.writer),
    );
    try t.expect(mem.indexOf(u8, impls.written(), "wrong items") == null);
    try tmp.dir.writeFile(t.io, .{ .sub_path = "leaf/src/lib.rs", .data = "pub type T=u8;" });
    try tmp.dir.writeFile(t.io, .{ .sub_path = "sysroot/src/lib.rs", .data = "fn bad(_: Missing) {}" });
    // `leaf` has a fault only for want of the output of `extra`, which is the cause named.
    try tmp.dir.writeFile(t.io, .{
        .sub_path = "leaf/Cargo.toml",
        .data = "[package]\nname='leaf'\nversion='1.0.0'\nedition='2021'\n[dependencies]\nextra={path='../extra'}\n",
    });
    try tmp.dir.writeFile(t.io, .{
        .sub_path = "Cargo.lock",
        .data = "version = 4\n[[package]]\nname = \"extra\"\nversion = \"1.0.0\"\n[[package]]\nname = \"leaf\"\nversion = \"1.0.0\"\ndependencies = [\"extra\"]\n[[package]]\nname = \"sysroot\"\nversion = \"1.0.0\"\ndependencies = [\"leaf\"]\n",
    });
    try tmp.dir.writeFile(t.io, .{ .sub_path = "extra/build.rs", .data = "fn main(){}" });
    try tmp.dir.writeFile(t.io, .{ .sub_path = "extra/src/lib.rs", .data = "" });
    try tmp.dir.writeFile(t.io, .{ .sub_path = "leaf/src/lib.rs", .data = "pub type T=extra::Absent;" });
    var starved = Io.Writer.Allocating.init(a);
    errdefer debug.print("{s}", .{starved.written()});
    try t.expectEqual(
        1,
        try runStage(a, t.io, &.{root}, .{ .top = 5, .jobs = 1, .failures = true }, .names, &starved.writer),
    );
    try t.expect(mem.indexOf(u8, starved.written(), "blocked by names: gap: build outputs") != null);
    try t.expect(mem.indexOf(u8, starved.written(), "blocked by names: unresolved_path") == null);
    // A script gives its own crate cfgs and variables too.
    try tmp.dir.writeFile(t.io, .{
        .sub_path = "extra/src/lib.rs",
        .data = "#[rustc_builtin_macro(compile_error)] macro_rules! stop {()=>{}} #[rustc_builtin_macro(env)] macro_rules! env {()=>{}} #[cfg(not(made))] stop!(\"no backend\"); const X: &str = env!(\"MADE\");",
    });
    var unmade = Io.Writer.Allocating.init(a);
    errdefer debug.print("{s}", .{unmade.written()});
    try t.expectEqual(
        1,
        try runStage(
            a,
            t.io,
            &.{try path.join(a, &.{ root, "extra" })},
            .{ .top = 5, .jobs = 1, .failures = true },
            .names,
            &unmade.writer,
        ),
    );
    try t.expect(mem.indexOf(u8, unmade.written(), "2 blocked by names: gap: build outputs") != null);
    try tmp.dir.deleteFile(t.io, "extra/build.rs");
    // A macro without output can hold the name that `leaf` or its user does not find. The gap is the cause.
    const made = "#[rustc_builtin_macro(no_such_macro)] macro_rules! make {()=>{}} make!();";
    for ([_][2]S{ .{ made, "pub type T=extra::Absent;" }, .{ "", made ++ " pub type T=Absent;" } }) |texts| {
        try tmp.dir.writeFile(t.io, .{ .sub_path = "extra/src/lib.rs", .data = texts[0] });
        try tmp.dir.writeFile(t.io, .{ .sub_path = "leaf/src/lib.rs", .data = texts[1] });
        var short = Io.Writer.Allocating.init(a);
        errdefer debug.print("{s}", .{short.written()});
        try t.expectEqual(
            1,
            try runStage(
                a,
                t.io,
                &.{try path.join(a, &.{ root, "leaf" })},
                .{ .top = 5, .jobs = 1, .failures = true },
                .names,
                &short.writer,
            ),
        );
        try t.expect(mem.indexOf(u8, short.written(), "blocked by names: gap: make") != null);
        try t.expect(mem.indexOf(u8, short.written(), "unresolved_path") == null);
    }
    for ([_]S{ "extra", "leaf" }) |dir| {
        try tmp.dir.writeFile(t.io, .{ .sub_path = try path.join(a, &.{ dir, "src/lib.rs" }), .data = "" });
    }
    var bad = Io.Writer.Allocating.init(a);
    try t.expectEqual(1, try runStage(a, t.io, &.{root}, .{ .top = 5, .jobs = 1 }, .names, &bad.writer));
    try t.expect(mem.indexOf(u8, bad.written(), "lib.rs byte 10  ") != null);
}

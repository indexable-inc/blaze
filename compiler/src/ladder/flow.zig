//! zig build ladder -- DIR --rung=flow
const std = @import("std");
const rust = @import("../rust/mod.zig");
const inputs = @import("body_inputs.zig");
const pool = @import("../fast/work_pool.zig");
const now = @import("../accel/platform.zig").now;
const ladder = @import("mod.zig");
const S = []const u8;
const A = std.mem.Allocator;
const DB = rust.items.Database(rust.names.Crate);
const Workspace = struct {
    io: std.Io,
    base: S,
    threadlocal var active: ?Workspace = null;

    fn read(a: A, file: S) anyerror!S {
        const r = active orelse return error.MissingWorkspace;
        const cwd = std.Io.Dir.cwd();
        const real = try cwd.realPathFileAlloc(r.io, file, a);
        if (real.len <= r.base.len or !std.mem.startsWith(u8, real, r.base) or !std.fs.path.isSep(real[r.base.len])) return error.OutsideSourceRoot;
        if ((try cwd.statFile(r.io, real, .{ .follow_symlinks = false })).kind != .file) return error.NotRegularFile;
        return cwd.readFileAlloc(r.io, real, a, .limited(64 << 20));
    }

    fn load(a: A, io: std.Io, pkg: inputs.Package, unlocked: bool) !inputs.Input {
        const Session = rust.session.Session;
        var session = try Session.init(a, &.{});
        const base = std.fs.path.dirname(pkg.root) orelse return error.MissingWorkspace;
        if (pkg.corpus != null or !try @import("names.zig").isVendored(a, io, base))
            return inputs.load(a, io, pkg, session.symbols, unlocked);
        const old = active;
        defer active = old;
        active = .{ .io = io, .base = base };
        const units = try Session.vendored(a, io, base, pkg.root, read);
        const index = for (units, 0..) |u, i| {
            if (!u.harness and (u.target.kind == .lib or u.target.kind == .proc_macro) and std.mem.eql(u8, u.package.dir, pkg.root)) break i;
        } else return error.MissingLibraryTarget;
        var plan = try Session.Plan.init(a, units, index);
        var incomplete: ?S = null;
        while (try plan.next(&session, read)) |c| {
            if (units[plan.cursor - 1].build_script != null) incomplete = "gap: build outputs";
            if (c.table.prelude) |p| if (p.owner() == c.options.id) {
                session.libraries = try std.mem.concat(a, *const rust.names.Crate, &.{ session.libraries, &.{c} });
            };
        }
        return .{ .crates = session.crates.items, .root = plan.built[index] orelse return error.InvalidBuildOrder, .incomplete = incomplete };
    }
};
// An extern block can declare the same language hook in multiple scopes.
// Keep all declarations addressable, but only definitions provide a hook.
fn providers(a: A, crates: []const *const rust.names.Crate) ![]const *const rust.names.Crate {
    var copy: ?[]*const rust.names.Crate = null;
    for (crates, 0..) |crate, i| {
        var view: ?*rust.names.Crate = null;
        for (crate.langItems(), 0..) |entry, j| {
            const parent = crate.row(entry.def).parent;
            if (parent != rust.ids.Def.none and crate.row(parent).kind == .foreign_mod) {
                if (view == null) {
                    if (copy == null) copy = try a.dupe(*const rust.names.Crate, crates);
                    const v = try a.create(rust.names.Crate);
                    v.* = crate.*;
                    v.langs = .empty;
                    try v.langs.appendSlice(a, crate.langItems()[0..j]);
                    copy.?[i] = v;
                    view = v;
                }
            } else if (view) |v| try v.langs.append(a, entry);
        }
    }
    return copy orelse crates;
}

const Counts = struct {
    total: usize = 0,
    typed: usize = 0,
    lowered: usize = 0,
    nodes: usize = 0,
    ns: u64 = 0,
    faults: std.StringArrayHashMapUnmanaged(usize) = .empty,
    fatal: ?anyerror = null,
    fn note(c: *Counts, a: A, key: S, n: usize) !void {
        if (c.faults.getPtr(key)) |v| v.* += n else try c.faults.put(a, try a.dupe(u8, key), n);
    }
    fn measure(c: *Counts, l: *Lane, io: std.Io, pkg: inputs.Package, unlocked: bool) !void {
        const a = l.arena.allocator();
        const keep = l.keep.allocator();
        const input = try Workspace.load(a, io, pkg, unlocked);
        const symbols = input.root.symbols;
        if (input.incomplete) |reason| try c.note(keep, reason, 1);
        const sizes = try a.alloc(usize, input.crates.len);
        for (input.crates, sizes) |crate, *size| {
            size.* = crate.rows.len;
            for (crate.faults()) |f| try c.note(keep, @tagName(f.code), 1);
            if (crate.resolved != crate.total and crate.faults().len == 0) try c.note(keep, "unresolved names", 1);
        }
        const root = input.root;
        var bodies: std.ArrayList(rust.ids.Def) = .empty;
        for (root.rows.items(.kind), 0..) |kind, i| {
            if (kind != .fn_ and kind != .assoc_fn and kind != .const_ and kind != .assoc_const and kind != .static) continue;
            const d = try rust.ids.Def.init(root.options.id, @intCast(i));
            const p = root.row(d).place;
            switch (root.ast(p.buffer).get(p.node)) {
                .item_fn => |f| if (f.body == .none) continue,
                inline .item_const, .item_static => |v| if (v.value == .none) continue,
                else => {
                    try c.note(keep, "body origin", 1);
                    continue;
                },
            }
            try bodies.append(a, d);
        }
        c.total = bodies.items.len;
        const ts: rust.ty.Types = .{ .global = try a.create(rust.ty.Global), .local = try a.create(rust.ty.Types.Local) };
        try ts.global.init(a);
        try ts.local.?.init(a);
        const indexed = try providers(a, input.crates);
        var db = DB.init(a, symbols, ts.global, indexed, sizes, 1) catch |err| {
            if (err != error.DuplicateLanguageItem) return err;
            var seen = std.EnumSet(rust.query.LangItem).empty;
            for (indexed) |crate| for (crate.langItems()) |entry| {
                const item = std.meta.stringToEnum(rust.query.LangItem, symbols.get(entry.name)) orelse continue;
                if (seen.contains(item)) try c.note(keep, try std.fmt.allocPrint(a, "duplicate lang {s}", .{@tagName(item)}), 1);
                seen.insert(item);
            };
            return err;
        };
        var q = db.worker(a, 0);
        q.current = root.options.id;
        q.buildIndex() catch |err| switch (err) {
            error.OutOfMemory => return err,
            error.Cycle, error.Reported => try c.note(keep, "incomplete impl index", 1),
        };
        for (bodies.items) |d| {
            _ = l.scratch.reset(.{ .retain_with_limit = 1 << 20 });
            const reason = c.one(l.scratch.allocator(), ts, &q, root, d) catch |err| switch (err) {
                error.OutOfMemory => return err,
                else => @errorName(err),
            };
            if (reason) |key| try c.note(keep, key, 1);
        }
        for (db.definitions) |d| q.answer(d) catch |err| switch (err) {
            error.OutOfMemory => return err,
            error.Reported, error.Cycle => try c.note(keep, @errorName(err), 1),
        };
        for (q.faults.items) |f| try c.note(keep, f.reason, 1);
    }
    fn one(c: *Counts, a: A, ts: rust.ty.Types, q: *DB.Worker, root: *const rust.names.Crate, d: rust.ids.Def) !?S {
        const h = try rust.body.lower(a, root, d, root.symbols);
        const t = try rust.body.check(a, ts, q, &h, root.options.edition);
        if (t.faults.len != 0) return @tagName(t.faults[0].code);
        c.typed += 1;
        const output = switch (q.kind(d)) {
            .fn_, .assoc_fn => blk: {
                const sig = try q.signature(d);
                if (sig.is_async) return error.GapAsyncBody;
                const args = ts.items(ts.get(sig.sig).sig.tys);
                break :blk args[args.len - 1].term();
            },
            .const_, .assoc_const, .static => try q.typeOf(d),
            else => return error.UnexpectedBodyOwner,
        };
        const erased = try rust.types.fold.erase(ts, output);
        const start = now();
        const result = try rust.flow.runWithItems(a, ts, q, &h, &t, erased, root.options.edition, true);
        if (result == .fault) return @tagName(result.fault.code);
        c.ns += now() - start;
        c.nodes += t.expr_ty.len + t.pat_ty.len;
        c.lowered += 1;
        return null;
    }
};
const Lane = struct {
    arena: std.heap.ArenaAllocator = .init(std.heap.smp_allocator),
    keep: std.heap.ArenaAllocator = .init(std.heap.smp_allocator),
    scratch: std.heap.ArenaAllocator = .init(std.heap.smp_allocator),
};
const Batch = struct {
    io: std.Io,
    pkgs: []const inputs.Package,
    lanes: []Lane,
    results: []Counts,
    unlocked: bool,
    fn work(b: *const Batch, i: usize, worker: *pool.WorkerCtx) void {
        const l = &b.lanes[worker.worker_id];
        _ = l.arena.reset(.{ .retain_with_limit = 8 << 20 });
        const c = &b.results[i];
        c.* = .{};
        c.measure(l, b.io, b.pkgs[i], b.unlocked) catch |err| {
            c.fatal = err;
        };
    }
};
pub fn run(a: A, io: std.Io, roots: []const S, opts: ladder.Options, w: *std.Io.Writer) !u8 {
    if (opts.oracle or opts.all_files) return error.FlowRequiresPackageRoots;
    const pkgs = try inputs.collect(a, io, roots);
    if (pkgs.len == 0) return error.EmptyCorpus;
    const lease = try pool.acquirePool(io, opts.jobs);
    defer lease.release();
    const lanes = try a.alloc(Lane, lease.pool.threadCount());
    @memset(lanes, .{});
    defer for (lanes) |*l| {
        l.arena.deinit();
        l.keep.deinit();
        l.scratch.deinit();
    };
    const b = Batch{ .io = io, .pkgs = pkgs, .lanes = lanes, .results = try a.alloc(Counts, pkgs.len), .unlocked = opts.unlocked };
    lease.pool.parallelForSteal(pkgs.len, &b, Batch.work);
    var sum: Counts = .{};
    var passed: usize = 0;
    for (pkgs, b.results) |pkg, *c| {
        if (c.fatal) |err| try c.note(a, @errorName(err), 1);
        if (c.faults.count() == 0 and c.total == c.lowered) passed += 1;
        inline for (.{ "total", "typed", "lowered", "ns", "nodes" }) |field| @field(sum, field) += @field(c, field);
        for (c.faults.keys(), c.faults.values()) |key, n| {
            try sum.note(a, key, n);
            if (opts.failures) try w.print("{s}: {d} {s}\n", .{ pkg.root, n, key });
        }
    }
    try w.print("flow: {d}/{d} crates complete, {d} known bodies, {d} typed, {d} lowered and validated, {d} nodes, {d:.3} M nodes/s per core on successes\n", .{ passed, pkgs.len, sum.total, sum.typed, sum.lowered, sum.nodes, ladder.rate(sum.nodes, @max(sum.ns, 1)) });
    const Cluster = struct {
        reason: S,
        count: usize,
        fn before(_: void, x: @This(), y: @This()) bool {
            return if (x.count != y.count) x.count > y.count else std.mem.lessThan(u8, x.reason, y.reason);
        }
    };
    const groups = try a.alloc(Cluster, sum.faults.count());
    for (groups, sum.faults.keys(), sum.faults.values()) |*group, key, n| group.* = .{ .reason = key, .count = n };
    std.mem.sortUnstable(Cluster, groups, {}, Cluster.before);
    for (groups[0..@min(groups.len, opts.top)]) |group| try w.print("{d} {s}\n", .{ group.count, group.reason });
    return @intFromBool(passed != pkgs.len);
}

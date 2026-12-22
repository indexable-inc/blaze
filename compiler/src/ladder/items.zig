//! zig build ladder -- --rung=items PACKAGE_OR_DIRECTORY...
//! Each isolated library has a fresh symbol table. Missing dependency or
//! build-script input disqualifies it even if all local queries answer.
//! Only the query table, answers and index contribute to the per-core rate.
const std = @import("std");
const A = std.mem.Allocator;
const Io = std.Io;
const Str = []const u8;
const path = std.fs.path;
const pool = @import("../fast/work_pool.zig");
const now = @import("../accel/platform.zig").now;
const manifest = @import("../front/manifest.zig");
const rust = @import("../rust/mod.zig");
const Options = @import("mod.zig").Options;

const Package = struct { root: Str, boundary: Str };

fn exists(io: Io, file: Str) !bool {
    const info = Io.Dir.cwd().statFile(io, file, .{ .follow_symlinks = false }) catch |err| switch (err) {
        error.FileNotFound => return false,
        else => return err,
    };
    return info.kind == .file;
}

fn collect(a: A, io: Io, root: Str, packages: *std.ArrayList(Package)) !void {
    const base = try Io.Dir.cwd().realPathFileAlloc(io, root, a);
    const cargo = try path.join(a, &.{ base, "Cargo.toml" });
    if (try exists(io, cargo)) {
        const bytes = try Io.Dir.cwd().readFileAlloc(io, cargo, a, .limited(16 << 20));
        const m = try manifest.parse(a, bytes);
        if (!m.has_workspace or m.package.name.len != 0) return packages.append(a, .{ .root = base, .boundary = base });
    }
    var dir = try Io.Dir.cwd().openDir(io, base, .{ .iterate = true });
    defer dir.close(io);
    var it = dir.iterate();
    const start = packages.items.len;
    while (try it.next(io)) |entry| {
        if (entry.kind != .directory) continue;
        const child = try path.join(a, &.{ base, entry.name });
        if (try exists(io, try path.join(a, &.{ child, "Cargo.toml" }))) try packages.append(a, .{ .root = child, .boundary = base });
    }
    std.mem.sortUnstable(Package, packages.items[start..], {}, struct {
        fn before(_: void, x: Package, y: Package) bool {
            return std.mem.lessThan(u8, x.root, y.root);
        }
    }.before);
}

// The names callback has no context argument and is synchronous on this lane.
threadlocal var active: ?Reader = null;
const Reader = struct {
    io: Io,
    boundary: Str,

    fn check(r: Reader, file: Str) !void {
        if (file.len <= r.boundary.len or !std.mem.startsWith(u8, file, r.boundary) or !path.isSep(file[r.boundary.len])) return error.OutsideSourceRoot;
    }

    fn read(a: A, file: Str) anyerror!Str {
        const r = active orelse return error.MissingReader;
        if (!path.isAbsolute(file) or std.mem.indexOfScalar(u8, file, 0) != null) return error.InvalidModulePath;
        try r.check(try path.resolveAlloc(a, &.{file}));
        const real = try Io.Dir.cwd().realPathFileAlloc(r.io, file, a);
        try r.check(real);
        if (!try exists(r.io, real)) return error.NotRegularFile;
        return Io.Dir.cwd().readFileAlloc(r.io, real, a, .limited(64 << 20));
    }
};

fn hostCfg(comptime names: type, a: A) !@FieldType(names.Options, "cfg") {
    const Set = @FieldType(names.Options, "cfg");
    const Value = std.meta.Elem(@FieldType(Set, "values"));
    var flags: std.ArrayList(Str) = .empty;
    var values: std.ArrayList(Value) = .empty;
    for (try @import("../rust/package/cfg.zig").flags("aarch64-apple-darwin")) |flag| {
        if (std.mem.indexOfScalar(u8, flag, '=')) |eq| {
            try values.append(a, .{ .key = flag[0..eq], .value = std.mem.trim(u8, flag[eq + 1 ..], "\"") });
        } else try flags.append(a, flag);
    }
    return .{ .flags = flags.items, .values = values.items };
}

const Result = struct {
    measured: bool = false,
    total: usize = 0,
    answered: usize = 0,
    bytes: usize = 0,
    ns: u64 = 0,
    failed: ?anyerror = null,
    faults: std.StringArrayHashMapUnmanaged(usize) = .empty,

    fn fault(r: *Result, keep: A, reason: Str) !void {
        if (r.faults.getPtr(reason)) |value| {
            value.* += 1;
        } else try r.faults.put(keep, try keep.dupe(u8, reason), 1);
    }

    fn measure(r: *Result, comptime names: type, io: Io, pkg: Package, a: A, keep: A) !void {
        const previous = active;
        active = .{ .io = io, .boundary = pkg.boundary };
        defer active = previous;
        const doc = try Reader.read(a, try path.join(a, &.{ pkg.root, "Cargo.toml" }));
        const m = try manifest.parse(a, doc);
        if (m.package.name.len == 0) return error.MissingPackage;
        if (m.package.inherits.contains(.edition)) return error.WorkspaceEdition;
        const ed = m.package.edition;
        const edition: rust.ids.Edition = if (ed.len == 0) .rust2015 else .fromString(ed);
        if (ed.len != 0 and !std.mem.eql(u8, ed, edition.name())) return error.UnknownEdition;
        const name = try a.dupe(u8, m.lib_name orelse m.package.name);
        std.mem.replaceScalar(u8, name, '-', '_');
        const symbols = try a.create(names.Symbols);
        try symbols.init(a);
        const crate = try names.build(a, .{
            .id = @fromBackingInt(0),
            .symbols = symbols,
            .file = try path.join(a, &.{ pkg.root, m.lib_path orelse "src/lib.rs" }),
            .name = name,
            .read = Reader.read,
            .edition = edition,
            .cfg = try hostCfg(names, a),
        });
        r.total = crate.rows.len;
        if (m.dependencies.items.len != 0) try r.fault(keep, "missing dependency graph");
        const scripted = if (m.package.build) |script| script.len != 0 else try exists(io, try path.join(a, &.{ pkg.root, "build.rs" }));
        if (scripted) try r.fault(keep, "missing build outputs");
        for (crate.faults()) |f| try r.fault(keep, @tagName(f.code));
        if (crate.resolved != crate.total and crate.faults().len == 0) try r.fault(keep, "unreported unresolved path");
        if (crate.faults().len != 0 or crate.resolved != crate.total) return;

        const global = try a.create(rust.ty.Global);
        try global.init(a);
        const DB = @import("../rust/items/mod.zig").Database(names.Crate);
        const start = now();
        var db = try DB.init(a, symbols, global, &.{&crate}, &.{crate.rows.len}, 1);
        var q = db.worker(a, 0);
        for (db.definitions) |d| {
            q.answer(d) catch |err| switch (err) {
                error.OutOfMemory => return err,
                error.Cycle, error.Reported => continue,
            };
            r.answered += 1;
        }
        q.buildIndex() catch |err| switch (err) {
            error.OutOfMemory => return err,
            error.Cycle, error.Reported => try r.fault(keep, "incomplete impl index"),
        };
        if (db.indexed) {
            for (db.definitions) |d| {
                inline for (.{ rust.items.check.orphan, rust.items.check.coherence, rust.items.check.wellFormed }) |pass| {
                    pass(&q, d) catch |err| switch (err) {
                        error.OutOfMemory => return err,
                        error.Cycle, error.Reported => {},
                    };
                }
            }
        }
        r.ns = now() - start;
        r.bytes = crate.bytes;
        r.measured = true;
        for (q.faults.items) |f| try r.fault(keep, f.reason);
        if (r.answered != r.total and q.faults.items.len == 0) try r.fault(keep, "unreported item failure");
    }
};

const Lane = struct { scratch: std.heap.ArenaAllocator, keep: std.heap.ArenaAllocator };

fn Batch(comptime names: type) type {
    return struct {
        io: Io,
        packages: []const Package,
        lanes: []Lane,
        results: []Result,

        fn work(batch: *const @This(), i: usize, worker: *pool.WorkerCtx) void {
            const lane = &batch.lanes[worker.worker_id];
            _ = lane.scratch.reset(.{ .retain_with_limit = 8 << 20 });
            const result = &batch.results[i];
            result.* = .{};
            result.measure(names, batch.io, batch.packages[i], lane.scratch.allocator(), lane.keep.allocator()) catch |err| {
                result.failed = err;
            };
        }
    };
}

const Cluster = struct {
    reason: Str,
    first: Str,
    crates: usize = 0,
    count: usize = 0,

    fn before(_: void, x: Cluster, y: Cluster) bool {
        if (x.crates != y.crates) return x.crates > y.crates;
        if (x.count != y.count) return x.count > y.count;
        return std.mem.lessThan(u8, x.reason, y.reason);
    }
};

fn report(a: A, pkgs: []const Package, results: []Result, opts: Options, w: *Io.Writer) !u8 {
    var clusters: std.StringArrayHashMapUnmanaged(Cluster) = .empty;
    var complete: usize = 0;
    var measured: usize = 0;
    var sum: Result = .{};
    for (pkgs, results) |pkg, *r| {
        if (r.failed) |err| try r.fault(a, @errorName(err));
        if (r.measured) measured += 1;
        if (r.measured and r.faults.count() == 0 and r.answered == r.total) complete += 1;
        sum.total += r.total;
        sum.answered += r.answered;
        sum.ns += r.ns;
        sum.bytes += r.bytes;
        if (opts.failures and r.faults.count() != 0) try w.print("{s}: {d}/{d} definitions\n", .{ pkg.root, r.answered, r.total });
        for (r.faults.keys(), r.faults.values()) |reason, n| {
            const entry = try clusters.getOrPut(a, reason);
            if (!entry.found_existing) entry.value_ptr.* = .{ .reason = reason, .first = pkg.root };
            entry.value_ptr.crates += 1;
            entry.value_ptr.count += n;
            if (opts.failures) try w.print("  {d} {s}\n", .{ n, reason });
        }
    }
    try w.print("items: {d}/{d} crates complete, {d}/{d} known definitions answered, {d} crates measured (Apple silicon, no features)\n", .{ complete, pkgs.len, sum.answered, sum.total, measured });
    if (measured != 0) {
        const ns: f64 = @floatFromInt(@max(1, sum.ns));
        try w.print("queries, index and checks: {d:.2} core-ms, {d:.2} MB/s per core\n", .{ ns / 1e6, @as(f64, @floatFromInt(sum.bytes)) * 1000 / ns });
    }
    std.mem.sortUnstable(Cluster, clusters.values(), {}, Cluster.before);
    for (clusters.values()[0..@min(opts.top, clusters.count())]) |c| try w.print("{d} crates, {d} faults: {s}\n    {s}\n", .{ c.crates, c.count, c.reason, c.first });
    return @intFromBool(complete != pkgs.len);
}

pub fn run(comptime names: type, a: A, io: Io, roots: []const Str, opts: Options, w: *Io.Writer) !u8 {
    var packages: std.ArrayList(Package) = .empty;
    for (roots) |root| try collect(a, io, root, &packages);
    if (packages.items.len == 0) return error.EmptyCorpus;
    const lease = try pool.acquirePool(io, opts.jobs);
    defer lease.release();
    const lanes = try a.alloc(Lane, lease.pool.threadCount());
    for (lanes) |*lane| lane.* = .{ .scratch = .init(std.heap.smp_allocator), .keep = .init(std.heap.smp_allocator) };
    defer for (lanes) |*lane| {
        lane.scratch.deinit();
        lane.keep.deinit();
    };
    const batch: Batch(names) = .{ .io = io, .packages = packages.items, .lanes = lanes, .results = try a.alloc(Result, packages.items.len) };
    lease.pool.parallelForSteal(packages.items.len, &batch, Batch(names).work);
    return report(a, packages.items, batch.results, opts, w);
}

test "rust.items ladder counts crates missing inputs and groups faults across crates" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const packages = [_]Package{
        .{ .root = "a", .boundary = "" },
        .{ .root = "b", .boundary = "" },
        .{ .root = "c", .boundary = "" },
        .{ .root = "d", .boundary = "" },
    };
    var results = [_]Result{
        .{ .failed = error.MissingPackage },
        .{ .measured = true, .answered = 1, .total = 3, .bytes = 1250, .ns = 125000 },
        .{ .measured = true, .answered = 1, .total = 2, .bytes = 750, .ns = 75000 },
        .{ .measured = true, .answered = 2, .total = 2, .bytes = 1000, .ns = 100000 },
    };
    for ([_]usize{ 1, 1, 2 }) |i| try results[i].fault(a, "E0106");
    var out = Io.Writer.Allocating.init(a);
    try std.testing.expectEqual(1, try report(a, &packages, &results, .{}, &out.writer));
    const text = out.written();
    for ([_]Str{
        "1/4 crates complete, 4/7 known definitions answered, 3 crates measured",
        "10.00 MB/s per core",
        "2 crates, 3 faults: E0106",
        "1 crates, 1 faults: MissingPackage",
    }) |wanted| try std.testing.expect(std.mem.indexOf(u8, text, wanted) != null);
}

fn matches(types: rust.ty.Types, t: rust.ty.Term, s: Str) bool {
    switch (types.get(t)) {
        .prim => |p| return std.mem.eql(u8, s, @tagName(p)),
        .param => |p| return p.index == 0 and std.mem.eql(u8, s, "Self"),
        .tuple => return t == rust.ty.Term.unit and std.mem.eql(u8, s, "()"),
        inline .ref, .ptr => |v, k| {
            const prefix: Str = if (k == .ref) (if (v.mutability == .mut) "&mut " else "&") else (if (v.mutability == .mut) "*mut " else "*const ");
            return std.mem.startsWith(u8, s, prefix) and matches(types, v.ty, s[prefix.len..]);
        },
        else => return false,
    }
}

// items_oracle.py supplies declarations and rustdoc's types in source order.
// Measure the queries alone, excluding parser, names fixture and comparison.
pub fn oracle(a: A, io: Io, dir: Str, w: *Io.Writer) !u8 {
    const fixture = @import("../rust/items/fixture.zig");
    const source = try Io.Dir.cwd().readFileAlloc(io, try path.join(a, &.{ dir, "sample.rs" }), a, .limited(16 << 20));
    const expected = try Io.Dir.cwd().readFileAlloc(io, try path.join(a, &.{ dir, "expected.tsv" }), a, .limited(16 << 20));
    const symbols = try a.create(@import("../rust/symbols.zig").Symbols);
    try symbols.init(a);
    const cr = try fixture.parse(a, symbols, source);
    const global = try a.create(rust.ty.Global);
    try global.init(a);
    const start = now();
    var db = try rust.items.Database(fixture.Crate).init(a, symbols, global, &.{&cr}, &.{cr.count()}, 1);
    var q = db.worker(a, 0);
    for (db.definitions) |d| try q.answer(d);
    try q.buildIndex();
    const elapsed = now() - start;
    var lines = std.mem.tokenizeScalar(u8, expected, '\n');
    var count: usize = 0;
    for (db.definitions) |d| {
        if (q.kind(d) != .assoc_fn) continue;
        const sig = try q.signature(d);
        const s = q.types.get(sig.sig).sig;
        const line = lines.next() orelse return error.MissingSignature;
        var fields = std.mem.splitScalar(u8, line, '\t');
        var ok = std.mem.eql(u8, fields.next().?, if (sig.constness == .const_) "1" else "0");
        ok = std.mem.eql(u8, fields.next() orelse return error.MissingFlags, if (s.flags.is_unsafe) "1" else "0") and ok;
        for (q.types.items(s.tys)) |arg| ok = matches(q.types, arg.term(), fields.next() orelse return error.MissingType) and ok;
        if (!ok or fields.next() != null) {
            std.debug.print("signature {s} expected {s}\n", .{ q.text(q.name(d)), line });
            return error.SignatureMismatch;
        }
        count += 1;
    }
    if (lines.next() != null or count == 0) return error.SignatureCount;
    try w.print("items oracle: {d} signatures matched, {d} definitions, {d} bytes, {d} ns, {d:.2} MB/s per core\n", .{ count, cr.count(), source.len, elapsed, @as(f64, @floatFromInt(source.len)) * 1000 / @as(f64, @floatFromInt(elapsed)) });
    return 0;
}

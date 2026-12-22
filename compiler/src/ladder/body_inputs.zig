//! A package is the unit of scheduling. Builds share symbols within one
//! dependency closure, with dense crate ids in dependency order.
const std = @import("std");
const A = std.mem.Allocator;
const Io = std.Io;
const S = []const u8;
const path = std.fs.path;
const Session = @import("../rust/session.zig").Session;
const graph = @import("../rust/package/mod.zig");
const names = @import("../rust/names/crate.zig");
const cfg = @import("../rust/names/cfg.zig");
const manifest = @import("../front/manifest.zig");
const Edition = @import("../rust/ids.zig").Edition;

pub const Package = struct {
    root: S,
    corpus: ?S = null,
    workspace: ?S = null,
    libraries: []const *const names.Crate = &.{},
    base: ?*const @import("../rust/session.zig").Database = null,
    library_faults: usize = 0,

    fn less(_: void, x: Package, y: Package) bool {
        return std.mem.lessThan(u8, x.root, y.root);
    }
};

pub const Input = struct {
    crates: []const *const names.Crate,
    root: *const names.Crate,
    incomplete: ?S = null,
};

// names.Options.read has no context parameter. Resolution is synchronous.
threadlocal var active: ?Reader = null;
const Reader = struct {
    io: Io,
    root: S,

    fn inside(r: Reader, file: S) !void {
        if (file.len <= r.root.len or !std.mem.startsWith(u8, file, r.root) or !path.isSep(file[r.root.len])) return error.OutsideSourceRoot;
    }

    fn canonical(r: Reader, a: A, file: S) !S {
        if (!path.isAbsolute(file) or std.mem.indexOfScalar(u8, file, 0) != null) return error.InvalidSourcePath;
        try r.inside(try path.resolveAlloc(a, &.{file}));
        const real = try Io.Dir.cwd().realPathFileAlloc(r.io, file, a);
        try r.inside(real);
        return real;
    }

    fn read(a: A, file: S) anyerror!S {
        const r = active orelse return error.MissingBodyReader;
        const real = try r.canonical(a, file);
        if (!try regular(r.io, real)) return error.NotRegularFile;
        return Io.Dir.cwd().readFileAlloc(r.io, real, a, .limited(64 << 20));
    }
};

fn regular(io: Io, file: S) !bool {
    const stat = Io.Dir.cwd().statFile(io, file, .{ .follow_symlinks = false }) catch |err| switch (err) {
        error.FileNotFound => return false,
        else => return err,
    };
    return stat.kind == .file;
}

fn corpusRows(a: A, io: Io, base: S, tsv: S, out: *std.ArrayList(Package)) !void {
    const rows = try Io.Dir.cwd().readFileAlloc(io, tsv, a, .limited(16 << 20));
    var lines = std.mem.tokenizeAny(u8, rows, "\r\n");
    while (lines.next()) |line| {
        if (std.mem.indexOfAny(u8, line, "/\\\x00") != null) return error.BadCorpusRow;
        var fields = std.mem.splitScalar(u8, line, '\t');
        const name = fields.next() orelse return error.BadCorpusRow;
        _ = fields.next() orelse return error.BadCorpusRow;
        _ = fields.next() orelse return error.BadCorpusRow;
        const version = fields.next() orelse return error.BadCorpusRow;
        if (name.len == 0 or version.len == 0 or fields.next() != null) return error.BadCorpusRow;
        const dir = try std.fmt.allocPrint(a, "{s}-{s}", .{ name, version });
        try out.append(a, .{ .root = try path.join(a, &.{ base, "src", dir }), .corpus = base });
    }
}

pub fn collect(a: A, io: Io, roots: []const S) ![]const Package {
    var packages: std.ArrayList(Package) = .empty;
    for (roots) |root| {
        const base = try Io.Dir.cwd().realPathFileAlloc(io, root, a);
        const tsv = try path.join(a, &.{ base, "top5000.tsv" });
        if (try regular(io, tsv)) {
            try corpusRows(a, io, base, tsv, &packages);
            continue;
        }
        const cargo = try path.join(a, &.{ base, "Cargo.toml" });
        if (try regular(io, cargo)) {
            const bytes = try Io.Dir.cwd().readFileAlloc(io, cargo, a, .limited(16 << 20));
            const m = try manifest.parse(a, bytes);
            if (!m.has_workspace or m.package.name.len != 0) {
                const parent = path.dirname(base) orelse base;
                const workspace = if (try @import("names.zig").isVendored(a, io, parent)) parent else null;
                try packages.append(a, .{ .root = base, .workspace = workspace });
                continue;
            }
        }
        const first = packages.items.len;
        const vendored = try @import("names.zig").isVendored(a, io, base);
        var dir = try Io.Dir.cwd().openDir(io, base, .{ .iterate = true });
        defer dir.close(io);
        var it = dir.iterate();
        while (try it.next(io)) |entry| {
            if (entry.kind != .directory) continue;
            const child = try path.join(a, &.{ base, entry.name });
            if (try regular(io, try path.join(a, &.{ child, "Cargo.toml" }))) try packages.append(a, .{ .root = child, .workspace = if (vendored) base else null });
        }
        std.mem.sortUnstable(Package, packages.items[first..], {}, Package.less);
    }
    if (packages.items.len == 0) return error.EmptyCorpus;
    return packages.items;
}

// With --names-root, the first package supplies the full vendored
// dependency closure. Preserve dense ids, including non-prelude dependencies.
pub fn withLibraries(a: A, io: Io, roots: []const S, base: S, symbols: *names.Symbols) ![]const Package {
    if (roots.len < 2) return error.MissingPreludeAggregate;
    const boundary: Reader = .{ .io = io, .root = try Io.Dir.cwd().realPathFileAlloc(io, base, a) };
    const dir = try boundary.canonical(a, try Io.Dir.cwd().realPathFileAlloc(io, roots[0], a));
    const libs = try load(a, io, .{ .root = dir, .workspace = boundary.root }, symbols, false);
    const targets = try collect(a, io, roots[1..]);
    const packages = try a.dupe(Package, targets);
    var session = try Session.init(a, libs.crates);
    const db = try a.create(@import("../rust/session.zig").Database);
    db.* = try session.queries(1);
    var q = db.worker(a, 0);
    q.buildIndex() catch |err| switch (err) {
        error.OutOfMemory => return err,
        error.Reported, error.Cycle => if (!db.indexed) return error.IncompleteLibraryIndex,
    };
    for (packages) |*pkg| {
        pkg.libraries = libs.crates;
        pkg.base = db;
        pkg.library_faults = q.faults.items.len;
    }
    return packages;
}

pub fn load(a: A, io: Io, pkg: Package, symbols: *names.Symbols, unlocked: bool) !Input {
    const previous = active;
    defer active = previous;
    var session: Session = .{ .a = a, .symbols = symbols, .libraries = &.{} };
    if (pkg.libraries.len != 0) {
        if (pkg.workspace != null) return error.NestedLibraryWorkspace;
        session = try Session.init(a, pkg.libraries);
        if (session.symbols != symbols) return error.InvalidLibraryOrder;
    }
    if (pkg.workspace) |base| {
        active = .{ .io = io, .root = base };
        return fromUnits(&session, try Session.vendored(a, io, base, pkg.root, Reader.read), pkg.root, null);
    }
    if (pkg.corpus) |base| return planned(a, io, pkg.root, base, &session, unlocked);
    active = .{ .io = io, .root = pkg.root };
    const bytes = try Reader.read(a, try path.join(a, &.{ pkg.root, "Cargo.toml" }));
    const m = try manifest.parse(a, bytes);
    if (m.package.name.len == 0) return error.MissingPackage;
    if (m.package.inherits.contains(.edition)) return error.WorkspaceEdition;
    const ed = m.package.edition;
    const edition: Edition = if (ed.len == 0) .rust2015 else .fromString(ed);
    if (ed.len != 0 and !std.mem.eql(u8, edition.name(), ed)) return error.UnknownEdition;
    const name = try a.dupe(u8, m.lib_name orelse m.package.name);
    std.mem.replaceScalar(u8, name, '-', '_');
    const c = try session.add(.{
        .id = @fromBackingInt(@as(u32, @intCast(session.crates.items.len))),
        .libraries = session.libraries,
        .name = name,
        .symbols = symbols,
        .file = try path.join(a, &.{ pkg.root, m.lib_path orelse "src/lib.rs" }),
        .edition = edition,
        .read = Reader.read,
        .cfg = cfg.appleSilicon,
    });
    const scripted = if (m.package.build) |b| b.len != 0 else try regular(io, try path.join(a, &.{ pkg.root, "build.rs" }));
    return .{ .crates = session.crates.items, .root = c, .incomplete = if (scripted) "BuildOutputs" else if (m.dependencies.items.len != 0) "DependencyGraph" else if (m.default_features.items.len != 0) "DefaultFeatures" else null };
}

fn planned(a: A, io: Io, dir: S, base: S, session: *Session, unlocked: bool) !Input {
    const boundary: Reader = .{ .io = io, .root = base };
    const src = try boundary.canonical(a, try path.join(a, &.{ base, "src" }));
    const confined: Reader = .{ .io = io, .root = src };
    const root = try confined.canonical(a, dir);
    var cache: graph.Cache = .{ .a = a, .io = io, .src_dir = src, .index_dir = try boundary.canonical(a, try path.join(a, &.{ base, "index" })) };
    const units = try graph.plan(a, &cache, root, .{ .use_lock = !unlocked });
    return fromUnits(session, units, root, confined);
}

fn fromUnits(session: *Session, units: []const graph.Unit, root: S, confined: ?Reader) !Input {
    const a = session.a;
    const last = for (units, 0..) |unit, i| {
        if (std.mem.eql(u8, unit.package.dir, root) and (unit.target.kind == .lib or unit.target.kind == .proc_macro) and !unit.harness) break i;
    } else binary: {
        var sole: ?usize = null;
        for (units, 0..) |unit, i| {
            if (!std.mem.eql(u8, unit.package.dir, root) or unit.harness or unit.target.kind != .bin) continue;
            if (sole != null) return error.MultipleBinaryTargets;
            sole = i;
        }
        break :binary sole orelse return error.MissingBodyTarget;
    };
    var plan = try Session.Plan.init(a, units, last);
    var incomplete: ?S = null;
    while (plan.cursor <= last) {
        while (!plan.needed[plan.cursor]) plan.cursor += 1;
        const unit = units[plan.cursor];
        if (confined) |r| active = .{ .io = r.io, .root = try r.canonical(a, unit.package.dir) };
        if (unit.target.kind == .proc_macro and plan.cursor != last) incomplete = "ProcMacroDependency";
        if (unit.build_script != null) incomplete = "BuildOutputs";
        if (session.crates.items.len >= 2048) return error.TooManyCrates;
        const c = try plan.next(session, Reader.read) orelse return error.InvalidBuildOrder;
        if (confined == null) {
            if (c.table.prelude) |prelude| if (prelude.owner() == c.options.id) {
                session.libraries = try std.mem.concat(a, *const names.Crate, &.{ session.libraries, &.{c} });
            };
        }
    }
    return .{ .root = plan.built[last] orelse return error.InvalidBuildOrder, .crates = session.crates.items, .incomplete = incomplete };
}

test "rust.body graph inputs preserve download order and confine source reads" {
    const t = std.testing;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    try tmp.dir.createDirPath(t.io, "src/z-1.0.0/src");
    try tmp.dir.createDirPath(t.io, "index");
    try tmp.dir.writeFile(t.io, .{ .sub_path = "top5000.tsv", .data = "z\t2\t1\t1.0.0\na\t1\t1\t2.0.0\n" });
    try tmp.dir.writeFile(t.io, .{ .sub_path = "src/z-1.0.0/Cargo.toml", .data = "[package]\nname = \"z\"\nversion = \"1.0.0\"\nedition = \"2021\"\n" });
    try tmp.dir.writeFile(t.io, .{ .sub_path = "src/z-1.0.0/src/lib.rs", .data = "pub fn f() {}" });
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const root = try tmp.dir.realPathFileAlloc(t.io, ".", a);
    const packages = try collect(a, t.io, &.{root});
    try t.expectEqual(2, packages.len);
    try t.expectEqualStrings("z-1.0.0", path.basename(packages[0].root));
    const r: Reader = .{ .io = t.io, .root = packages[0].root };
    try t.expectError(error.OutsideSourceRoot, r.canonical(a, try path.join(a, &.{ packages[0].root, "..", "..", "top5000.tsv" })));
    const symbols = try a.create(names.Symbols);
    try symbols.init(a);
    const input = try load(a, t.io, packages[0], symbols, false);
    try t.expectEqual(1, input.crates.len);
    try t.expect(input.root == input.crates[0] and input.incomplete == null);
}

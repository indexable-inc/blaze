//! The macro crates of packages for another system, as `host.macros.face` writes them. A crate is read once with the
//! library of this system, however many packages and lanes ask.
const std = @import("std");
const general = @import("../fast/general.zig").general;
const session = @import("../rust/session.zig");
const macros = @import("../rust/host/macros.zig");
const files = @import("files.zig");
const Library = @import("library.zig").Library;
const project = @import("package.zig");
const A = std.mem.Allocator;
const S = []const u8;
const fs = std.fs;

pub const Faces = struct {
    io: std.Io,
    /// The library's source, or null in tests that have none.
    dir: ?S,
    /// Holds outputs of the library's scripts.
    home: ?S,
    lock: std.Io.Mutex = .init,
    memory: std.heap.ArenaAllocator = .init(general),
    library: ?Library = null,
    known: std.AutoHashMapUnmanaged(session.Key, macros.Face) = .empty,

    pub fn deinit(f: *Faces) void {
        if (f.library) |*l| l.front.lane.deinit();
        f.memory.deinit();
    }

    /// By unit. The declarations and their writer languages live as long as `f`.
    pub fn of(f: *Faces, a: A, ready: *const project.Ready, o: project.Options) ![]const ?macros.Face {
        const out = try a.alloc(?macros.Face, ready.plan.units.len);
        @memset(out, null);
        f.lock.lockUncancelable(f.io);
        defer f.lock.unlock(f.io);
        var missing: std.ArrayList(usize) = .empty;
        for (try ready.plan.crossing(a, o.graph.target)) |i| {
            out[i] = f.known.get(ready.keys[i]) orelse {
                try missing.append(a, i);
                continue;
            };
        }
        if (missing.items.len == 0) return out;
        const keep = f.memory.allocator();
        const here = o.graph.host;
        if (f.library == null) {
            if (f.dir) |dir| {
                f.library = try .open(keep, general, f.io, dir, .{ .host = here, .target = here }, f.home, o.pool);
            }
        }
        var arena = std.heap.ArenaAllocator.init(general);
        defer arena.deinit();
        const scratch = arena.allocator();
        // Nearly every macro crate writes its macros itself, and what it is made of can be large.
        const alone = try scratch.dupe(@import("../rust/package/units.zig").Unit, ready.plan.units);
        for (missing.items) |i| alone[i].dependencies = &.{};
        var made: usize = 0;
        for ([_]bool{ true, false }) |try_alone| {
            if (missing.items.len == made) break;
            const asked = missing.items[made..];
            var plan = try session.Plan.init(scratch, if (try_alone) alone else ready.plan.units, asked);
            plan.scripts = ready.plan.scripts;
            plan.why = ready.plan.why;
            plan.macros = ready.plan.macros;
            plan.scoring = ready.plan.scoring;
            var front = if (f.library) |*l|
                try l.program(scratch, general)
            else
                try session.Session.init(scratch, &.{});
            defer front.lane.deinit();
            _ = try files.build(&plan, &front, ready.reader(f.io), o.pool);
            for (asked, 0..) |i, n| {
                const c = plan.built[i].?;
                if (try_alone and !macros.complete(c)) continue;
                const face = try macros.face(keep, c);
                try f.known.put(keep, ready.keys[i], face);
                out[i] = face;
                std.mem.swap(usize, &asked[n], &missing.items[made]);
                made += 1;
            }
        }
        return out;
    }
};

test "rust.check a package for another system has the macros of this one and nothing else of it" {
    const t = std.testing;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    for ([_][3]S{
        .{
            "app",
            "[dependencies]\nmade={path='../made'}\nboth={path='../both'}\n",
            "use made::{Give, at, inspect}; use both::THERE; struct Give;",
        },
        // The library of its dependency writes one of its macros.
        .{
            "made",
            "[lib]\nproc-macro=true\n[dependencies]\nboth={path='../both'}\n",
            \\use both::HERE; both::made!(at);
            \\#[proc_macro_derive(Give, attributes(give))] pub fn give(i: u8) -> u8 { i }
            \\#[rustc_builtin_macro(include)] macro_rules! include { () => {} }
            \\include!("macros.bl");
            ,
        },
        .{
            "both",
            "",
            "#[macro_export] macro_rules! made { ($n:ident) => { #[proc_macro] pub fn $n(i: u8) -> u8 { i } } } #[cfg(target_os = \"macos\")] pub const HERE: u8 = 1; #[cfg(not(target_os = \"macos\"))] pub const THERE: u8 = 1;",
        },
    }) |crate| {
        try tmp.dir.createDirPath(t.io, try fs.path.join(a, &.{ crate[0], "src" }));
        try tmp.dir.writeFile(t.io, .{
            .sub_path = try fs.path.join(a, &.{ crate[0], "Cargo.toml" }),
            .data = try std.fmt.allocPrint(a, "[package]\nname='{s}'\nversion='1.0.0'\nedition='2021'\n{s}", .{
                crate[0],
                crate[1],
            }),
        });
        try tmp.dir.writeFile(t.io, .{
            .sub_path = try fs.path.join(a, &.{ crate[0], "src", "lib.rs" }),
            .data = crate[2],
        });
    }
    try tmp.dir.writeFile(t.io, .{
        .sub_path = try fs.path.join(a, &.{ "made", "src", "macros.bl" }),
        .data = "#[proc_macro_attribute] pub fn inspect(_: u8, i: u8) -> u8 { i }",
    });
    const base = try tmp.dir.realPathFileAlloc(t.io, ".", a);
    var cache: @import("../rust/package/mod.zig").Cache = .{
        .until = null,
        .a = a,
        .io = t.io,
        .src_dir = try fs.path.join(a, &.{ base, "src" }),
        .index_dir = try fs.path.join(a, &.{ base, "index" }),
    };
    var faces: Faces = .{ .io = t.io, .dir = null, .home = null };
    defer faces.deinit();
    var o: project.Options = .{
        .dir = try fs.path.join(a, &.{ base, "app" }),
        .backing = t.allocator,
        .roots = &.{base},
        .goal = .main,
        .graph = .{ .host = "aarch64-apple-darwin", .target = "x86_64-unknown-linux-gnu", .use_lock = false },
        .faces = &faces,
    };
    // The macro crate runs here, where an address has eight bytes, whatever it has where the package runs.
    for ([_]S{
        "x86_64-unknown-linux-gnu",
        "x86_64-unknown-linux-gnu",
        "wasm32-unknown-unknown",
    }, [_]u8{ 8, 8, 4 }) |target, word| {
        o.graph.target = target;
        var p = try project.Package.open(a, null, &cache, null, o);
        defer p.release();
        var seen: usize = 0;
        for (p.plan.units, p.plan.built) |u, built| {
            if (u.host and u.target.kind != .proc_macro) {
                try t.expectEqual(null, built);
                continue;
            }
            const c = built.?;
            seen += 1;
            try t.expectEqual(word, c.options.word);
            if (u.target.kind == .proc_macro) {
                const list = try macros.registered(a, c);
                try t.expectEqual(3, list.len);
                const inspect = c.lookup(c.table.root, .macros, try c.intern("inspect")).?.def;
                for (list) |m| try t.expectEqual(m.def == inspect, m.blaze_file);
            }
            for (c.faults()) |f| std.debug.print("{s}: {t}: {s}\n", .{ u.crate_name, f.code, f.text });
            // A derive and a type can have one name.
            try t.expectEqual(0, c.faults().len);
        }
        try t.expectEqual(3, seen);
        try t.expectEqual(1, faces.known.count());
        // Whoever forgets the rule hears of it by name.
        var plan = (try project.Ready.of(a, &cache, null, o)).plan;
        var front = try session.Session.init(a, &.{});
        front.triple = target;
        const previous = files.enter(.{ .io = t.io, .roots = &.{base} });
        defer _ = files.enter(previous);
        try t.expectError(error.UnitOfAnotherSystem, plan.next(&front, files.Reader.read));
    }
    o.faces = null;
    try t.expectError(error.UnitOfAnotherSystem, project.Package.open(a, null, &cache, null, o));
    o.faces = &faces;
    o.dir = try fs.path.join(a, &.{ base, "made" });
    try t.expectError(error.UnitOfAnotherSystem, project.Package.open(a, null, &cache, null, o));
}

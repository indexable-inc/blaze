//! `front.zig` with the questions about its crates.
const std = @import("std");
const front = @import("front.zig");
const A = std.mem.Allocator;
const Str = []const u8;
const Crate = @import("names/crate.zig").Crate;
const Global = ty.Global;
const Unit = @import("package/mod.zig").Unit;
pub const Database = items.CrateDatabase;
pub const Common = @import("mono/record.zig").Common;
pub const most_crates = items.most_crates;
pub const Key = front.Key;
pub const Def = @import("ids.zig").Def;
pub const Plan = front.Plan;
pub const pinned = front.pinned;
const ScriptFacts = front.ScriptFacts;
const WorkPool = @import("../fast/work_pool.zig").WorkPool;
pub const mainUnits = front.mainUnits;
const ty = @import("types/ty.zig");
const items = @import("items/mod.zig");
const heap = std.heap;
const mem = std.mem;
pub const Session = front.Front(struct {
    pub const Database = items.CrateDatabase;
    pub const Global = ty.Global;
    /// Terms and instances for the crates that keep their numbers. `own` are the numbers of the others.
    pub const Shared = struct { of: *Common, own: ty.Global.Numbers };
    pub const Above = items.CrateDatabase.Above;
    pub const queries = ask;
});

fn ask(s: *Session, lanes: u32) !Database {
    // The front of the plan is built. A crate added later fills a new lane.
    s.lane.release();
    const counts = try s.a.alloc(usize, s.crates.items.len);
    for (s.crates.items, counts) |c, *count| {
        count.* = c.rows.len + if (c.options.again) @import("names/splice.zig").spare else @as(usize, 0);
    }
    if (s.global == null) {
        const g = try s.a.create(Global);
        if (s.base) |b| try g.initAbove(s.a, b.types.global, b.offsets.len) else {
            try g.init(s.a);
            if (s.crates.items.len != 0) g.word = s.crates.items[0].options.word;
        }
        for (s.crates.items) |c| if (c.options.word != g.word) return error.MixedTargets;
        if (s.common) |c| {
            g.insert(&c.of.words, &c.own);
        }
        s.global = g;
    }
    var db = try Database.initWithBase(
        s.a,
        s.lane.scratch.child,
        s.symbols,
        s.global.?,
        s.crates.items,
        counts,
        lanes,
        s.base,
        s.above orelse &@import("mono/mod.zig").above,
    );
    if (s.common) |c| db.common = c.of;
    return db;
}

test "rust.session plans host macros, skips unrelated targets and shares item queries" {
    const t = std.testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const Fixture = struct {
        fn read(_: A, file: Str) !Str {
            if (mem.eql(u8, file, "input")) {
                return "#![blaze::arbitrary_ints] pub struct Marker; fn broken(_: Missing) {} extern \"Rust\" { #[lang=\"copy\"] fn hook(); } extern \"Rust\" { #[lang=\"copy\"] fn again(); } impl u24 {}";
            }
            if (mem.eql(u8, file, "host")) {
                return "#[cfg(proc_macro)] pub fn build(x: dep::Marker) { let _ = [0; 2]; } mod u8 {} macro_rules! ident { ($t:ty)=>{$t} } fn typed(_:ident!(u8)) {}";
            }
            if (mem.eql(u8, file, "dir/script")) return "abc";
            if (mem.eql(u8, file, "dir/changed")) return "abcd";
            if (mem.eql(u8, file, "shared/include")) return "included";
            return error.FileNotFound;
        }

        fn unit(name: Str) Unit {
            return .{
                .package = .{ .name = name, .version = "1.0.0" },
                .target = .{ .kind = .lib, .name = name, .path = name },
                .crate_name = name,
                .root = name,
                .edition = .rust2021,
                .features = &.{},
                .cfgs = &.{},
                .env = &.{},
                .run_env = &.{},
                .dependencies = &.{},
                .build_script = null,
                .host = true,
                .harness = false,
            };
        }
    };
    var units = [_]Unit{ Fixture.unit("unrelated"), Fixture.unit("input"), Fixture.unit("host") };
    units[0].target.kind = .build;
    const facts: ScriptFacts = .{
        .digest = "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad".*,
        .includes = &.{.{
            .path = "../shared/include",
            .digest = "7f0f70e643bcb02dfc5f7e678cc06d692e53875ee9ead594e50bae7d3354b305".*,
        }},
        .archs = &.{"known"},
        .cfgs = &.{"enabled"},
        .when = &.{ .{ .input = "X", .cfg = "has_x" }, .{ .input = "Z", .cfg = "has_z" } },
        .forward = &.{.{ .input = "X", .output = "Y" }},
    };
    var example = units[1];
    units[0].root = "dir/changed";
    try facts.apply(a, &example, units[0], Fixture.read);
    units[0].root = "dir/script";
    units[0].run_env = &.{.{ .name = "CARGO_CFG_TARGET_ARCH", .value = "other" }};
    try facts.apply(a, &example, units[0], Fixture.read);
    try t.expectEqual(0, example.cfgs.len);
    units[0].run_env = &.{.{ .name = "CARGO_CFG_TARGET_ARCH", .value = "known" }};
    try t.expectError(error.MissingBuildScriptInput, facts.apply(a, &example, units[0], Fixture.read));
    units[0].run_env = &.{
        .{ .name = "CARGO_CFG_TARGET_ARCH", .value = "known" },
        .{ .name = "X", .value = "supplied" },
    };
    try facts.apply(a, &example, units[0], Fixture.read);
    try t.expectEqual(2, example.cfgs.len);
    try t.expectEqualStrings("enabled", example.cfgs[0]);
    try t.expectEqualStrings("has_x", example.cfgs[1]);
    try t.expectEqualStrings("Y", example.env[0].name);
    try t.expectEqualStrings("supplied", example.env[0].value);
    units[1].build_script = 0;
    var partial = try Plan.init(a, &units, &.{1});
    var measured = try Session.init(a, &.{});
    try t.expectError(error.MissingBuildScriptOutput, partial.next(&measured, Fixture.read));
    partial.scoring = true;
    try t.expect(try partial.next(&measured, Fixture.read) != null);
    units[1].build_script = null;
    units[2].target.kind = .proc_macro;
    units[2].cfgs = &.{"proc_macro"};
    units[2].dependencies = &.{.{ .extern_name = "dep", .unit = 1 }};
    var p = try Plan.init(a, &units, &.{2});
    var s = try Session.init(a, &.{});
    const dep = (try p.next(&s, Fixture.read)).?;
    var prefix = try s.queries(1);
    var previous = prefix.worker(a, 0);
    try previous.buildIndex();
    s.base = &prefix;
    const root = (try p.next(&s, Fixture.read)).?;
    try t.expect(try p.next(&s, Fixture.read) == null);
    try t.expectEqual(6, root.rows.len);
    var db = try s.queries(1);
    var q = db.worker(a, 0);
    try t.expect(dep.faults().len != 0);
    try t.expect(q.lang(.copy) == null);
    try q.buildIndex();
    const candidates = q.inherentImpls(.{ .arbitrary_int = .{ .signed = false, .bits = 24 } });
    try t.expectEqual(1, candidates.len);
    const integer = q.types.get((try q.impl(candidates[0])).self).arbitrary_int.value;
    try t.expect(!integer.signed and integer.bits == 24);
    try t.expectEqual(0, q.inherentImpls(.{ .arbitrary_int = .{ .signed = true, .bits = 24 } }).len);
    try t.expectError(error.Reported, q.answer(dep.children(dep.table.root)[1]));
    try q.answer(root.children(root.table.root)[0]);
    try q.answer(root.children(root.table.root)[3]);
    const len = root.children(root.children(root.table.root)[0])[0];
    try t.expectEqual(ty.Term.prim(.usize), try q.typeOf(len));
    const sig = try q.signature(root.children(root.table.root)[0]);
    const input = q.types.items(q.types.get(sig.sig).sig.tys)[0].term();
    try t.expectEqual(dep.children(dep.table.root)[0], q.types.get(input).adt.def);
    units[2].dependencies = &.{.{ .extern_name = "cycle", .unit = 2 }};
    try t.expectError(error.InvalidBuildOrder, Plan.init(a, &units, &.{2}));
}

test "rust.session sibling closures share an inferred parent signature table" {
    const t = std.testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var s = try Session.init(a, &.{});
    const fixture = struct {
        fn read(_: A, _: Str) !Str {
            return "fn run(y:i32)->i32 { let a=|x:i32| x+y; let b=|x:i32| x+1; b(a(2)) }";
        }
    };
    const cr = try s.add(.{
        .symbols = s.symbols,
        .id = @fromBackingInt(0),
        .name = "client",
        .file = "file",
        .read = fixture.read,
        .edition = .rust2021,
    });
    const owner = cr.children(cr.table.root)[0];
    const defs = cr.children(owner);
    try t.expectEqual(2, defs.len);
    var db = try s.queries(1);
    var q = db.worker(a, 0);
    q.query_scratch = t.allocator;
    defer @import("body/mod.zig").stored.release(&q);
    try t.expectError(error.Reported, q.signature(defs[0]));
    try q.buildIndex();
    for (defs, 0..) |d, i| {
        const sig = try q.signature(d);
        const types = q.types.items(q.types.get(sig.sig).sig.tys);
        try t.expectEqual(2, types.len);
        for (types) |arg| try t.expectEqual(ty.Term.prim(.i32), arg.term());
        try t.expectEqual(1 - i, q.types.items((try q.callable(d)).captures).len);
    }
    try t.expectEqual((try q.closures(owner)).ptr, (try q.closures(owner)).ptr);
}

test "rust.session threads build the same crates in the plan's order" {
    const t = std.testing;
    const Source = struct {
        const text = std.StaticStringMap(Str).initComptime(.{
            .{
                "/s/core/lib.rs",
                "#![no_core] #[macro_use] mod m; pub mod prelude { pub mod rust_2021 { pub use crate::a::Shared; } } #[prelude_import] use prelude::rust_2021::*; pub mod a; pub mod b; #[cfg(off)] mod absent; #[path=\"odd/place.rs\"] pub mod c; #[path=\"odd/place.rs\"] pub mod again; mod missing; mod twice;",
            },
            .{ "/s/core/m.rs", "macro_rules! make { ($x:ident) => { pub struct $x; mod late; } }" },
            .{ "/s/core/a.rs", "pub struct Shared; make!(Made); pub mod deep { pub mod er; }" },
            .{ "/s/core/a/late.rs", "pub struct Late;" },
            .{ "/s/core/a/deep/er.rs", "pub fn er(x: crate::b::B) {}" },
            .{ "/s/core/b/mod.rs", "pub struct B; mod bad;" },
            .{ "/s/core/b/bad.rs", "fn (" },
            .{ "/s/core/odd/place.rs", "#[derive(Nope)] pub struct Placed; mod beside;" },
            .{ "/s/core/odd/beside.rs", "pub struct Beside;" },
            .{ "/s/core/twice.rs", "" },
            .{ "/s/core/twice/mod.rs", "" },
            .{ "/s/other/lib.rs", "#![no_core] pub struct Other(Shared);" },
            .{ "/s/left/lib.rs", "#![no_std] pub fn left(x: Shared) {} mod one; mod two;" },
            .{ "/s/left/one.rs", "pub struct One;" },
            .{ "/s/left/two.rs", "use crate::one::One; fn f(x: One) {}" },
            .{ "/s/top/lib.rs", "#![no_std] pub fn top(x: Shared) { left::left(x) }" },
        });
        pub fn enter(_: @This(), _: usize) void {}
        pub fn leave(_: @This()) void {}

        fn read(_: A, file: Str) !Str {
            return text.get(file) orelse error.FileNotFound;
        }

        fn unit(name: Str, root: Str, dependencies: []const @import("package/units.zig").Dependency) Unit {
            return .{
                .package = .{ .name = name, .version = "1.0.0" },
                .target = .{ .kind = .lib, .name = name, .path = root },
                .crate_name = name,
                .root = root,
                .edition = .rust2021,
                .features = &.{},
                .cfgs = &.{},
                .env = &.{},
                .run_env = &.{},
                .dependencies = dependencies,
                .build_script = null,
                .host = false,
                .harness = false,
            };
        }

        fn describe(a: A, s: *const Session) !Str {
            var out: std.Io.Writer.Allocating = .init(a);
            const w = &out.writer;
            for (s.crates.items, 0..) |c, i| {
                try t.expectEqual(i, @backingInt(c.options.id));
                try w.print("{s} {d}/{d}\n", .{ c.options.name, c.resolved, c.total });
                for (c.options.libraries) |lib| try w.print(" sees {s}\n", .{lib.options.name});
                for (c.sources()) |x| {
                    try w.print(" {s} {d}\n", .{ if (x.from == .file) x.from.file else "call", x.tree.len() });
                }
                for (0..c.rows.len) |n| {
                    const r = c.rows.get(n);
                    try w.print(" {s} {t} {any} {any}\n", .{ c.text(r.name), r.kind, r.parent, r.place });
                }
                for (c.faults()) |f| try w.print(" {t} {s} {any}\n", .{ f.code, f.text, f.place });
            }
            return out.written();
        }
    };
    const units = [_]Unit{
        Source.unit("core", "/s/core/lib.rs", &.{}),
        Source.unit("other", "/s/other/lib.rs", &.{}),
        Source.unit("left", "/s/left/lib.rs", &.{.{ .extern_name = "core", .unit = 0 }}),
        Source.unit("unused", "/s/unused/lib.rs", &.{}),
        Source.unit(
            "top",
            "/s/top/lib.rs",
            &.{ .{ .extern_name = "left", .unit = 2 }, .{ .extern_name = "other", .unit = 1 } },
        ),
    };
    const pool = try WorkPool.init(t.allocator, t.io, 4);
    defer pool.deinit();
    var want: ?Str = null;
    var kept = heap.ArenaAllocator.init(t.allocator);
    defer kept.deinit();
    for (0..40) |round| {
        var arena = heap.ArenaAllocator.init(t.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        var s = try Session.init(a, &.{});
        defer s.lane.deinit();
        var p = try Plan.init(a, &units, &.{4});
        if (round != 0) try p.all(&s, pool, Source.read, Source{}, null);
        while (try p.next(&s, Source.read)) |_| {}
        try t.expectEqual(4, s.crates.items.len);
        const got = try Source.describe(a, &s);
        if (want) |x| try t.expectEqualStrings(x, got) else want = try kept.allocator().dupe(u8, got);
    }
    // `other` depends on nothing, so no prelude reaches it. `top` gets the one of `left`.
    try t.expect(mem.find(u8, want.?, "other 0/1\n") != null);
    try t.expect(mem.find(u8, want.?, " sees core") != null);
}

test "rust.session a procedural macro crate sees the proc_macro library, another crate does not" {
    const t = std.testing;
    const Source = struct {
        fn read(_: A, file: Str) !Str {
            return if (mem.eql(u8, file, "library"))
                "#![feature(no_core)] #![no_core] pub struct TokenStream;"
            else
                "#![feature(no_core)] #![no_core] use proc_macro::TokenStream; fn f(_: TokenStream) {}";
        }
    };
    for ([_]bool{ true, false }) |macros| {
        var arena = heap.ArenaAllocator.init(t.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        var first = try Session.init(a, &.{});
        defer first.lane.deinit();
        const library = try first.add(.{
            .symbols = first.symbols,
            .id = @fromBackingInt(0),
            .name = "proc_macro",
            .file = "library",
            .read = Source.read,
            .edition = .rust2021,
        });
        var s = try Session.init(a, &.{library});
        defer s.lane.deinit();
        const units = [_]Unit{.{
            .package = .{ .name = "m", .version = "1.0.0" },
            .target = .{ .kind = if (macros) .proc_macro else .lib, .name = "m", .path = "m" },
            .crate_name = "m",
            .root = "m",
            .edition = .rust2018,
            .features = &.{},
            .cfgs = &.{},
            .env = &.{},
            .run_env = &.{},
            .dependencies = &.{},
            .build_script = null,
            .host = true,
            .harness = false,
        }};
        var p = try Plan.init(a, &units, &.{0});
        const c = (try p.next(&s, Source.read)).?;
        try t.expectEqual(macros, c.faults().len == 0);
    }
}

test "rust.session allocation failure never registers an incomplete crate" {
    const t = std.testing;
    const Fixture = struct {
        fn read(_: A, _: Str) !Str {
            return "pub struct Item<T> { value: T }";
        }

        fn run(backing: A) !void {
            var arena = heap.ArenaAllocator.init(backing);
            defer arena.deinit();
            var session = try Session.init(arena.allocator(), &.{});
            const crate = session.add(.{
                .symbols = session.symbols,
                .id = @fromBackingInt(0),
                .name = "client",
                .file = "lib.rs",
                .read = read,
                .edition = .rust2021,
            }) catch |err| {
                try t.expectEqual(0, session.crates.items.len);
                return err;
            };
            try t.expectEqual(0, crate.faults().len);
            var db = try session.queries(1);
            try t.expectEqual(1, db.offsets.len);
            try t.expectEqual(crate.count(), db.definitions.len);
            const item = crate.children(crate.table.root)[0];
            // Force the query to request its own storage. After a failure a
            // fresh worker must be able to fill the same slot in the same DB.
            var answers = heap.ArenaAllocator.init(backing);
            defer answers.deinit();
            var q = db.worker(answers.allocator(), 0);
            const result = q.generics(item) catch |err| {
                try t.expect(db.memo.clean(.generics, db.position(item)) == null);
                var recovery = heap.ArenaAllocator.init(t.allocator);
                defer recovery.deinit();
                var retry = db.worker(recovery.allocator(), 0);
                try t.expectEqual(1, (try retry.generics(item)).own.len);
                try t.expectEqual(0, retry.faults.items.len);
                return err;
            };
            try t.expectEqual(1, result.own.len);
            try t.expect(result == db.memo.clean(.generics, db.position(item)).?);
        }
    };
    try t.checkAllAllocationFailures(t.allocator, Fixture.run, .{});
}

//! A check that starts from the last one says what a check from nothing says, and asks little.
const std = @import("std");
const check = @import("../check.zig");
const reuse = @import("../reuse.zig");
const Session = @import("../session.zig").Session;
const Database = @import("../session.zig").Database;
const Def = ids.Def;
const prelude = @import("programs.zig").items;
const A = std.mem.Allocator;
const S = []const u8;
const ids = @import("../ids.zig");
const builtin = @import("../names/builtin.zig");
const ArrayList = std.ArrayList;
const debug = std.debug;
const heap = std.heap;
const testing = std.testing;

threadlocal var text: S = "";
threadlocal var schema: S = "";

fn read(_: A, file: S) !S {
    if (std.mem.eql(u8, file, "schema")) return schema;
    return text;
}

test "rust.reuse field obligations determine impl overlap" {
    var arena: heap.ArenaAllocator = .init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const prefix = prelude ++
        \\#[lang="blaze_field"] trait Member<Base> { type Value; }
        \\trait Mark {} impl Mark for i32 {}
        \\trait Pick {} struct Wrap<T>(T);
        \\impl<T> Pick for Wrap<T> where for<K: Member<T>> K::Value: Mark {}
        \\impl Pick for Wrap<Row> {}
        \\struct Row { pub x: i32,
    ;
    const apart = try Run.in(a, .blaze, prefix ++ "pub y: bool }", &.{}, .flow);
    try testing.expectEqual(0, apart.status);
    const overlap = try Run.in(a, .blaze, prefix ++ "}", try apart.left(a, &.{}), .flow);
    try testing.expect(std.mem.indexOf(u8, overlap.report, "E0119") != null);
}

test "rust.reuse adding a field invalidates a caller's finite proof" {
    var arena: heap.ArenaAllocator = .init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const prefix = prelude ++
        \\#[lang="copy"] trait Copy {} #[lang="drop"] trait Drop { fn drop(&mut self); }
        \\#[lang="blaze_field"] trait Member<Base> { type Value; }
        \\trait Mark {} impl Mark for i32 {}
        \\fn need<T>() where for<K: Member<T>> K::Value: Mark {}
        \\fn call() { need::<Row>(); }
        \\fn apart() {}
        \\struct Row { pub ok: i32,
    ;
    const first = try Run.in(a, .blaze, prefix ++ "}", &.{}, .flow);
    errdefer debug.print("initial check:\n{s}", .{first.report});
    try testing.expectEqual(0, first.status);
    const edited = prefix ++ "pub bad: bool }";
    const again = try Run.in(a, .blaze, edited, try first.left(a, &.{}), .flow);
    const fresh = try Run.in(a, .blaze, edited, null, .flow);
    try testing.expectEqual(1, again.status);
    try testing.expectEqualStrings(fresh.report, again.report);
    try testing.expect(std.mem.indexOf(u8, again.bodies, "call") != null);
}

const Run = struct {
    status: u8,
    total: usize,
    /// Everything that a person would read, in order.
    report: S,
    past: reuse.Past,
    /// The bodies that were checked.
    bodies: S,

    /// One lane, so that the order of the reports is no accident. `a` keeps the answer. Null keeps nothing for a next
    /// check either: that one is the judge of the others.
    fn of(a: A, source: S, before: ?[]align(16) const u8) !Run {
        return deep(a, source, before, .flow);
    }

    /// A build keeps the graphs and a check does not, and each starts from what the other left.
    fn deep(a: A, source: S, before: ?[]align(16) const u8, depth: check.Depth) !Run {
        return in(a, .rust2024, source, before, depth);
    }

    fn in(a: A, edition: ids.Edition, source: S, before: ?[]align(16) const u8, depth: check.Depth) !Run {
        return crates(a, .{ .edition = edition, .source = source }, before, depth);
    }

    /// `env` and `cfg` are what a build script of the lowest crate printed.
    const Crates = struct {
        edition: ids.Edition = .rust2021,
        source: S,
        /// `dep`.
        below: ?S = null,
        env: []const builtin.Env = &.{},
        cfg: @import("../names/cfg.zig").Set = .{},
    };

    fn crates(a: A, given: Crates, before: ?[]align(16) const u8, depth: check.Depth) !Run {
        var arena: heap.ArenaAllocator = .init(testing.allocator);
        defer arena.deinit();
        const mem = arena.allocator();
        text = given.source;
        var s: Session = try .init(mem, &.{});
        var all: ArrayList(check.Root) = .empty;
        if (given.below) |source| {
            try all.append(mem, .{ .crate = try s.add(.{
                .symbols = s.symbols,
                .id = @fromBackingInt(0),
                .name = "dep",
                .file = "dep.rs",
                .read = read,
                .source = source,
                .edition = given.edition,
                .env = given.env,
                .cfg = given.cfg,
            }) });
        }
        const deps = try mem.alloc(@import("../names/crate.zig").Dependency, all.items.len);
        for (deps, all.items) |*dep, unit| dep.* = .{ .name = "dep", .crate = unit.crate };
        try all.append(mem, .{ .crate = try s.add(.{
            .symbols = s.symbols,
            .id = @fromBackingInt(@as(u32, @intCast(deps.len))),
            .name = "small",
            .file = "small.rs",
            .read = read,
            .edition = given.edition,
            .deps = deps,
            .env = if (deps.len == 0) given.env else &.{},
            .cfg = if (deps.len == 0) given.cfg else .{},
        }) });
        var db = try s.queries(1);
        var past: reuse.Past = .{ .key = @splat(7), .bytes = before orelse &.{} };
        const found = try check.program(
            mem,
            testing.allocator,
            &db,
            all.items,
            .{},
            if (before == null) null else &past,
            depth,
            null,
        );
        var out: ArrayList(u8) = .empty;
        try out.print(a, "{d} of {d} right\n", .{ found.checked, found.bodies });
        for (found.faults) |f| {
            const at = if (f.at) |x| try x.crate.find(x.place, x.token) else null;
            try out.print(a, "{t} {s} {s} {s} {any} {d}\n", .{
                f.cause, f.reason,  f.left,
                f.right, f.certain, if (at) |x| x.offset else 0,
            });
        }
        var bodies: ArrayList(u8) = .empty;
        if (past.left) |x| {
            const to = try a.alignedAlloc(u8, .@"16", x.len);
            @memcpy(to, x);
            past.left = to;
        }
        for (past.bodies) |d| {
            if (db.crates.unkept[d.crate].column(d, .parent) != Def.none) {
                try bodies.print(a, "{s}{s}", .{ if (bodies.items.len == 0) "" else " ", try path(mem, &db, d) });
            }
        }
        past.bodies = &.{};
        return .{
            .total = found.bodies,
            .status = found.status(),
            .report = out.items,
            .past = past,
            .bodies = bodies.items,
        };
    }

    fn path(a: A, db: *Database, d: Def) A.Error!S {
        const c = db.crates.unkept[d.crate];
        const row = c.row(d);
        const own = if (row.name == .empty) @tagName(row.kind) else c.symbols.get(row.name);
        const up = row.parent;
        return if (c.column(up, .parent) == Def.none)
            own
        else
            std.fmt.allocPrint(a, "{s}.{s}", .{ try path(a, db, up), own });
    }

    /// What the next check starts from.
    fn left(r: *const Run, a: A, before: []align(16) const u8) ![]align(16) const u8 {
        const new = r.past.left orelse return before;
        const out = try a.alignedAlloc(u8, .@"16", new.len);
        @memcpy(out, new);
        return out;
    }
};

/// What a build script printed, and a file that the crate includes.
const Printed = struct {
    env: []const builtin.Env = hash("abc"),
    flags: []const S = &.{},
    file: S = "",

    fn hash(comptime value: S) []const builtin.Env {
        return &.{.{ .key = "HASH", .value = value }};
    }
};
const Told = struct {
    below: S,
    above: S = "",
    first: Printed = .{},
    then: Printed,
    /// The bodies that are checked then.
    checked: S,
    right: bool = true,
};

fn each(head: S, case: Told, tail: S) !void {
    const t = testing;
    var arena: heap.ArenaAllocator = .init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    errdefer debug.print("{s}\n{s}\n", .{ case.below, case.above });
    defer schema = "";
    const below = try std.mem.concat(a, u8, &.{ head, case.below });
    const above = try std.mem.concat(a, u8, &.{ case.above, tail });
    const given = struct {
        fn of(printed: *const Printed, dep: S, own: S) Run.Crates {
            schema = printed.file;
            return .{ .source = own, .below = dep, .env = printed.env, .cfg = .{ .flags = printed.flags } };
        }
    }.of;
    const first = try Run.crates(a, given(&case.first, below, above), &.{}, .flow);
    errdefer debug.print("{s}", .{first.report});
    try t.expectEqual(0, first.status);
    const before = try first.left(a, &.{});
    const again = try Run.crates(a, given(&case.then, below, above), before, .flow);
    const fresh = try Run.crates(a, given(&case.then, below, above), null, .flow);
    errdefer debug.print("then {s}checks {s}\n", .{ fresh.report, again.bodies });
    try t.expectEqualStrings(fresh.report, again.report);
    try t.expectEqual(case.right, fresh.status == 0);
    try t.expectEqualStrings(case.checked, again.bodies);
    // And back, for a build, which keeps more.
    const back = try Run.crates(a, given(&case.first, below, above), try again.left(a, before), .graph);
    try t.expectEqualStrings(first.report, back.report);
}

// What a build script printed is in no key of the check. So each answer that follows from it has to be found again, and
// the others must not be asked again, here and in the crate above.
test "rust.reuse what a build script prints costs the bodies that read it, and no wrong answer" {
    const t = testing;
    const head = "#![no_core] " ++ prelude ++
        \\#[lang="copy"] pub trait Copy {} #[lang="drop"] pub trait Drop { fn drop(&mut self); }
        \\#[rustc_builtin_macro] macro_rules! env {()=>{}} #[rustc_builtin_macro] macro_rules! concat {()=>{}}
        \\#[rustc_builtin_macro] macro_rules! include_str {()=>{}} #[rustc_builtin_macro] macro_rules! include {()=>{}}
        \\#[rustc_builtin_macro] macro_rules! compile_error {()=>{}} #[rustc_builtin_macro] macro_rules! global_asm {()=>{}}
        \\#[rustc_intrinsic] const fn ptr_metadata<P:PointeeSized,M>(p:*const P)->M;
        \\const fn len(s: &'static str) -> usize { ptr_metadata(s as *const str) }
        \\pub fn apart() -> i32 { 1 } pub fn caller() -> i32 { apart() }
        \\
    ;
    const tail = " pub fn far() -> i32 { dep::apart() }";
    var wrong: usize = 0;
    for ([_]Told{
        // Nothing reads it.
        .{ .below = "", .then = .{ .env = Printed.hash("xyz"), .flags = &.{"other"} }, .checked = "" },
        .{
            .below = "fn small() { #[cfg_attr(on, allow(overflowing_literals))] let _: u8 = 256; }",
            .first = .{ .flags = &.{"on"} },
            .then = .{},
            .checked = "small",
            .right = false,
        },
        .{
            .below = "pub fn hash() -> &'static str { env!(\"HASH\") } pub fn uses() -> &'static str { hash() }",
            .above = "pub fn above() -> &'static str { dep::hash() }",
            .then = .{ .env = Printed.hash("longer") },
            .checked = "hash",
        },
        .{
            .below = "pub fn hash() -> &'static str { concat!(\"a\", env!(\"HASH\")) }",
            .then = .{ .env = Printed.hash("xyz") },
            .checked = "hash",
        },
        .{
            .below = "pub fn file() -> &'static str { include_str!(\"schema\") } pub fn uses() -> &'static str { file() }",
            .then = .{ .file = "other" },
            .checked = "file",
        },
        .{
            .below = "pub fn file() -> &'static str { concat!(\"a\", include_str!(\"schema\")) }",
            .then = .{ .file = "other" },
            .checked = "file",
        },
        // Code that a script wrote.
        .{
            .below = "include!(\"schema\"); pub fn uses() -> i32 { made() }",
            .above = "pub fn above() -> i32 { dep::other() }",
            .first = .{ .file = "pub fn made() -> i32 { 1 } pub fn other() -> i32 { 2 }" },
            .then = .{ .file = "pub fn made() -> i32 { 3 } pub fn other() -> i32 { 2 }" },
            .checked = "made",
        },
        .{
            .below = "include!(\"schema\"); pub fn uses() -> i32 { made() }",
            .above = "pub fn above() -> i32 { dep::other() }",
            .first = .{ .file = "pub fn made() -> i32 { 1 } pub fn other() -> i32 { 2 }" },
            .then = .{ .file = "pub fn made() -> i32 { 1 } pub fn other() -> u8 { 2 }" },
            .checked = "other above",
            .right = false,
        },
        // A length in the type of another function, which another crate calls. An equal one is the end of it.
        .{
            .below = "pub const N: usize = len(env!(\"HASH\")); pub fn row() -> [u8; N] { [0; 3] }",
            .above = "pub fn above() -> [u8; 3] { dep::row() }",
            .then = .{ .env = Printed.hash("xyz") },
            .checked = "N",
        },
        .{
            .below = "pub const N: usize = len(env!(\"HASH\")); pub fn row() -> [u8; N] { [0; 3] }",
            .above = "pub fn above() -> [u8; 3] { dep::row() }",
            .then = .{ .env = Printed.hash("four") },
            .checked = "N row above",
            .right = false,
        },
        // A constant that has no value then.
        .{
            .below = "pub const N: usize = len(env!(\"HASH\")) - 3; pub fn uses() -> usize { N }",
            .above = "pub fn above() -> usize { dep::uses() }",
            .then = .{ .env = Printed.hash("a") },
            .checked = "N",
            .right = false,
        },
        // A method that is gone, or new.
        .{
            .below = "pub struct M; impl M { #[cfg(not(less))] pub fn go(&self) -> i32 { 1 } }",
            .above = "pub fn above(m: &dep::M) -> i32 { m.go() }",
            .then = .{ .flags = &.{"less"} },
            .checked = "above",
            .right = false,
        },
        .{
            .below = "pub struct M; impl M { #[cfg(more)] pub fn go(&self) -> i32 { 1 } }",
            .above = "trait Go { fn go(&self) -> u8; } impl Go for dep::M { fn go(&self) -> u8 { 1 } } pub fn above(m: &dep::M) -> u8 { m.go() }",
            .then = .{ .flags = &.{"more"} },
            .checked = "impl.go above",
            .right = false,
        },
        .{
            .below = "pub struct One { pub a: i32, #[cfg(more)] pub b: i32 }",
            .above = "pub fn above() -> dep::One { dep::One { a: 1 } }",
            .then = .{ .flags = &.{"more"} },
            .checked = "above",
            .right = false,
        },
        .{
            .below = "global_asm!(concat!(\".globl _\", env!(\"HASH\")));",
            .then = .{ .env = Printed.hash("xyz") },
            .checked = "global_asm",
        },
        .{
            .below = "#[unsafe(export_name = env!(\"HASH\"))] pub extern \"C\" fn named() -> i32 { 1 }",
            .then = .{ .env = Printed.hash("xyz") },
            .checked = "named",
        },
    }) |case| {
        each(head, case, tail) catch |err| {
            if (err == error.OutOfMemory) return err;
            wrong += 1;
        };
    }
    try t.expectEqual(0, wrong);
}

test "rust.reuse a build script that takes the names away leaves no answer of before" {
    const t = testing;
    var arena: heap.ArenaAllocator = .init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const below = "#![no_core] " ++ prelude ++
        \\#[lang="copy"] pub trait Copy {} #[lang="drop"] pub trait Drop { fn drop(&mut self); }
        \\#[rustc_builtin_macro] macro_rules! compile_error {()=>{}}
        \\#[cfg(bad)] compile_error!("the script says no");
        \\#[cfg(not(less))] pub fn go() -> i32 { 1 }
    ;
    const right: Run.Crates = .{ .below = below, .source = "pub fn above() -> i32 { dep::go() }" };
    const first = try Run.crates(a, right, &.{}, .flow);
    try t.expectEqual(0, first.status);
    for ([_][2]S{ .{ "bad", "the script says no" }, .{ "less", "go" } }) |case| {
        var wrong = right;
        wrong.cfg = .{ .flags = case[0..1] };
        const again = try Run.crates(a, wrong, try first.left(a, &.{}), .flow);
        const fresh = try Run.crates(a, wrong, null, .flow);
        try t.expect(fresh.status != 0);
        try t.expect(std.mem.find(u8, fresh.report, case[1]) != null);
        try t.expectEqualStrings(fresh.report, again.report);
    }
}

const program = prelude ++
    \\#[lang="copy"] trait Copy {} #[lang="drop"] trait Drop { fn drop(&mut self); }
    \\trait Shape { fn area(&self) -> i32; fn twice(&self) -> i32 { self.area() + self.area() } }
    \\struct Square { side: i32 }
    \\struct Wide<T> { of: T }
    \\impl Shape for Square { fn area(&self) -> i32 { self.side } }
    \\impl<T: Shape> Shape for Wide<T> { fn area(&self) -> i32 { self.of.area() } }
    \\macro_rules! plus { ($a:expr, $b:expr) => { $a + $b } }
    \\const SIZE: usize = 3;
    \\const fn size() -> usize { SIZE }
    \\fn row() -> [i32; size()] { [1; 3] }
    \\fn small(s: &Square) -> i32 { s.side }
    \\fn total(s: &Square) -> i32 { small(s) + s.twice() }
    \\fn sum(a: i32) -> i32 { plus!(a, 1) }
    \\fn hidden(s: Square) -> impl Shape { s }
    \\fn shown(s: Square) -> i32 { hidden(s).area() }
    \\fn apart(x: i32) -> i32 { let f = |y: i32| y; f(x) }
    \\
;

// The graph has tuples that the source does not name, and an array of them can lie in no other body.
test "rust.reuse checked arithmetic owes nothing beside a linear type" {
    var arena: heap.ArenaAllocator = .init(testing.allocator);
    defer arena.deinit();
    const r: Run = try .of(
        arena.allocator(),
        program ++ "#[blaze::linear] struct Token(i32); fn less(n: usize) -> usize { n - 1 }\n",
        null,
    );
    try testing.expect(std.mem.indexOf(u8, r.report, "GapLinearType") == null);
}

test "rust.reuse changing a declared bound rechecks just the headers that inherit it" {
    const t = testing;
    var arena: heap.ArenaAllocator = .init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const start = "#![feature(blaze_anon_params)]\n" ++ prelude ++ "trait A{} trait B{} struct W<T:";
    const rest = ">(T); fn named<T>(x:&W<T>){} fn unnamed(x:&W<_>){} fn apart<T>(x:&T){}";
    const first: Run = try .of(a, start ++ "A" ++ rest, &.{});
    try t.expectEqual(0, first.status);
    const again: Run = try .of(a, start ++ "B" ++ rest, try first.left(a, &.{}));
    try t.expectEqual(0, again.status);
    try t.expectEqualStrings("named unnamed", again.bodies);
}

test "rust.reuse inferred named constants read the initializer before a caller reuses their type" {
    const t = testing;
    var arena: heap.ArenaAllocator = .init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const head = prelude ++
        \\#[lang="copy"] trait Copy {} #[lang="drop"] trait Drop { fn drop(mut self); }
        \\fn read_value() -> bool { VALUE }
        \\fn independent() -> i32 { 3 }
        \\const VALUE =
    ;
    const yes = head ++ " true;";
    const other = head ++ " 9u8;";
    const first = try Run.in(a, .blaze2027, yes, &.{}, .flow);
    errdefer debug.print("{s}", .{first.report});
    try t.expectEqual(0, first.status);
    const before = try first.left(a, &.{});
    const change = try Run.in(a, .blaze2027, other, before, .flow);
    try t.expectEqual(1, change.status);
    try t.expectEqualStrings((try Run.in(a, .blaze2027, other, null, .flow)).report, change.report);
    try t.expect(std.mem.find(u8, change.bodies, "read_value") != null);
    try t.expect(std.mem.find(u8, change.bodies, "independent") == null);
    const back = try Run.in(a, .blaze2027, yes, try change.left(a, before), .flow);
    try t.expectEqualStrings(first.report, back.report);
}

test "rust.reuse Blaze checks a found name again when a second item appears and disappears" {
    const t = testing;
    var arena: heap.ArenaAllocator = .init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const callers = prelude ++
        \\#[lang="copy"] trait Copy {} #[lang="drop"] trait Drop { fn drop(mut self); }
        \\fn call() -> i32 { pick() }
        \\fn apart() -> i32 { 3 }
        \\
    ;
    const one = callers ++ "mod left { pub fn pick() -> i32 { 1 } }";
    const other = one ++ "mod right { pub fn spare() -> i32 { 2 } }";
    const two = one ++ "mod right { pub fn pick() -> i32 { 2 } }";
    const first = try Run.in(a, .blaze2027, one, &.{}, .flow);
    try t.expectEqual(0, first.status);
    const added = try Run.in(a, .blaze2027, other, try first.left(a, &.{}), .flow);
    try t.expectEqual(0, added.status);
    try t.expectEqualStrings("right.spare", added.bodies);
    const before = try added.left(a, &.{});
    const clash = try Run.in(a, .blaze2027, two, before, .flow);
    try t.expectEqual(1, clash.status);
    try t.expectEqualStrings((try Run.in(a, .blaze2027, two, null, .flow)).report, clash.report);
    const back = try Run.in(a, .blaze2027, one, try clash.left(a, before), .flow);
    try t.expectEqualStrings(first.report, back.report);
    try t.expectEqual(0, back.status);
    const moved = try Run.in(
        a,
        .blaze2027,
        callers ++ "mod right { pub fn pick() -> i32 { 2 } }",
        try back.left(a, before),
        .flow,
    );
    try t.expectEqual(0, moved.status);
    try t.expectEqualStrings("call right.pick", moved.bodies);
}

test "rust.reuse an edit checks the bodies that read what it changed" {
    const t = testing;
    var arena: heap.ArenaAllocator = .init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const first: Run = try .of(a, program, &.{});
    errdefer debug.print("{s}", .{first.report});
    try t.expectEqual(0, first.status);
    const before = try first.left(a, &.{});
    // What is replaced, by what, and the bodies that are checked again.
    for ([_][3]S{
        .{ "a: i32) -> i32 { plus", "a: i32)  /* said */ -> i32 { plus", "" },
        .{ "fn apart", "/// Said.\nfn apart", "" },
        .{ "{ small(s) +", "{ small(s) + 1 +", "total" },
        .{ "-> i32 { s.side }", "-> i32 { s.side + 1 }", "small" },
        // Only a signature says something to those who call it.
        .{ "fn small(s: &Square) -> i32", "unsafe fn small(s: &Square) -> i32", "small total" },
        .{ "{ $a + $b }", "{ $b + $a }", "sum" },
        .{ "{ SIZE }", "{ 3 }", "size" },
        .{ "impl Shape { s }", "impl Shape { Wide { of: s } }", "hidden" },
        .{ "impl Shape for Square { fn area(&self) -> i32 { self.side } }", "", "total hidden" },
        .{ "fn apart", "impl Square { fn twice(&self) -> i32 { 1 } }\nfn apart", "total impl.twice" },
        .{ "fn sum(a: i32) -> i32 { plus!(a, 1) }\n", "", "" },
        .{ "|y: i32| y;", "|y: i32| y + 1;", "apart" },
        .{ "struct Wide", "struct New { a: i32 }\nstruct Wide", "" },
    }) |case| {
        errdefer debug.print("{s} -> {s}\n", .{ case[0], case[1] });
        try t.expectEqual(1, std.mem.count(u8, program, case[0]));
        const source = try std.mem.replaceOwned(u8, a, program, case[0], case[1]);
        const whole: Run = try .of(a, source, null);
        const again: Run = try .of(a, source, before);
        try t.expectEqualStrings(whole.report, again.report);
        try t.expectEqualStrings(case[2], again.bodies);
        // From there, back to the start.
        const back: Run = try .of(a, program, try again.left(a, before));
        try t.expectEqualStrings(first.report, back.report);
    }
}

// The body of a function that returns `Result<T, _>` says its errors, and who calls it reads those and not the body.
test "rust.reuse a caller reads the errors that a body says and not the body" {
    const t = testing;
    var arena: heap.ArenaAllocator = .init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const chain = prelude ++
        \\#[lang="copy"] trait Copy {} #[lang="drop"] trait Drop { fn drop(&mut self); }
        \\enum Result<T, E> { #[lang="Ok"] Ok(T), #[lang="Err"] Err(E) } use Result::*;
        \\struct Low; struct High;
        \\fn first(n: i32) -> Result<i32, _> { if n < 1 { Err(Low) } else { Ok(n) } }
        \\fn second(n: i32) -> Result<i32, _> { first(n) }
        \\fn third(n: i32) -> Result<i32, _> { let x = first(n); Ok(n) }
        \\fn last(n: i32) -> i32 { match second(n) { Ok(m) => m, Err(e) => 0 } }
        \\fn apart(n: i32) -> i32 { match third(n) { Ok(m) => m, Err(e) => e } }
        \\
    ;
    const first: Run = try .in(a, .blaze, chain, &.{}, .flow);
    errdefer debug.print("{s}", .{first.report});
    try t.expectEqual(0, first.status);
    const before = try first.left(a, &.{});
    for ([_][3]S{
        // The set stays, so nothing but the edited body is checked.
        .{ "if n < 1", "if n < 2", "first" },
        .{ "else { Ok(n) } }", "else if n < 9 { Err(Low) } else { Ok(n) } }", "first" },
        // It changes, and so do the sets that are made of it. `third` calls `first` and has errors of its own.
        .{ "Err(Low)", "Err(High)", "first second third last" },
        .{ "{ if n < 1 { Err(Low) } else { Ok(n) } }", "{ Ok(n) }", "first second third last" },
        .{ "{ first(n) }", "{ Err(High) }", "second last" },
        // Written out, the set is the same.
        .{ "fn first(n: i32) -> Result<i32, _>", "fn first(n: i32) -> Result<i32, Low>", "first" },
    }) |case| {
        errdefer debug.print("{s} -> {s}\n", .{ case[0], case[1] });
        try t.expectEqual(1, std.mem.count(u8, chain, case[0]));
        const source = try std.mem.replaceOwned(u8, a, chain, case[0], case[1]);
        const whole: Run = try .in(a, .blaze, source, null, .flow);
        const again: Run = try .in(a, .blaze, source, before, .flow);
        try t.expectEqualStrings(whole.report, again.report);
        try t.expectEqualStrings(case[2], again.bodies);
        const back: Run = try .in(a, .blaze, chain, try again.left(a, before), .flow);
        try t.expectEqualStrings(first.report, back.report);
    }
}

test "rust.reuse errors that depend on themselves are said once, where the set is to be written" {
    var arena: heap.ArenaAllocator = .init(testing.allocator);
    defer arena.deinit();
    const defs = prelude ++
        "#[lang=\"copy\"] trait Copy {} #[lang=\"drop\"] trait Drop { fn drop(&mut self); } enum Result<T, E> { #[lang=\"Ok\"] Ok(T), #[lang=\"Err\"] Err(E) } use Result::*;\n";
    for ([_][2]S{
        .{ "fn a() -> Result<u8, _> { a() }", "the errors of `a` depend on themselves: " },
        .{
            "fn a() -> Result<u8, _> { b() } fn b() -> Result<u8, _> { c() } fn c() -> Result<u8, _> { a() } fn d() { let x = b(); }",
            "the errors of `a` depend on themselves through `b` and `c`: ",
        },
    }) |case| {
        const run: Run = try .in(
            arena.allocator(),
            .blaze,
            try std.mem.concat(arena.allocator(), u8, &.{ defs, case[0] }),
            null,
            .flow,
        );
        errdefer debug.print("{s}", .{run.report});
        try testing.expectEqual(1, std.mem.count(u8, run.report, "depend on themselves"));
        try testing.expect(std.mem.find(u8, run.report, case[1]) != null);
        try testing.expectEqual(null, std.mem.find(u8, run.report, "cycle"));
    }
}

test "rust.reuse a computed type reads both the included text and the describing function" {
    const source = prelude ++
        \\#[lang="copy"] trait Copy {} #[lang="drop"] trait Drop { fn drop(&mut self); }
        \\#[rustc_builtin_macro] pub macro include_str($t:tt){}
        \\#[lang="blaze_type_desc"] enum Desc { Existing(Key) } struct Key(u128);
        \\#[rustc_intrinsic] const fn type_id<T:PointeeSized>() -> Key;
        \\#[rustc_intrinsic] const fn ptr_metadata<P:PointeeSized,M>(p:*const P)->M;
        \\const fn shape(s: &'static str) -> Desc {
        \\    let n: usize = ptr_metadata(s as *const str);
        \\    if n == 1 { Desc::Existing(type_id::<u8>()) } else { Desc::Existing(type_id::<bool>()) }
        \\}
        \\type Value = const { shape(include_str!("schema")) };
        \\fn consume(x: Value) -> u8 { x }
        \\
    ;
    const t = testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    schema = "x";
    defer schema = "";
    const first = try Run.in(a, .blaze, source, &.{}, .flow);
    errdefer debug.print("{s}", .{first.report});
    try t.expectEqual(0, first.status);
    const before = try first.left(a, &.{});
    const edited = try std.mem.replaceOwned(u8, a, source, "n == 1", "n == 2");
    for ([_][2]S{ .{ "xx", source }, .{ "x", edited } }) |case| {
        schema = case[0];
        const whole = try Run.in(a, .blaze, case[1], null, .flow);
        const again = try Run.in(a, .blaze, case[1], before, .flow);
        try t.expectEqual(1, whole.status);
        try t.expectEqualStrings(whole.report, again.report);
        try t.expect(std.mem.indexOf(u8, again.bodies, "consume") != null);
        schema = "x";
        const back = try Run.in(a, .blaze, source, try again.left(a, before), .flow);
        try t.expectEqualStrings(first.report, back.report);
    }
}

// One lane evaluates them all and remembers what any of them needed: bodies, layouts, the constants inside.
// `flow/sure.zig` says that `F` and `L` have a value without one of `E`.
test "rust.reuse an edit evaluates the constants that read what it changed" {
    const t = testing;
    const constants = prelude ++
        \\#[lang="copy"] trait Copy {} #[lang="sync"] unsafe auto trait Sync {} #[lang="drop"] trait Drop { fn drop(&mut self); }
        \\const fn less(n: u8) -> u8 { n - 1 }
        \\const fn half(n: u8) -> u8 { less(n) }
        \\const fn more(n: u8) -> u8 { n + 1 }
        \\struct Two { a: u8, b: u8 }
        \\struct Link { to: &'static Link, n: u8 }
        \\trait Has { const N: u8; }
        \\impl Has for Two { const N: u8 = 2; }
        \\const fn has<T: Has>() -> u8 { more(T::N) }
        \\const A: u8 = less(1);
        \\const B: u8 = less(3);
        \\const C: u8 = half(3);
        \\const D: u8 = half(5);
        \\const E: u8 = less(B);
        \\static F: &u8 = &E;
        \\const L: &u8 = &E;
        \\const M: u8 = less(*L);
        \\const G: u8 = more(250);
        \\const H: Two = Two { a: more(2), b: 1 };
        \\const I: u8 = H.a + 250;
        \\const J: u8 = has::<Two>();
        \\const K: u8 = has::<Two>() + 1;
        \\trait Kind { type Of; }
        \\struct Tag;
        \\impl Kind for Tag { type Of = u8; }
        \\const fn one<T: Kind>() -> u8 { let _x: T::Of; 1 }
        \\const fn other<U, T: Kind>() -> u8 { let _x: T::Of; 2 }
        \\const O: u8 = one::<Tag>();
        \\const P: u8 = other::<u8, Tag>();
        \\static X: Link = Link { to: &Y, n: more(4) };
        \\static Y: Link = Link { to: &X, n: less(4) };
        \\fn wide() { #[allow(overflowing_literals)] let _x: [u8; 0x1_0000_0000_0000_0005]; }
        \\fn small() { #[cfg_attr(all(), allow(overflowing_literals))] let _: u8 = 256; }
        \\
    ;
    var arena: heap.ArenaAllocator = .init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const first: Run = try .of(a, constants, &.{});
    errdefer debug.print("{s}", .{first.report});
    try t.expectEqual(0, first.status);
    const before = try first.left(a, &.{});
    for ([_][3]S{
        .{ "fn less", "/// Said.\nfn less", "" },
        .{ "{ n - 1 }", "{ n - 2 }", "less A B C D E M X Y" },
        .{ "{ less(n) }", "{ n }", "half C D" },
        .{ "B: u8 = less(3)", "B: u8 = less(1)", "B E M" },
        .{ "{ n + 1 }", "{ n + 6 }", "more G H I J K X Y" },
        .{ "a: more(2)", "a: more(5)", "H I" },
        .{ "a: u8, b: u8", "b: u8, a: u8", "H I J K" },
        .{ "N: u8 = 2", "N: u8 = 254", "impl.N J K" },
        .{ "n: less(4)", "n: less(0)", "X Y" },
        // Both name the same type, by different terms, so the second takes the form that the first made.
        .{ "type Of = u8", "type Of = u16", "O P" },
        .{ "#[allow", "#[deny", "wide" },
        .{ "cfg_attr(all()", "cfg_attr(any()", "small" },
    }) |case| {
        errdefer debug.print("{s} -> {s}\n", .{ case[0], case[1] });
        try t.expectEqual(1, std.mem.count(u8, constants, case[0]));
        const source = try std.mem.replaceOwned(u8, a, constants, case[0], case[1]);
        const whole: Run = try .of(a, source, null);
        const again: Run = try .of(a, source, before);
        try t.expectEqualStrings(whole.report, again.report);
        try t.expectEqualStrings(case[2], again.bodies);
        const back: Run = try .of(a, constants, try again.left(a, before));
        try t.expectEqualStrings(first.report, back.report);
    }
}

// One lane keeps the answer of every goal that a search opens. `big` proves `u8: Sized` on the way to `Two: Sized`, and
// `Square: Shape<Out = _>` on the way to `Left<Square>: Draw`, before the others ask for them.
test "rust.reuse a goal reads what its own proof read, not what the search around it did" {
    const t = testing;
    const goals = prelude ++
        \\#[lang="copy"] trait Copy {} impl Copy for u8 {} impl Copy for u16 {}
        \\struct Two { a: u8, b: u8 }
        \\struct One { n: u8 }
        \\trait Shape { type Out; }
        \\struct Square { side: u8 }
        \\impl Shape for Square { type Out = u8; }
        \\trait Draw {}
        \\struct Left<T> { of: T } struct Right<T> { of: T } struct Both<T> { of: T }
        \\impl<T: Shape<Out = U>, U: Copy> Draw for Left<T> {}
        \\impl<T: Shape<Out = U>, U: Copy> Draw for Right<T> {}
        \\impl<T> Draw for Both<T> where Left<T>: Draw, Right<T>: Draw {}
        \\fn sized<T>() {}
        \\fn drawn<T: Draw>() {}
        \\fn big() { sized::<Two>(); drawn::<Both<Square>>(); }
        \\fn one() { sized::<One>(); }
        \\fn right() { drawn::<Right<Square>>(); }
        \\
    ;
    var arena: heap.ArenaAllocator = .init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const first: Run = try .of(a, goals, &.{});
    errdefer debug.print("{s}", .{first.report});
    try t.expectEqual(0, first.status);
    const before = try first.left(a, &.{});
    for ([_][3]S{
        .{ "a: u8, b: u8", "b: u8, a: u8", "big" },
        .{ "Out = u8", "Out = u16", "big right" },
        .{ "Out = u8", "Out = Two", "big right" },
    }) |case| {
        errdefer debug.print("{s} -> {s}\n", .{ case[0], case[1] });
        try t.expectEqual(1, std.mem.count(u8, goals, case[0]));
        const source = try std.mem.replaceOwned(u8, a, goals, case[0], case[1]);
        const whole: Run = try .of(a, source, null);
        const again: Run = try .of(a, source, before);
        try t.expectEqualStrings(whole.report, again.report);
        try t.expectEqualStrings(case[2], again.bodies);
    }
}

// `recursion_limit` decides about every question of the crate, and no question says that it reads it.
test "rust.reuse a crate with another recursion limit is checked from nothing" {
    const t = testing;
    var arena: heap.ArenaAllocator = .init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const limited = "#![recursion_limit = \"50\"]\n" ++ program;
    const before = try (try Run.of(a, program, &.{})).left(a, &.{});
    const whole: Run = try .of(a, limited, &.{});
    const again: Run = try .of(a, limited, before);
    try t.expect(whole.bodies.len != 0);
    try t.expectEqualStrings(whole.bodies, again.bodies);
}

// Of two impls that overlap, the later one is refused, and neither text nor either bucket says which that is.
test "rust.reuse the order of two impls is read" {
    const t = testing;
    var arena: heap.ArenaAllocator = .init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const start = prelude ++ "trait A {} struct W<T> { t: T }\n";
    const wide = "impl<T> A for W<T> {}\n";
    const all = "impl<T> A for T {}\n";
    const first: Run = try .of(a, start ++ wide ++ all, &.{});
    const whole: Run = try .of(a, start ++ all ++ wide, null);
    const again: Run = try .of(a, start ++ all ++ wide, try first.left(a, &.{}));
    try t.expect(std.mem.indexOf(u8, whole.report, "E0119") != null);
    try t.expectEqualStrings(whole.report, again.report);
}

// Which question meets a refused item first is chance, and a check that keeps its reads repeats the reason to all.
// One lane checks all bodies, so each but the first takes the impl that ends a value from what the solver remembers.
test "rust.reuse a body reads the impl that was selected for another one" {
    const t = testing;
    var arena: heap.ArenaAllocator = .init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const ends = "impl Drop for Full { fn drop(&mut self) {} }\n";
    const all = program ++
        "struct Full { a: i32 }\n" ++
        ends ++
        "fn one(x: Full) {}\nfn two(x: Full) {}\nfn three(x: Wide<Full>) {}\nfn four(x: Wide<Full>) {}\n";
    const before = try (try Run.of(a, all, &.{})).left(a, &.{});
    for ([_]S{ "", ends ++ ends, "impl Drop for Full { fn drop(&mut self) { let x = 1; } }\n" }) |now| {
        const source = try std.mem.replaceOwned(u8, a, all, ends, now);
        const whole: Run = try .of(a, source, null);
        const again: Run = try .of(a, source, before);
        try t.expectEqualStrings(whole.report, again.report);
        if (now.len <= ends.len) try t.expect(std.mem.find(u8, again.bodies, "one two three four") != null);
    }
}

test "rust.reuse a definition that uses a refused item says so once in every check" {
    const t = testing;
    var arena: heap.ArenaAllocator = .init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const own = "struct Square { side: i32 }\nfn area(&self) -> i32 { self.side }\n";
    for ([_]struct { S, usize }{
        .{ prelude ++ own, 0 },
        .{ prelude ++ own ++ "fn uses() -> i32 { area() }\nfn more() -> i32 { area() }\n", 2 },
    }) |case| {
        const whole: Run = try .of(a, case[0], null);
        errdefer debug.print("{s}", .{whole.report});
        try t.expectEqual(case[1], std.mem.count(u8, whole.report, "cut "));
        const first: Run = try .of(a, case[0], &.{});
        try t.expectEqualStrings(whole.report, first.report);
        try t.expectEqualStrings(whole.report, (try Run.of(a, case[0], try first.left(a, &.{}))).report);
    }
}

/// Each piece in the forms that an edit can give it. An empty one removes it.
pub const pieces = [_][]const S{
    &.{
        "trait Shape { const SIDES: i32; fn area(&self) -> i32; fn twice(&self) -> i32 { self.area() + self.area() } }",
        "trait Shape { const SIDES: i32; fn area(&self) -> i32; fn twice(&self) -> i32 { self.area() } }",
        "trait Shape { const SIDES: i32 = 1; fn area(&self) -> i32; fn twice(&self) -> i32 { Self::SIDES } }",
        "trait Shape { const SIDES: i32; fn area(&self) -> i32; fn twice(&self) -> bool { true } }",
    },
    &.{
        "struct Square { side: i32 }",
        "struct Square { side: i32, more: i32 }",
        "struct Square { side: u32 }",
        "struct Square { more: bool, side: i32 }",
    },
    &.{ "struct Wide<T> { of: T }", "struct Wide<T: Shape> { of: T }", "struct Wide<T> { of: T, n: [i32; SIZE] }" },
    &.{
        "impl Shape for Square { const SIDES: i32 = 4; fn area(&self) -> i32 { self.side } }",
        "impl Shape for Square { const SIDES: i32 = 4; fn area(&self) -> i32 { 1 } }",
        "impl Shape for Square { fn area(&self) -> i32 { self.side } }",
        "",
        "impl Shape for Square { const SIDES: bool = true; fn area(&self) -> i32 { self.side } }",
    },
    &.{
        "impl<T: Shape> Shape for Wide<T> { const SIDES: i32 = T::SIDES; fn area(&self) -> i32 { self.of.area() } }",
        "impl<T> Shape for Wide<T> { const SIDES: i32 = 2; fn area(&self) -> i32 { 2 } }",
        "impl Shape for Wide<Square> { const SIDES: i32 = 2; fn area(&self) -> i32 { self.of.side } }",
        "",
    },
    &.{
        "",
        "impl<T> Shape for T { const SIDES: i32 = 9; fn area(&self) -> i32 { 9 } }",
        "impl Shape for i32 { const SIDES: i32 = 0; fn area(&self) -> i32 { *self } }",
        "impl Copy for Square {}",
        "impl Drop for Square { fn drop(&mut self) {} }",
    },
    &.{
        "",
        "impl Square { fn area(&self) -> bool { true } }",
        "impl Square { fn twice(&self) -> i32 { self.side } }",
        "impl Square { fn new() -> Square { Square { side: 1 } } }",
        "impl Square { fn new(a: i32) -> Square { Square { side: a } } }",
    },
    &.{
        "macro_rules! plus { ($a:expr, $b:expr) => { $a + $b } }",
        "macro_rules! plus { ($a:expr, $b:expr) => { $b + $a } }",
        "macro_rules! plus { ($a:expr, $b:expr) => { { let c = $a; c + $b } } }",
        "macro_rules! plus { ($a:expr, $b:expr) => { true } }",
    },
    &.{
        "macro_rules! make { ($n:ident) => { fn $n(a: i32) -> i32 { a } } }",
        "macro_rules! make { ($n:ident) => { fn $n(a: i32) -> bool { a } } }",
        "macro_rules! make { ($n:ident) => { struct Other; fn $n(a: i32) -> i32 { let o = Other; a } } }",
    },
    &.{ "make!(made);", "// here\nmake!(made);", "fn made(a: i32) -> i32 { a }", "fn made(a: bool) -> i32 { 1 }" },
    &.{
        "const SIZE: usize = 3;", "const SIZE: usize = 4;",  "const SIZE: usize = size();",
        "const SIZE: i32 = 3;",   "static SIZE: usize = 3;",
    },
    &.{
        "const fn size() -> usize { SIZE }",
        "const fn size() -> usize { 3 }",
        "const fn size() -> usize { 4 }",
        "fn size() -> usize { 3 }",
        "const fn size() -> usize { let a = SIZE; a }",
    },
    &.{
        "const fn less(n: usize) -> usize { n - 1 }",
        "const fn less(n: usize) -> usize { n - 4 }",
        "const fn less(n: usize) -> usize { lower(n) }",
        "fn less(n: usize) -> usize { n }",
        "",
    },
    &.{
        "const fn lower(n: usize) -> usize { less(n) }",
        "const fn lower(n: usize) -> usize { n - SIZE }",
        "const fn lower(n: usize) -> usize { n }",
        "",
    },
    &.{
        "const LOW: usize = less(4);",
        "const LOW: usize = lower(SIZE);",
        "const LOW: usize = LOWER;",
        "static LOW: usize = less(3);",
        "const LOW: usize = Held { of: 1, n: less(9) }.n;",
    },
    &.{
        "const LOWER: usize = lower(4);",
        "const LOWER: usize = less(LOW);",
        "const LOWER: usize = [1, 2, 3][less(3)];",
        "const LOWER: usize = Held { of: LOW, n: 2 }.of;",
    },
    &.{
        "struct Held { of: usize, n: usize }", "struct Held { n: usize, of: usize }",
        "struct Held { of: usize, n: u8 }",
    },
    &.{
        "impl Square { const SIDE: usize = less(LOW); }",
        "impl<T: Shape> Wide<T> { const SIDE: i32 = T::SIDES - 4; } const WIDE: i32 = Wide::<Square>::SIDE;",
        "impl<T> Wide<T> { const SIDE: usize = less(SIZE); } static WIDE: &usize = &Wide::<bool>::SIDE;",
        "",
    },
    &.{
        "static AT: &usize = &LOWER;",
        "static AT: &usize = &TO; static TO: usize = less(LOWER);",
        "enum Count { A = less(LOW) as isize, B = 2 }",
        "fn at() -> [u8; less(LOWER)] { [0; LOW] }",
    },
    &.{
        "fn row() -> [i32; size()] { [1; 3] }", "fn row() -> [i32; SIZE] { [1; 3] }",
        "fn row() -> [i32; 3] { [1; size()] }",
    },
    &.{
        "fn small(s: &Square) -> i32 { s.side }",
        "fn small(s: &Square) -> i32 { s.area() }",
        "unsafe fn small(s: &Square) -> i32 { s.side }",
        "fn small<T: Shape>(s: &T) -> i32 { s.area() + T::SIDES }",
        "fn small(s: Square) -> i32 { s.side }",
    },
    &.{
        "fn total(s: &Square) -> i32 { small(s) + s.twice() }",
        "fn total(s: &Square) -> i32 { let t: i32 = s.area(); t + made(1) }",
        "fn total(s: &Square) -> i32 { Square::new().side }",
        "",
    },
    &.{
        "fn sum(a: i32) -> i32 { plus!(a, 1) }",
        "fn sum(a: i32) -> i32 { plus!(1, made(a)) }",
        "fn sum(b: i32) -> i32 { /* b */ plus!(b, 1) }",
    },
    &.{
        "fn hidden(s: Square) -> impl Shape { s }",
        "fn hidden(s: Square) -> impl Shape { Wide { of: s } }",
        "fn hidden(s: Square) -> Square { s }",
        "fn hidden(s: Square) -> impl Shape + Copy { s }",
        "fn hidden(s: Square) -> impl Shape { 1 }",
    },
    &.{
        "fn shown(s: Square) -> i32 { hidden(s).area() }",
        "fn shown(s: Square) -> i32 { let h = hidden(s); let i = h; h.area() }",
        "fn shown(s: Square) -> i32 { hidden(s).side }",
        "fn shown(s: Square) -> i32 { small(&s); small(&hidden(s)) }",
    },
    &.{
        "fn apart(x: i32) -> i32 { let f = |y: i32| y; x }",
        "fn apart(x: i32) -> i32 { let f = |y| -> i32 { y }; x }",
        "fn apart(s: Square) -> i32 { let f = move || s; s.side }",
    },
    &.{
        "fn kept(s: Square) -> Square { let r = &s; let t = s; r.side; t }",
        "fn kept(s: Square) -> Square { let r = &s; r.side; let t = s; t }",
        "fn kept(s: Square) -> Square { let r = &s; let t = r.side; s }",
    },
    &.{
        "fn long<'a, 'b>(a: &'a Square, b: &'b Square) -> &'a Square { a }",
        "fn long<'a, 'b>(a: &'a Square, b: &'b Square) -> &'a Square { b }",
        "fn long<'a, 'b: 'a>(a: &'a Square, b: &'b Square) -> &'a Square { b }",
        "fn long<'a>(a: &'a Square, b: &'a Square) -> &'a Square { b }",
    },
    &.{
        "fn longer<'a>(a: &'a Square) -> &'a Square { let s = Square { side: 1 }; long(a, &s) }",
        "fn longer<'a>(a: &'a Square) -> &'a Square { long(a, a) }",
        "",
    },
    &.{
        "mod inner { pub trait Far { fn far(&self) -> i32 { 1 } } impl Far for super::Square {} pub fn go(s: &super::Square) -> i32 { s.far() } }",
        "mod inner { pub trait Far { fn far(&self) -> i32; } impl Far for super::Square { fn far(&self) -> i32 { super::small(self) } } pub fn go(s: &super::Square) -> i32 { s.far() } }",
        "mod inner { pub trait Far { fn far(&self) -> i32 { 1 } } pub fn go(s: &super::Square) -> i32 { s.far() } }",
        "mod inner { pub trait Far { fn far(&self) -> i32 { 1 } } impl<T: super::Shape> Far for T {} pub fn go(s: &super::Square) -> i32 { use super::Shape; s.far() + s.area() } }",
    },
    &.{ "use inner::Far;", "", "use inner::*;", "use inner::Far as _;" },
    &.{
        "fn reach(s: &Square) -> i32 { s.far() }",
        "fn reach(s: &Square) -> i32 { inner::go(s) }",
        "fn reach(s: &Square) -> i32 { inner::Far::far(s) }",
    },
    &.{
        "enum Kind { A(Square), B }", "enum Kind { A(Square), B, C }", "enum Kind { B, A(Square) }",
        "enum Kind { A(i32), B }",
    },
    &.{
        "fn pick(k: Kind) -> i32 { match k { Kind::A(s) => 1, Kind::B => 2 } }",
        "fn pick(k: Kind) -> i32 { match k { Kind::A(s) => s.side, _ => 2 } }",
    },
    &.{ "type Same = Square;", "type Same = i32;", "type Same = Wide<Square>;" },
    &.{
        "fn same(s: Same) -> Square { s }",
        "fn same(s: &Same) -> i32 { s.area() }",
        "impl Same { fn mine(&self) -> i32 { 1 } }",
    },
    &.{
        "trait Assoc { type Out; fn out(&self) -> Self::Out; }",
        "trait Assoc { type Out: Shape; fn out(&self) -> Self::Out; }",
    },
    &.{
        "impl Assoc for Square { type Out = i32; fn out(&self) -> i32 { self.side } }",
        "impl Assoc for Square { type Out = bool; fn out(&self) -> bool { true } }",
        "impl Assoc for Square { type Out = Square; fn out(&self) -> Self::Out { Square { side: 2 } } }",
    },
    &.{
        "fn uses(s: &Square) -> i32 { s.out() }",
        "fn uses<T: Assoc<Out = i32>>(t: &T) -> i32 { t.out() }",
        "fn uses<T: Assoc>(t: &T) -> T::Out { t.out() }",
    },
    &.{ "fn calls(s: &Square) -> i32 { uses(s) }", "fn calls(s: &Square) -> i32 { let v = uses(s); v }", "" },
    &.{
        "struct Token(i32);",
        "#[blaze::linear] struct Token(i32);",
        "#[blaze::must_handle] struct Token(i32);",
        "#[blaze::linear] struct Token(Square);",
    },
    &.{
        "struct Holds { t: Token, n: i32 }",
        "struct Holds { t: Wide<Token>, n: i32 }",
        "struct Holds { t: i32, n: i32 }",
        "#[blaze::linear] struct Holds { t: i32, n: i32 }",
    },
    &.{
        "fn end(t: Token) -> i32 { let Token(n) = t; 1 }",
        "#[blaze::consumes] fn end(t: Token) -> i32 { 1 }",
        "fn end(t: Token) -> i32 { 1 }",
    },
    &.{
        "fn given(h: Holds) -> i32 { h.n }",
        "fn given(h: Holds) -> i32 { let Holds { t, n } = h; end(t); n }",
        "fn given(h: (Holds, i32)) -> i32 { h.1 }",
        "fn given(h: Holds) -> Holds { h }",
    },
};

const Edit = enum { form, remove, move, comment };

/// A program as an order of the pieces and the form of each.
pub const State = struct {
    order: [pieces.len]u8,
    form: [pieces.len]u8 = @splat(0),
    said: [pieces.len]u8 = @splat(0),

    pub fn source(s: *const State, a: A) !S {
        var out: ArrayList(u8) = .empty;
        try out.appendSlice(a, program[0..std.mem.indexOf(u8, program, "trait Shape").?]);
        for (s.order) |i| {
            for (0..s.said[i]) |_| try out.appendSlice(a, "// said\n");
            try out.print(a, "{s}\n", .{if (s.form[i] == gone) "" else pieces[i][s.form[i]]});
        }
        return out.items;
    }

    const gone = 255;

    pub fn edit(s: *State, random: std.Random) Edit {
        const i = random.uintLessThan(usize, pieces.len);
        const kind: Edit = switch (random.uintLessThan(u8, 10)) {
            0...5 => .form,
            6 => .remove,
            7, 8 => .move,
            else => .comment,
        };
        switch (kind) {
            .form => s.form[i] = random.uintLessThan(u8, @intCast(pieces[i].len)),
            .remove => s.form[i] = gone,
            // Macros must come before their use, or most programs would end at names.
            .move => {
                const j = random.uintLessThan(usize, pieces.len);
                std.mem.swap(u8, &s.order[i], &s.order[j]);
            },
            .comment => s.said[i] ^= 1,
        }
        return kind;
    }
};

pub const EditRun = struct {
    count: usize,
    seed: u64,
    verbose: bool,

    pub fn init() !EditRun {
        const t = testing;
        var env = try t.environ.createMap(t.allocator);
        defer env.deinit();
        return parse(env.get("BLAZE_EDIT_FUEL"), env.get("BLAZE_SEED"));
    }

    fn parse(raw: ?[]const u8, seed: ?[]const u8) !EditRun {
        const count = if (raw) |n| try std.fmt.parseUnsigned(usize, n, 10) else 160;
        if (count == 0) return error.EmptyEditRun;
        return .{
            .count = count,
            .seed = if (seed) |n| try std.fmt.parseUnsigned(u64, n, 10) else 1,
            .verbose = raw != null,
        };
    }
};

test "rust.reuse deterministic edit fuel" {
    const t = testing;
    try t.expectEqual(EditRun{ .count = 160, .seed = 1, .verbose = false }, try EditRun.parse(null, null));
    try t.expectEqual(EditRun{ .count = 1, .seed = 0, .verbose = true }, try EditRun.parse("1", "0"));
    try t.expectError(error.EmptyEditRun, EditRun.parse("0", null));
}

test "rust.reuse moving a constant or static across its dependency keeps a cycle visible" {
    var arena: heap.ArenaAllocator = .init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    inline for (.{ "const", "static" }, .{ "X", "Y X" }) |kind, checked| {
        const x = kind ++ " X: usize = Y;";
        const y = kind ++ " Y: usize = X;";
        const first = try Run.of(a, prelude ++ x ++ y, &.{});
        const edited = prelude ++ y ++ x;
        const fresh = try Run.of(a, edited, null);
        try testing.expect(std.mem.indexOf(u8, fresh.report, "E0391") != null);
        const again = try Run.of(a, edited, try first.left(a, &.{}));
        try testing.expectEqualStrings(fresh.report, again.report);
        try testing.expectEqualStrings(checked, again.bodies);
    }
}

test "rust.reuse after any edits the report is that of a check from nothing" {
    const t = testing;
    const trial = try EditRun.init();
    errdefer debug.print("BLAZE_EDIT_FUEL={d} BLAZE_SEED={d}\n", .{ trial.count, trial.seed });
    var prng: std.Random.DefaultPrng = .init(trial.seed);
    const random = prng.random();
    var state: State = .{ .order = std.simd.iota(u8, pieces.len) };
    var held: heap.ArenaAllocator = .init(t.allocator);
    defer held.deinit();
    var before: []align(16) const u8 = &.{};
    // By kind of edit: how many, those that had names and an old graph, their bodies, those checked again, answers
    // compared.
    var sums: [std.enums.values(Edit).len][5]usize = @splat(@splat(0));
    var n: usize = 0;
    while (n < trial.count) : (n += 1) {
        var arena: heap.ArenaAllocator = .init(t.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        // A program that fell too far apart asks nothing new.
        if (n % 40 == 39) state = .{ .order = std.simd.iota(u8, pieces.len) };
        const last = state;
        const kind = state.edit(random);
        const source = try state.source(a);
        errdefer debug.print("edit {d} {t} of\n{s}\nto\n{s}\n", .{ n, kind, last.source(a) catch "", source });
        const whole: Run = try .of(a, source, null);
        const again: Run = try .deep(a, source, before, if (random.boolean()) .flow else .graph);
        try t.expectEqualStrings(whole.report, again.report);
        const sum = &sums[@backingInt(kind)];
        sum[0] += 1;
        if (again.past.left) |new| {
            sum[1] += 1;
            sum[2] += whole.total;
            sum[3] += again.past.counts.asked[2];
            sum[4] += again.past.counts.compared;
            _ = held.reset(.retain_capacity);
            const to = try held.allocator().alignedAlloc(u8, .@"16", new.len);
            @memcpy(to, new);
            before = to;
        } else if (n % 4 != 0) {
            // Without its names a program is not checked further, so most of these are taken back.
            state = last;
        }
    }
    if (trial.verbose) {
        for (std.enums.values(Edit), sums) |kind, sum| {
            debug.print("{t}: {d} edits, {d} with names; {d} bodies, {d} checked again, {d} answers compared\n", .{
                kind,
                sum[0],
                sum[1],
                sum[2],
                sum[3],
                sum[4],
            });
        }
    }
}

fn readTwo(_: A, name: S) !S {
    return if (std.mem.eql(u8, name, "below.rs"))
        "#![no_core] " ++
            prelude ++
            "#[lang=\"copy\"] pub trait Copy {} #[lang=\"drop\"] pub trait Drop { fn drop(&mut self); } pub trait Has { fn has(&self) -> i32; fn more(&self) -> i32 { self.has() } } pub struct Held; impl Has for Held { fn has(&self) -> i32 { 1 } } pub fn held<T: Has>(x: &T) -> i32 { x.has() } pub fn all() -> i32 { held(&Held) } pub struct Ref<'a>(&'a i32); impl<'a> Has for Ref<'a> { fn has(&self) -> i32 { *self.0 } } pub fn one<'a>(x: &'a i32) -> i32 { held(&Ref(x)) } pub trait Two {} impl<T: Has> Two for T {} pub struct Other; impl Two for Other {}"
    else
        "pub struct Own<T>(T); impl<T> below::Has for Own<Self> { fn has(&self) -> i32 { 1 } } pub fn above() -> i32 { below::held(&below::Held) }";
}

// The crate below was checked before anyone wrote the one above, so nothing there can change what is said of it.
test "rust.check an impl without a header says nothing in a crate that cannot see it" {
    const t = testing;
    var arena: heap.ArenaAllocator = .init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var s: Session = try .init(a, &.{});
    const below = try s.add(.{
        .symbols = s.symbols,
        .id = @fromBackingInt(0),
        .name = "below",
        .file = "below.rs",
        .read = readTwo,
        .edition = .rust2021,
    });
    const above = try s.add(.{
        .symbols = s.symbols,
        .id = @fromBackingInt(1),
        .name = "above",
        .file = "above.rs",
        .read = readTwo,
        .edition = .rust2021,
        .deps = &.{.{ .name = "below", .crate = below }},
    });
    var db = try s.queries(1);
    const found = try check.program(
        a,
        t.allocator,
        &db,
        &.{ .{ .crate = below }, .{ .crate = above } },
        .{},
        null,
        .flow,
        null,
    );
    try t.expect(found.faults.len != 0);
    for (found.faults) |f| {
        errdefer debug.print("{t} {s}\n", .{ f.cause, f.reason });
        try t.expectEqual(above, f.at.?.crate);
    }
}

test "rust.ext_comptime description diagnostics identify the field or the producer error" {
    const prefix = prelude ++
        \\#[lang="copy"] trait Copy {} #[lang="drop"] trait Drop { fn drop(&mut self); }
        \\#[lang="blaze_type_desc"] enum Shape { Existing(Key), Record(&'static [Field]), Error(&'static str) }
        \\struct Field { name: &'static str, ty: Shape }
        \\struct Key(u128);
        \\#[rustc_intrinsic] const fn type_id<T:PointeeSized>() -> Key;
        \\const ONE: Field = Field { name: "x", ty: Shape::Existing(type_id::<u8>()) };
        \\type Made = const {
    ;
    for ([_][2]S{
        .{ "Shape::Record(&[ONE, ONE])", "Record[1].name: duplicate field" },
        .{ "Shape::Error(\"line 3: bad column\")", "line 3: bad column" },
    }) |case| {
        var arena = heap.ArenaAllocator.init(testing.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        const source = try std.mem.concat(a, u8, &.{ prefix, case[0], " }; fn use_it(x: Made) {}" });
        const run = try Run.in(a, .blaze, source, null, .flow);
        errdefer debug.print("{s}", .{run.report});
        try testing.expectEqual(1, run.status);
        try testing.expectEqual(1, std.mem.count(u8, run.report, case[1]));
    }
}

test "rust.reuse adding a foreign panic declaration checks the handler again" {
    const t = testing;
    var arena: heap.ArenaAllocator = .init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const handler = program ++ "#[panic_handler] fn stop(x:i32)->i32{x}";
    const changed = handler ++ "unsafe extern \"Rust\" { #[lang=\"panic_impl\"] fn hook(x:u32)->u32; }";
    const first = try Run.of(a, handler, &.{});
    try t.expectEqual(0, first.status);
    const again = try Run.of(a, changed, first.past.left.?);
    const fresh = try Run.of(a, changed, null);
    try t.expect(std.mem.indexOf(u8, fresh.report, "E0308") != null);
    try t.expectEqualStrings(fresh.report, again.report);
}

fn twoCrates(a: A, dep: S, source: S, past: *reuse.Past) !check.Report {
    var s: Session = try .init(a, &.{});
    const below = try s.add(.{
        .symbols = s.symbols,
        .id = @fromBackingInt(0),
        .name = "dep",
        .file = "dep.rs",
        .read = read,
        .source = dep,
        .edition = .rust2021,
    });
    const above = try s.add(.{
        .symbols = s.symbols,
        .id = @fromBackingInt(1),
        .name = "above",
        .file = "above.rs",
        .read = read,
        .source = source,
        .edition = .rust2021,
        .deps = &.{.{ .name = "dep", .crate = below }},
    });
    const db = try a.create(Database);
    db.* = try s.queries(1);
    return check.program(
        a,
        testing.allocator,
        db,
        &.{ .{ .crate = below }, .{ .crate = above } },
        .{},
        past,
        .types,
        null,
    );
}

test "rust.reuse method lookup reads loaded crates and inherited stability" {
    const t = testing;
    var arena: heap.ArenaAllocator = .init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const base = prelude ++
        "#[lang=\"copy\"] pub trait Copy {} #[lang=\"drop\"] pub trait Drop { fn drop(&mut self); }";
    const primitive = "#![rustc_coherence_is_core] " ++ base ++ "impl u8 { pub fn away(&self)->u8{0} }";
    const call = "fn g(x:u8)->u8{x.away()}";
    const method = "pub mod m { impl super::M { pub fn a(&self)->u8{0} } }";
    const dep = base ++ "pub struct M;";
    const fallback = "use dep::M; trait T{fn a(&self)->u16;} impl T for M{fn a(&self)->u16{1}} fn g(x:&M)->u16{x.a()}";
    for ([_]struct { S, S, S, S }{
        .{ primitive, call ++ " extern crate dep;", primitive, call },
        .{ dep ++ "#[unstable(feature=\"gate\",issue=\"none\")]" ++ method, fallback, dep ++ method, fallback },
    }) |case| {
        var first: reuse.Past = .{ .key = @splat(7) };
        try t.expectEqual(0, (try twoCrates(a, case[0], case[1], &first)).status());
        var next: reuse.Past = .{ .key = first.key, .bytes = first.left.? };
        const again = try twoCrates(a, case[2], case[3], &next);
        try t.expect(again.faults.len != 0);
        for (next.bodies) |d| {
            const c = next.facts.?.db.crates.unkept[d.crate];
            if (d.crate == 1 and std.mem.eql(u8, c.text(c.column(d, .name)), "g")) break;
        } else return error.TestExpectedEqual;
    }
}

// Isolate the read from signature queries which may also have read the same attribute.
test "rust.reuse a link name reads its declaration and a crate search sees new items" {
    const t = testing;
    const Probe = struct {
        link: S = "",
        count: usize = 0,

        fn run(ctx: *anyopaque, db: *Database, keeping: ?reuse.Keeping) A.Error!void {
            const self: *@This() = @ptrCast(@alignCast(ctx));
            const k = keeping orelse return;
            var q = db.worker(db.a, 0);
            q.reads = k.reads;
            const dispatch = @import("../mono/dispatch.zig");
            for (db.definitions) |d| {
                if (d == Def.none or !std.mem.eql(u8, q.text(q.name(d)), "request")) continue;
                if (try k.reuse.piece(1)) |old| {
                    self.link = old;
                } else {
                    k.reads.open();
                    self.link = dispatch.symbolName(&q, d);
                    try k.reuse.keepPiece(1, k.reads.close(), self.link);
                }
                if (try k.reuse.piece(2) == null) {
                    k.reads.open();
                    const home = q.crateSearch(d);
                    self.count = home.count();
                    try k.reuse.keepPiece(2, k.reads.close(), "counted");
                }
                return;
            }
        }
    };
    var arena: heap.ArenaAllocator = .init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const start = "unsafe extern \"C\" { #[link_name=\"";
    const end = "\"] fn request(); }";
    var first: Probe = .{};
    var past: reuse.Past = .{ .key = @splat(7), .also = .{ .of = &first, .run = Probe.run } };
    _ = try twoCrates(a, prelude, start ++ "old" ++ end, &past);
    try t.expectEqualStrings("old", first.link);
    var second: Probe = .{};
    var next: reuse.Past = .{ .key = past.key, .bytes = past.left.?, .also = .{ .of = &second, .run = Probe.run } };
    _ = try twoCrates(a, prelude, start ++ "new" ++ end ++ " struct New {}", &next);
    try t.expectEqualStrings("new", second.link);
    try t.expectEqualSlices(u8, &past.world, &next.world);
    try t.expect(second.count > first.count);
}

test "rust.reuse changing an omitted record default checks its caller again" {
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const prefix = prelude ++
        \\#[lang="copy"] trait Copy {} #[lang="drop"] trait Drop { fn drop(&mut self); }
        \\fn omitted() -> i32 { choose() }
        \\fn unrelated() {}
        \\fn choose(opts: (value: i32 =
    ;
    const end = ")) -> i32 { opts.value }";
    const first = try Run.in(a, .blaze, prefix ++ "1" ++ end, &.{}, .flow);
    try testing.expectEqual(0, first.status);
    const again = try Run.in(a, .blaze, prefix ++ "2" ++ end, try first.left(a, &.{}), .flow);
    try testing.expectEqual(0, again.status);
    try testing.expect(std.mem.indexOf(u8, again.bodies, "omitted") != null);
    try testing.expect(std.mem.indexOf(u8, again.bodies, "unrelated") == null);
}

test "rust.ext_named an unused default must be constant and have the declared type" {
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const src = prelude ++ "fn runtime() -> bool { true } fn choose(opts: (hide: bool = ";
    for ([_]S{ "1i32", "runtime()" }) |bad| {
        const program_text = try std.mem.concat(a, u8, &.{ src, bad, ")) {}" });
        const result = try Run.in(a, .blaze, program_text, null, .flow);
        try testing.expectEqual(1, result.status);
    }
}

//! What a stored verdict depends on: whole crates, checked after a script, a macro or an edit gave them something else.
const std = @import("std");
const session = @import("../rust/session.zig");
const check = @import("../rust/check.zig");
const names = @import("../rust/names/crate.zig");
const ids = @import("../rust/ids.zig");
const Tokens = @import("../rust/syntax/tokens.zig").Tokens;
const Unit = @import("../rust/package/mod.zig").Unit;
const Directive = @import("../rust/host/directives.zig").Directive;
const Output = @import("../rust/host/mod.zig").Output;
const prelude = @import("../rust/tests/programs.zig").items;
const verdicts = @import("verdicts.zig");
const At = verdicts.At;
const Key = verdicts.Key;
const Own = verdicts.Own;
const content = verdicts.content;
const publishedContent = verdicts.publishedContent;
const A = std.mem.Allocator;
const Blake3 = std.crypto.hash.Blake3;
const debug = std.debug;
const fs = std.fs;
const heap = std.heap;
const mem = std.mem;
const meta = std.meta;

/// A library without a build script.
const library: Unit = .{
    .package = .{ .dir = "dep", .name = "dep", .version = "1.0.0" },
    .target = .{ .kind = .lib, .name = "dep", .path = "lib.rs" },
    .crate_name = "dep",
    .root = "dep",
    .edition = .rust2021,
    .features = &.{},
    .cfgs = &.{},
    .env = &.{},
    .run_env = &.{},
    .dependencies = &.{},
    .build_script = null,
    .host = false,
    .harness = false,
};
/// The script of `built_by_script`.
const script_unit: Unit = unit: {
    var unit = library;
    unit.target = .{ .kind = .build, .name = "build", .path = "build.rs" };
    unit.crate_name = "build";
    unit.root = "build";
    unit.host = true;
    break :unit unit;
};
/// Only for a plan whose unit 0 is `script_unit`.
const built_by_script: Unit = unit: {
    var unit = library;
    unit.build_script = 0;
    break :unit unit;
};

/// What a script leaves that printed these.
fn scriptOutput(ordered: []const Directive) Output {
    return .{ .digest = @splat(0), .out_dir = "/out", .ordered = ordered, .stdout = "", .stderr = "" };
}

/// A crate that uses the library in unit 1.
const app_unit: Unit = unit: {
    var unit = library;
    unit.crate_name = "app";
    unit.root = "app";
    unit.dependencies = &.{.{ .unit = 1, .extern_name = "dep" }};
    break :unit unit;
};

/// An error of the expansion is in the key as it is, so it would hide what a test is about.
fn sound(c: *const names.Crate) !void {
    for (c.faults()) |f| debug.print("{t}: {s}\n", .{ f.code, f.text });
    try std.testing.expectEqual(0, c.faults().len);
}

/// What `judge` says of the crates that `plan` was made for.
const Judged = struct {
    keys: []const Key,
    status: u8,
    own: Own,
    crates: []const *const names.Crate,
    /// Bodies that no stored answer was found for.
    checked: usize = 0,

    fn of(a: A, at: At, plan: *session.Plan, read: anytype) !Judged {
        return above(a, null, at, plan, read, .flow);
    }

    /// The same for crates that use those of `base`, checked to this depth.
    fn above(
        a: A,
        base: ?*session.Database,
        at: At,
        plan: *session.Plan,
        read: anytype,
        depth: check.Depth,
    ) !Judged {
        const t = std.testing;
        var front = try session.Session.init(a, if (base) |b| b.crates.unkept else &.{});
        front.base = base;
        var roots: std.ArrayList(check.Root) = .empty;
        while (try plan.next(&front, read)) |c| {
            try sound(c);
            try roots.append(a, .{ .crate = c });
        }
        var db = try front.queries(1);
        const all = try verdicts.keys(a, plan, at, .{});
        var own: Own = .{};
        const report = try verdicts.judge(
            a,
            t.allocator,
            t.io,
            &db,
            roots.items,
            plan,
            at,
            &own,
            .{},
            depth,
            null,
            null,
        );
        var j: Judged = .{ .keys = all, .status = report.status(), .own = own, .crates = db.crates.unkept };
        for (0..j.crates.len) |crate| j.checked += j.checkedIn(crate);
        return j;
    }

    fn checkedIn(j: *const Judged, crate: usize) usize {
        const past = j.own.past orelse return 0;
        var n: usize = 0;
        for (past.bodies) |d| {
            if (d.crate == crate and j.crates[crate].column(d, .parent) != ids.Def.none) n += 1;
        }
        return n;
    }
};

test "rust.reuse a script that prints something else still finds what the last check left" {
    const t = std.testing;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const Fixture = struct {
        const below = "#![no_core] " ++ prelude ++
            \\#[lang="copy"] pub trait Copy {} #[lang="drop"] pub trait Drop { fn drop(&mut self); }
            \\#[rustc_builtin_macro] macro_rules! env {()=>{}}
            \\pub fn hash() -> &'static str { env!("HASH") } pub fn uses() -> &'static str { hash() } pub fn apart() -> i32 { 1 }
        ;

        fn read(_: A, file: []const u8) ![]const u8 {
            return if (mem.eql(u8, file, "app")) "pub fn above() -> &'static str { dep::uses() }" else below;
        }
    };
    const units = [_]Unit{ script_unit, built_by_script, app_unit };
    const at: At = .{ .home = try tmp.dir.realPathFileAlloc(t.io, ".", a), .base = @splat(1) };
    var last: ?struct { keys: []const session.Key, place: Own.Place } = null;
    // How many bodies are checked after the script printed this. None the second time: each crate has its verdict.
    for ([_]struct { []const u8, usize }{
        .{ "one", 4 },
        .{ "one", 0 },
        .{ "two", 1 },
        .{ "three", 1 },
        .{ "one", 0 },
    }, 0..) |case, n| {
        errdefer debug.print("step {d}\n", .{n});
        var plan = try session.Plan.init(a, &units, &.{2});
        var output = scriptOutput(&.{.{ .env = .{ .name = "HASH", .value = case[0] } }});
        Blake3.hash(case[0], &output.digest, .{});
        plan.scripts = &.{output};
        const plan_keys = try plan.keys(a);
        const judged: Judged = try .of(a, at, &plan, Fixture.read);
        try t.expectEqual(0, judged.status);
        try t.expectEqual(case[1], judged.checked);
        if (last) |l| {
            try t.expectEqual(mem.eql(u8, case[0], "one") and n == 1, meta.eql(l.keys[1], plan_keys[1]));
            try t.expectEqual(l.place, judged.own.place.?);
        }
        last = .{ .keys = plan_keys, .place = judged.own.place.? };
    }
}

test "rust.reuse a verdict counts only while the build script gives the crate the same" {
    const t = std.testing;
    const Given = struct { printed: []const Directive = &.{}, made: []const u8 = "" };
    const Fixture = struct {
        threadlocal var source: []const u8 = "";
        threadlocal var made: []const u8 = "";

        fn read(_: A, file: []const u8) ![]const u8 {
            return if (mem.endsWith(u8, file, "made.rs")) made else source;
        }

        /// Checks the crate of `worktree` after its script gave it this.
        fn run(a: A, at: At, worktree: []const u8, given: Given) !Judged {
            made = given.made;
            var units = [_]Unit{ script_unit, built_by_script };
            for (&units) |*unit| {
                unit.package.dir = worktree;
                unit.package.workspace = worktree;
            }
            units[1].root = try fs.path.join(a, &.{ worktree, "lib.rs" });
            var plan = try session.Plan.init(a, &units, &.{1});
            plan.printed = .{ .dir = worktree, .as = "" };
            var output = scriptOutput(given.printed);
            // The store has another one for each worktree.
            output.out_dir = try mem.concat(a, u8, &.{ "/store", worktree, "/out" });
            plan.scripts = &.{output};
            return .of(a, at, &plan, read);
        }
    };
    const head = "#![no_core] " ++ prelude ++
        \\#[rustc_builtin_macro] macro_rules! env {()=>{}}
        \\#[rustc_builtin_macro] macro_rules! concat {()=>{}}
        \\#[rustc_builtin_macro] macro_rules! include {()=>{}}
        \\
    ;
    const copy = "#[lang=\"copy\"] pub trait Copy {} ";
    for ([_]struct { source: []const u8, right: Given, wrong: Given }{
        .{
            .source = copy ++ "#[cfg_attr(relaxed, allow(overflowing_literals))] pub fn f() -> u8 { 256 }",
            .right = .{ .printed = &.{.{ .cfg = "relaxed" }} },
            .wrong = .{ .printed = &.{.{ .cfg = "strict" }} },
        },
        .{
            .source = copy ++ "#[cfg(strict)] pub fn f() -> u8 { true }",
            .right = .{ .printed = &.{.{ .cfg = "relaxed" }} },
            .wrong = .{ .printed = &.{.{ .cfg = "strict" }} },
        },
        .{
            .source = copy ++ "#[cfg(level=\"2\")] pub fn f() -> u8 { true }",
            .right = .{ .printed = &.{.{ .cfg = "level=\"1\"" }} },
            .wrong = .{ .printed = &.{.{ .cfg = "level=\"2\"" }} },
        },
        .{
            .source = "#[lang=\"drop\"] pub trait Drop { fn drop(&mut self); } " ++
                "#[lang=env!(\"ONE\")] pub trait One {} #[lang=env!(\"TWO\")] pub trait Two {} " ++
                "pub struct S; impl One for S {} " ++
                "pub fn f(x: S) -> (S, S) { (x, x) }",
            .right = .{ .printed = &.{
                .{ .env = .{ .name = "ONE", .value = "copy" } },
                .{ .env = .{ .name = "TWO", .value = "freeze" } },
            } },
            .wrong = .{ .printed = &.{
                .{ .env = .{ .name = "ONE", .value = "freeze" } },
                .{ .env = .{ .name = "TWO", .value = "copy" } },
            } },
        },
        .{
            .source = copy ++ "pub fn f() -> u8 { include!(concat!(env!(\"OUT_DIR\"), \"/made.rs\")) }",
            .right = .{ .made = "1" },
            .wrong = .{ .made = "true" },
        },
        .{
            .source = copy ++ "pub fn f() -> u8 { include!(env!(\"MADE\")) }",
            .right = .{ .printed = &.{.{ .env = .{ .name = "MADE", .value = "/one/made.rs" } }}, .made = "1" },
            .wrong = .{ .printed = &.{.{ .env = .{ .name = "MADE", .value = "/two/made.rs" } }}, .made = "true" },
        },
    }) |case| {
        var tmp = t.tmpDir(.{});
        defer tmp.cleanup();
        var arena = heap.ArenaAllocator.init(t.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        errdefer debug.print("{s}\n", .{case.source});
        const at: At = .{ .home = try tmp.dir.realPathFileAlloc(t.io, ".", a), .base = @splat(1) };
        Fixture.source = try mem.concat(a, u8, &.{ head, case.source });
        var first: ?Key = null;
        // Another worktree and an unchanged script find the verdict. The other output is judged each time it comes.
        for ([_]struct { []const u8, Given, u8, bool }{
            .{ "/tmp/wt-a", case.right, 0, false },
            .{ "/tmp/wt-a", case.right, 0, true },
            .{ "/tmp/wt-b", case.right, 0, true },
            .{ "/tmp/wt-b", case.wrong, 1, false },
            .{ "/tmp/wt-a", case.wrong, 1, false },
            .{ "/tmp/wt-b", case.right, 0, true },
        }, 0..) |step, n| {
            errdefer debug.print("step {d}\n", .{n});
            const worktree, const given, const status, const known = step;
            const run = try Fixture.run(a, at, worktree, given);
            const key = run.keys[1];
            if (first == null) first = key;
            try t.expectEqual(status, run.status);
            try t.expectEqual(known, run.own.past == null);
            try t.expectEqual(status == 0, mem.eql(u8, &first.?, &key));
        }
    }
}

test "rust.reuse a body is checked again when the same text comes from another crate's macro" {
    const t = std.testing;
    const Fixture = struct {
        threadlocal var above: []const u8 = "";
        threadlocal var below: []const u8 = "";

        fn read(_: A, file: []const u8) ![]const u8 {
            if (mem.endsWith(u8, file, "extra.rs")) return "pub fn f(s: &dep::Shelf) { s.recent() }";
            return if (mem.eql(u8, file, "app")) above else below;
        }
    };
    for ([_]struct { above: []const u8, right: []const u8, wrong: []const u8, edition: ids.Edition = .rust2021 }{
        // A number that is too large wraps where it is the macro's own.
        .{
            .above = "pub fn f() -> u8 { dep::m!(256) }",
            .right = "($x:tt) => { 256 }",
            .wrong = "($x:tt) => { $x }",
        },
        // The same through a macro of `app`.
        .{
            .above = "macro_rules! own { ($x:tt) => { dep::m!($x) } } pub fn f() -> u8 { own!(256) }",
            .right = "($x:tt) => { 256 }",
            .wrong = "($x:tt) => { $x }",
        },
        // An object without `dyn` is right where a macro of 2018 took it for a name.
        .{
            .above = "pub trait Tr {} dep::m!(Tr);",
            .right = "($x:ident) => { pub fn g(_: &$x) {} }",
            .wrong = "($x:tt) => { pub fn g(_: &$x) {} }",
            .edition = .rust2018,
        },
        // A method that is too new for the `rust_version` of `app` is right where `app` did not write its name.
        .{
            .above = "#[rustc_builtin_macro] macro_rules! include { () => {} } " ++
                "dep::m!(pub fn f(s: &dep::Shelf) { s.recent() });",
            .right = "($($x:tt)*) => { include!(\"extra.rs\"); }",
            .wrong = "($($x:tt)*) => { $($x)* }",
        },
    }) |case| {
        var tmp = t.tmpDir(.{});
        defer tmp.cleanup();
        var arena = heap.ArenaAllocator.init(t.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        errdefer debug.print("{s}\n", .{case.above});
        const at: At = .{ .home = try tmp.dir.realPathFileAlloc(t.io, ".", a), .base = @splat(1) };
        var units = [_]Unit{ script_unit, built_by_script, app_unit };
        units[1].edition = case.edition;
        units[2].primary = true;
        Fixture.above = case.above;
        Fixture.below = try mem.concat(a, u8, &.{
            "#![no_core] #![feature(staged_api)] ",
            prelude,
            "#[lang=\"copy\"] pub trait Copy {} ",
            "pub struct Shelf; impl Shelf { #[stable(feature=\"new\", since=\"1.81.0\")] pub fn recent(&self) {} } ",
            "#[cfg(right)] #[macro_export] macro_rules! m { ",
            case.right,
            " } #[cfg(not(right))] #[macro_export] macro_rules! m { ",
            case.wrong,
            " }",
        });
        for ([_]bool{ true, false, true }, 0..) |right, n| {
            errdefer debug.print("step {d}\n", .{n});
            var plan = try session.Plan.init(a, &units, &.{2});
            plan.rust_version = .{ 1, 80, 0 };
            plan.scripts = &.{scriptOutput(if (right) &.{.{ .cfg = "right" }} else &.{})};
            try t.expectEqual(@intFromBool(!right), (try Judged.of(a, at, &plan, Fixture.read)).status);
        }
    }
}

test "rust.reuse two worktrees share checked-crates-1 and checked-bodies-1 while isolating CARGO_MANIFEST_DIR" {
    const t = std.testing;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const State = struct {
        threadlocal var source: []const u8 = "";

        fn read(_: A, _: []const u8) ![]const u8 {
            return source;
        }
    };
    const common = "#![no_core] " ++ prelude ++
        \\#[lang="copy"] pub trait Copy {} #[lang="drop"] pub trait Drop { fn drop(&mut self); }
        \\#[rustc_builtin_macro] macro_rules! env {()=>{}}
        \\#[rustc_builtin_macro] macro_rules! file {()=>{}}
        \\pub fn alpha() -> i32 { 1 }
        \\pub fn beta() -> i32 { 2 }
        \\pub fn where_from() -> &'static str { file!() }
    ;
    const edited = "#![no_core] " ++ prelude ++
        \\#[lang="copy"] pub trait Copy {} #[lang="drop"] pub trait Drop { fn drop(&mut self); }
        \\#[rustc_builtin_macro] macro_rules! env {()=>{}}
        \\#[rustc_builtin_macro] macro_rules! file {()=>{}}
        \\pub fn alpha() -> i32 { 1 }
        \\pub fn beta() -> i32 { 3 }
        \\pub fn where_from() -> &'static str { file!() }
    ;
    const with_dir = common ++ "\npub fn manifest() -> &'static str { env!(\"CARGO_MANIFEST_DIR\") }";
    const at: At = .{ .home = try tmp.dir.realPathFileAlloc(t.io, ".", a), .base = @splat(2) };

    const Run = struct {
        fn go(
            alloc: A,
            store_at: At,
            worktree: []const u8,
            src: []const u8,
        ) !Judged {
            var unit = library;
            unit.package.dir = worktree;
            unit.package.workspace = worktree;
            unit.primary = true;
            unit.edition = .rust2024;
            unit.target.path = "src/lib.rs";
            unit.root = try fs.path.join(alloc, &.{ worktree, "src", "lib.rs" });
            unit.env = &.{
                .{ .name = "CARGO_MANIFEST_DIR", .value = worktree },
                .{ .name = "CARGO_MANIFEST_PATH", .value = try fs.path.join(alloc, &.{ worktree, "Cargo.toml" }) },
            };
            var plan = try session.Plan.init(alloc, &.{unit}, &.{0});
            plan.printed = .{ .dir = worktree, .as = "" };
            State.source = src;
            const judged: Judged = try .of(alloc, store_at, &plan, State.read);
            try t.expectEqual(0, judged.status);
            return judged;
        }
    };

    // Identical crate across two worktrees: WT-A checks 3 bodies, WT-B hits checked-crates-1 (0 bodies).
    const wt_a = try Run.go(a, at, "/tmp/wt-a", common);
    const wt_b = try Run.go(a, at, "/tmp/wt-b", common);
    try t.expectEqual(3, wt_a.checked);
    try t.expectEqual(0, wt_b.checked);
    try t.expectEqual(wt_a.own.place.?, wt_b.own.place.?);
    try t.expectEqual(wt_a.keys[0], wt_b.keys[0]);

    // A 1-line edit in WT-B misses checked-crates-1 and reuses untouched bodies via WT-A's checked-bodies-1.
    const wt_b_edit = try Run.go(a, at, "/tmp/wt-b", edited);
    try t.expectEqual(1, wt_b_edit.checked);
    try t.expectEqual(wt_a.own.place.?, wt_b_edit.own.place.?);
    try t.expect(!mem.eql(u8, &wt_a.keys[0], &wt_b_edit.keys[0]));

    // Expanding env!("CARGO_MANIFEST_DIR") produces distinct keys across worktrees and re-checks only that body.
    const dir_a = try Run.go(a, at, "/tmp/wt-a", with_dir);
    const dir_b = try Run.go(a, at, "/tmp/wt-b", with_dir);
    try t.expectEqual(wt_a.own.place.?, dir_a.own.place.?);
    try t.expectEqual(dir_a.own.place.?, dir_b.own.place.?);
    try t.expect(!mem.eql(u8, &dir_a.keys[0], &dir_b.keys[0]));
    try t.expectEqual(1, dir_b.checked);
}

/// A library whose `line` is the line of its caller.
const with_line = "#![no_core] " ++ prelude ++
    \\#[lang="copy"] pub trait Copy {} impl Copy for u32 {} impl Copy for &'static Location<'static> {}
    \\#[lang="panic_location"] pub struct Location<'a> { filename: &'a str, line: u32, col: u32 }
    \\#[rustc_intrinsic] pub const fn caller_location() -> &'static Location<'static>;
    \\#[track_caller] pub const fn line() -> u32 { caller_location().line }
    \\#[prelude_import] use crate::pre::rust_2024::*; pub mod pre { pub mod rust_2024 {} }
    \\#[macro_export] #[rustc_diagnostic_item="format_macro"] macro_rules! format { ($($x:tt)*) => { 1 } }
;

test "rust.reuse a crate whose text has holes is judged again when a constant that reads its own line moves" {
    const t = std.testing;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const home = try tmp.dir.realPathFileAlloc(t.io, ".", a);
    const State = struct {
        threadlocal var source: []const u8 = "";

        fn read(_: A, file: []const u8) ![]const u8 {
            return if (mem.eql(u8, file, "app")) source else with_line;
        }
    };
    // Right only on line 1.
    const own = "pub const LINE: u32 = dep::line(); pub fn here() -> [u8; LINE as usize] { [0; 1] } " ++
        "pub fn holes(n: u8) -> i32 { f\"a {n}\" }";
    var app = app_unit;
    app.edition = .blaze2027;
    app.dependencies = &.{.{ .unit = 0, .extern_name = "dep" }};
    // As a crate of the program, and as a published one, whose script can write other lines.
    for ([_]bool{ false, true }, 1..) |published, base| {
        for ([_]struct { []const u8, u8, bool }{
            .{ own, 0, false },
            .{ own, 0, true },
            .{ "\n" ++ own, 1, false },
            .{ own, 0, true },
        }, 0..) |step, n| {
            errdefer debug.print("published {} step {d}\n", .{ published, n });
            State.source, const status, const known = step;
            var at: At = .{ .home = home, .base = @splat(@intCast(base)) };
            if (published) {
                var front = try session.Session.init(a, &.{});
                var plan = try session.Plan.init(a, &.{ library, app }, &.{1});
                while (try plan.next(&front, State.read)) |_| {}
                at.contents = try a.dupe(?Key, &.{ null, publishedContent(plan.built[1].?) });
            }
            var plan = try session.Plan.init(a, &.{ library, app }, &.{1});
            const judged: Judged = try .of(a, at, &plan, State.read);
            try t.expectEqual(status, judged.status);
            try t.expectEqual(known, judged.own.past == null);
        }
    }
}

test "rust.reuse a crate that reads no line is found again when one beside it was found by its lines" {
    const t = std.testing;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const State = struct {
        threadlocal var beside: []const u8 = "";

        fn read(_: A, file: []const u8) ![]const u8 {
            if (mem.eql(u8, file, "app")) return "pub const LINE: u32 = dep::line();";
            return if (mem.eql(u8, file, "beside")) beside else with_line;
        }
    };
    var app = app_unit;
    app.edition = .blaze2027;
    app.dependencies = &.{.{ .unit = 0, .extern_name = "dep" }};
    var beside = app;
    beside.crate_name = "beside";
    beside.root = "beside";
    const at: At = .{ .home = try tmp.dir.realPathFileAlloc(t.io, ".", a), .base = @splat(1) };
    const stored = try verdicts.Verdicts.open(t.io, at.home);
    defer stored.close();
    // `beside` has another text each time, so it is checked, and `app` only the first time.
    for ([_][]const u8{ "pub fn f() -> i32 { 1 }", "pub fn f() -> i32 { 2 }" }) |text| {
        State.beside = text;
        var plan = try session.Plan.init(a, &.{ library, app, beside }, &.{ 1, 2 });
        const judged: Judged = try .of(a, at, &plan, State.read);
        try t.expectEqual(0, judged.status);
        // The key without the lines.
        try t.expect(!try stored.has(verdicts.checkedKey(judged.keys[1])));
        try t.expect(try stored.has(verdicts.checkedKey(judged.keys[2])));
    }
}

test "rust.reuse a crate is judged again when only the spaces that a constant quotes change" {
    const t = std.testing;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const home = try tmp.dir.realPathFileAlloc(t.io, ".", a);
    const State = struct {
        threadlocal var source: []const u8 = "";
        const own = "#![feature(no_core)] #![no_core] " ++ prelude ++
            \\#[lang="copy"] trait Copy {}
            \\#[rustc_intrinsic] const fn blaze_source_of<F>() -> &'static str;
            \\#[rustc_intrinsic] const fn blaze_function_digest<F>() -> &'static str;
            \\#[rustc_intrinsic] const unsafe fn transmute<A, B>(a: A) -> B;
            \\const fn size(text: &'static str) -> usize { let x: (*const u8, usize) = unsafe { transmute(text) }; x.1 }
            \\const fn len<F: Copy>(_: F) -> usize { size(blaze_source_of::<F>()) }
            \\const fn len_of<F: Copy>(_: F) -> usize { size(blaze_function_digest::<F>()) }
            \\macro_rules! same { ($e:expr) => { $e } }
            \\
        ;

        fn read(_: A, _: []const u8) ![]const u8 {
            return source;
        }
    };
    for ([_]struct { []const u8, u8, bool }{
        .{ "pub const N: [u8; 3] = [0; len(|| 1+2)];", 0, false },
        .{ "pub const N: [u8; 3] = [0; len(|| 1+2)];", 0, true },
        .{ "pub const N: [u8; 3] = [0; len(|| 1 + 2)];", 1, false },
        .{ "pub const N: [u8; 3] = [0; same!(len(|| 1+2))];", 0, false },
        .{ "pub const N: [u8; 3] = [0; same!(len(|| 1+2))];", 0, true },
        .{ "pub const N: [u8; 3] = [0; same!(len(|| 1 + 2))];", 1, false },
        .{ "fn three() -> i32 { 1+2 } pub const D: [u8; 64] = [0; len_of(three)];", 0, false },
        .{ "fn three() -> i32 { 1+2 } pub const D: [u8; 64] = [0; len_of(three)];", 0, true },
        .{ "fn three() -> i32 { 1 + 2 } pub const D: [u8; 64] = [0; len_of(three)];", 0, false },
    }, 0..) |step, n| {
        errdefer debug.print("step {d}\n", .{n});
        const text, const status, const known = step;
        State.source = try mem.concat(a, u8, &.{ State.own, text });
        var unit = library;
        unit.edition = .rust2024;
        var plan = try session.Plan.init(a, &.{unit}, &.{0});
        const judged: Judged = try .of(a, .{ .home = home, .base = @splat(7) }, &plan, State.read);
        try t.expectEqual(status, judged.status);
        try t.expectEqual(known, judged.own.past == null);
    }
}

/// The crate of `worktree` after its macros.
fn expanded(a: A, given: struct {
    read: @FieldType(names.Options, "read"),
    worktree: []const u8 = "/tmp/wt-a",
    /// `env!("MADE")`.
    made: []const u8 = "",
    edition: ids.Edition = .rust2024,
}) !names.Crate {
    const symbols = try a.create(names.Symbols);
    try symbols.init(a);
    const c = try names.build(a, .{
        .symbols = symbols,
        .id = @fromBackingInt(0),
        .name = "demo",
        .file = try fs.path.join(a, &.{ given.worktree, "src", "lib.rs" }),
        .printed = .{ .dir = given.worktree, .as = "" },
        .read = given.read,
        .edition = given.edition,
        .env = &.{
            .{ .key = "CARGO_MANIFEST_DIR", .value = given.worktree },
            .{ .key = "MADE", .value = given.made },
        },
    });
    try sound(&c);
    return c;
}

test "rust.reuse verdict content distinguishes decoded format_args builtin inputs across worktrees" {
    const t = std.testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const State = struct {
        fn read(_: A, _: []const u8) ![]const u8 {
            return
            \\#![no_core]
            \\#[rustc_builtin_macro(env)] macro_rules! env {()=>{}}
            \\#[rustc_builtin_macro(format_args)] macro_rules! render {()=>{}}
            \\pub fn msg() { let _ = render!(env!("CARGO_MANIFEST_DIR")); }
            ;
        }
    };
    var digests: [2]Key = undefined;
    for ([_][]const u8{ "/tmp/wt-a", "/tmp/wt-b" }, &digests) |worktree, *out| {
        const c = try expanded(a, .{ .worktree = worktree, .read = State.read });
        try t.expectEqual(1, c.builtins.inputs.count());
        out.* = content(&c);
    }
    try t.expect(!mem.eql(u8, &digests[0], &digests[1]));
}

test "rust.reuse verdict content has a blank only where the parser decides by it" {
    const t = std.testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const State = struct {
        threadlocal var body: []const u8 = "";

        fn read(alloc: A, _: []const u8) ![]const u8 {
            return std.fmt.allocPrint(alloc, "#![no_core] type S = (a: u8); fn f(fail: S) -> u8 {{ {s} }}", .{body});
        }
    };
    var first: ?Key = null;
    // A field, and a variant that the function fails with.
    for ([_]struct { []const u8, bool }{
        .{ "fail.a", true },
        .{ "fail. a", true },
        .{ "fail .a", false },
    }) |case| {
        State.body, const same = case;
        errdefer debug.print("{s}\n", .{State.body});
        const c = try expanded(a, .{ .read = State.read, .edition = .blaze2027 });
        const got = content(&c);
        if (first == null) first = got;
        try t.expectEqual(same, mem.eql(u8, &first.?, &got));
    }
}

test "rust.reuse verdict content has the text of a file that a builtin macro read" {
    const t = std.testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const State = struct {
        threadlocal var body: []const u8 = "";
        threadlocal var text: []const u8 = "";

        fn read(alloc: A, file: []const u8) ![]const u8 {
            if (!mem.endsWith(u8, file, "lib.rs")) return text;
            return mem.concat(alloc, u8, &.{
                \\#![no_core]
                \\#[rustc_builtin_macro] macro_rules! concat {()=>{}}
                \\#[rustc_builtin_macro] macro_rules! include_str {()=>{}}
                \\#[rustc_builtin_macro(format_args)] macro_rules! render {()=>{}}
                \\
                ,
                body,
            });
        }
    };
    for ([_][]const u8{
        "pub fn f() { let _ = render!(include_str!(\"x\")); }",
        "pub fn f() { let _ = concat!(include_str!(\"x\")); }",
    }) |body| {
        errdefer debug.print("{s}\n", .{body});
        State.body = body;
        var got: [2]Key = undefined;
        for ([_][]const u8{ "one", "two" }, &got) |text, *out| {
            State.text = text;
            const c = try expanded(a, .{ .read = State.read });
            out.* = content(&c);
        }
        try t.expect(!mem.eql(u8, &got[0], &got[1]));
    }
}

test "rust.reuse the verdict of a published crate has the names and lines of the files that its script gave it" {
    const t = std.testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const item = "pub fn f() {}";
    // All texts have as many bytes, lines and characters.
    const Files = struct { made: []const u8 = "/*é*/\n mod below; /*ab*/", below: []const u8 = "/*é */\n " ++ item };
    const State = struct {
        threadlocal var files: Files = .{};

        fn read(_: A, file: []const u8) ![]const u8 {
            if (mem.endsWith(u8, file, "lib.rs")) return
            \\#![no_core]
            \\#[rustc_builtin_macro] macro_rules! env {()=>{}}
            \\#[rustc_builtin_macro] macro_rules! include {()=>{}}
            \\include!(env!("MADE"));
            ;
            if (mem.endsWith(u8, file, "below.rs")) return files.below;
            return if (mem.endsWith(u8, file, "mod.rs")) error.FileNotFound else files.made;
        }
    };
    var first: ?[2]Key = null;
    for ([_]struct {
        worktree: []const u8 = "/tmp/wt-a",
        made: []const u8 = "/out/made.rs",
        files: Files = .{},
        same: bool,
    }{
        .{ .same = true },
        .{ .worktree = "/tmp/wt-b", .same = true },
        // The script picks another file, one of its own or one of the crate.
        .{ .made = "/out/other.rs", .same = false },
        .{ .made = "/tmp/wt-a/src/other.rs", .same = false },
        // The line, the character of two bytes, or the first token starts at another byte.
        .{ .files = .{ .made = "/*é*/ \nmod below; /*ab*/" }, .same = false },
        .{ .files = .{ .made = "/*ab*/\n mod below; /*é*/" }, .same = false },
        .{ .files = .{ .made = "/*é*/\nmod below;  /*ab*/" }, .same = false },
        .{ .files = .{ .below = "/*é */ \n" ++ item }, .same = false },
    }, 0..) |case, n| {
        errdefer debug.print("case {d}\n", .{n});
        State.files = case.files;
        const c = try expanded(a, .{ .read = State.read, .worktree = case.worktree, .made = case.made });
        const got: [2]Key = .{ content(&c), publishedContent(&c) };
        if (first == null) first = got;
        try t.expectEqual(first.?[0], got[0]);
        try t.expectEqual(case.same, mem.eql(u8, &first.?[1], &got[1]));
    }
}

test "rust.reuse verdict content distinguishes tokens that only their macro tells apart" {
    const t = std.testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const State = struct {
        fn read(_: A, _: []const u8) ![]const u8 {
            return
            \\#![no_core]
            \\macro_rules! inner { ($x:ident) => { let x = (1); $x } }
            \\pub fn f(x: bool) { inner!(x); }
            ;
        }
    };
    const c = try expanded(a, .{ .read = State.read });
    // As a procedural macro gives the same text, but as a name of its caller, at another place, of an older edition or
    // with other spaces.
    var changed: usize = 0;
    for (c.buffers.items) |*source| {
        if (source.tokens.origin == .file) continue;
        const origins = try a.alloc(Tokens.Origin, source.tokens.tags.len);
        for (origins, 0..) |*o, i| o.* = source.tokens.origin.at(i);
        const kept = source.tokens.origin;
        defer source.tokens.origin = kept;
        const loose: Tokens.Origins = .{ .loose = origins };
        // As a buffer keeps them, and as it does where they do not fit.
        for ([_]bool{ true, false }) |small| {
            source.tokens.origin = if (small) try loose.keep(a) else loose;
            const before = content(&c);
            for (origins) |*o| {
                const was = o.*;
                inline for (comptime meta.fieldNames(Tokens.Origin)) |name| {
                    const field = &@field(o, name);
                    field.* = switch (@TypeOf(field.*)) {
                        bool => !field.*,
                        ids.Context => if (field.* == .root) @fromBackingInt(1) else .root,
                        ids.Edition => if (field.* == .rust2018) .rust2021 else .rust2018,
                        Tokens.Spacing => if (field.* == .alone) .joined else .alone,
                        Tokens.Wrap => if (field.* == .syntax) .bare else .syntax,
                        ids.Span => .{ .buffer = field.buffer, .token = field.token + 1 },
                        else => @compileError("no other value for " ++ name),
                    };
                    source.tokens.origin = if (small) try loose.keep(a) else loose;
                    try t.expect(!mem.eql(u8, &before, &content(&c)));
                    field.* = @field(was, name);
                }
                changed += 1;
            }
        }
    }
    try t.expect(changed != 0);
}

/// Programs that use one library, which a build script gives its `cfg`s, above a base that is built before.
const Programs = struct {
    threadlocal var given: Given = undefined;

    const Given = struct {
        /// Of the program.
        name: []const u8,
        bin: []const u8,
        lib: []const u8 = plain,
        /// What the build script of the library says.
        printed: []const Directive = &.{},
        depth: check.Depth = .flow,
    };
    const plain =
        \\pub fn alpha(x: i32) -> i32 { x + 1 }
        \\pub fn beta(x: i32) -> i32 { x + 2 }
        \\pub fn gamma(x: i32) -> i32 { alpha(x) + beta(x) }
    ;

    fn read(_: A, file: []const u8) ![]const u8 {
        if (mem.eql(u8, file, "dep")) return given.lib;
        if (!mem.eql(u8, file, "base")) return given.bin;
        return prelude ++
            \\#[lang="copy"] pub trait Copy {}
            \\#[lang="drop"] pub trait Drop { fn drop(&mut self); }
            \\pub mod prelude { pub mod rust_2021 { pub use crate::Copy; } }
            \\#[prelude_import] use prelude::rust_2021::*;
            \\// What `global_allocator` needs.
            \\#[lang="alloc_layout"] struct Shape;
            \\struct Boundary;
            \\impl Shape {
            \\    #[unstable(feature="ptr_alignment_type")] unsafe fn typed(a: usize, b: Boundary) -> Self { Shape }
            \\}
            \\#[stable(feature="global_alloc", since="1.0")] unsafe trait Memory {
            \\    unsafe fn clear(&self, s: Shape) -> *mut u8 { loop {} }
            \\    unsafe fn give(&self, s: Shape) -> *mut u8;
            \\    unsafe fn take(&self, p: *mut u8, s: Shape);
            \\    unsafe fn change(&self, p: *mut u8, s: Shape, n: usize) -> *mut u8 { loop {} }
            \\}
        ;
    }

    /// Checks the library, which is crate 1, and the program that uses it.
    fn run(a: A, at: At, what: Given) !Judged {
        given = what;
        var below = try session.Session.init(a, &.{});
        _ = try below.add(.{
            .symbols = below.symbols,
            .id = @fromBackingInt(0),
            .name = "base",
            .file = "base",
            .read = read,
            .edition = .rust2024,
        });
        var base = try below.queries(1);
        var worker = base.worker(a, 0);
        try worker.buildIndex();
        var program = library;
        program.target = .{ .kind = .bin, .name = what.name, .path = what.name };
        program.crate_name = what.name;
        program.root = what.name;
        program.dependencies = &.{.{ .unit = 1, .extern_name = "dep" }};
        var plan = try session.Plan.init(a, &.{ script_unit, built_by_script, program }, &.{2});
        plan.scripts = &.{scriptOutput(what.printed)};
        return .above(a, &base, at, &plan, read, what.depth);
    }
};

test "rust.reuse programs share the bodies of a library, and an edit checks only its own" {
    const t = std.testing;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const at: At = .{ .home = try tmp.dir.realPathFileAlloc(t.io, ".", a), .base = @splat(5) };
    const edited = try mem.replaceOwned(u8, a, Programs.plain, "x + 2", "x + 20");
    // How many bodies of the library are checked. A check of the types alone keeps less than the shared file has, and
    // must not write over it.
    var shared: ?Own.Shared = null;
    for ([_]struct { []const u8, []const u8, check.Depth, ?usize }{
        .{ "one", Programs.plain, .flow, 3 },
        .{ "two", Programs.plain, .flow, 0 },
        .{ "three", edited, .flow, 1 },
        .{ "four", edited, .types, null },
        .{ "five", edited, .flow, 0 },
    }, 1..) |case, n| {
        const name, const lib, const depth, const checked = case;
        errdefer debug.print("{s}\n", .{name});
        const bin = try std.fmt.allocPrint(a, "pub fn main() {{ let _ = dep::gamma({d}); }}", .{n});
        const judged = try Programs.run(a, at, .{ .name = name, .bin = bin, .lib = lib, .depth = depth });
        try t.expectEqual(0, judged.status);
        if (checked) |count| {
            try t.expectEqual(count, judged.checkedIn(1));
            try t.expectEqual(1, judged.checkedIn(2));
        }
        const place = judged.own.place.?.shared.?;
        try t.expectEqual(2, place.end);
        if (shared) |before| try t.expectEqual(before, place);
        shared = place;
    }
}

test "rust.reuse programs share a body only while the build script of its library prints the same" {
    const t = std.testing;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const at: At = .{ .home = try tmp.dir.realPathFileAlloc(t.io, ".", a), .base = @splat(5) };
    var shared: ?Own.Shared = null;
    for ([_]struct { []const u8, bool, usize }{
        .{ "relaxed", true, 1 },
        .{ "strict", false, 1 },
        .{ "relaxed_again", true, 0 },
    }) |case| {
        const name, const relaxed, const checked = case;
        errdefer debug.print("{s}\n", .{name});
        const judged = try Programs.run(a, at, .{
            .name = name,
            .bin = "pub fn main() { let _ = dep::gamma(1); }",
            .lib = "#[cfg_attr(relaxed, allow(overflowing_literals))] pub fn gamma(_: i32) -> u8 { 256 }",
            .printed = if (relaxed) &.{.{ .cfg = "relaxed" }} else &.{},
        });
        try t.expectEqual(relaxed, judged.status == 0);
        try t.expectEqual(checked, judged.checkedIn(1));
        const place = judged.own.place.?.shared.?;
        if (shared) |before| try t.expectEqual(before, place);
        shared = place;
    }
}

test "rust.reuse a program that defines something for all crates shares no bodies" {
    const t = std.testing;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const at: At = .{ .home = try tmp.dir.realPathFileAlloc(t.io, ".", a), .base = @splat(5) };
    for ([_]struct { hook: []const u8, allocator: bool = false }{
        .{ .hook = "#![feature(lang_items)] #[lang=\"blaze_auto_copy\"] pub trait L {}" },
        .{ .hook = "#[panic_handler] fn stop() -> ! { loop {} }" },
        .{ .hook = "#![feature(lang_items)] unsafe extern \"Rust\" { #[lang=\"panic_impl\"] fn hook(); }" },
        .{ .hook = "#![feature(lang_items)] #[lang=\"drop_with\"] pub trait Cleanup {}" },
        .{
            .hook =
            \\#![feature(decl_macro, rustc_attrs)]
            \\#[rustc_builtin_macro(global_allocator)] pub macro pool($t:tt) {}
            \\struct S;
            \\#[pool] static G: S = S;
            ,
            .allocator = true,
        },
    }, 0..) |case, n| {
        errdefer debug.print("{s}\n", .{case.hook});
        const judged = try Programs.run(a, at, .{
            .name = try std.fmt.allocPrint(a, "hook{d}", .{n}),
            .bin = try mem.concat(a, u8, &.{ case.hook, " pub fn main() {}" }),
        });
        // `S` is no allocator, which only a check of the types says.
        if (!case.allocator) try t.expectEqual(0, judged.status);
        try t.expectEqual(case.allocator, judged.crates[2].builtins.attributes.allocator != null);
        try t.expectEqual(null, judged.own.place.?.shared);
    }
}

//! `rust/facts.zig`: which parts of a program's facts an edit, an environment or a configuration changes.
const std = @import("std");
const ids = @import("../ids.zig");
const Database = @import("../session.zig").Database;
const IdMap = @import("../map.zig").Map;
const Facts = @import("../facts.zig").Facts;
const item = @import("../facts.zig").item;
const parts = @import("../facts.zig").parts;
const Def = ids.Def;
const A = std.mem.Allocator;
const ArrayList = std.ArrayList;
const debug = std.debug;
const heap = std.heap;
const mem = std.mem;

const Small = struct {
    threadlocal var text: []const u8 = "";
    threadlocal var edition: ids.Edition = .rust2021;
    threadlocal var functions: []const Def = &.{};
    threadlocal var gone: []const Def = &.{};
    /// What the build script printed.
    threadlocal var script: struct {
        env: []const @import("../names/builtin.zig").Env = &.{},
        cfg: @import("../names/cfg.zig").Set = .{},
    } = .{};

    fn read(_: A, _: []const u8) ![]const u8 {
        return text;
    }

    /// `a` keeps all of it.
    fn facts(a: A, source: []const u8, edited: ?[]const u8) !Facts {
        return with(a, source, edited, false);
    }

    /// `macros`: it uses a crate `m` with those of `Fake`.
    fn with(a: A, source: []const u8, edited: ?[]const u8, macros: bool) !Facts {
        const Session = @import("../session.zig").Session;
        text = source;
        const s = try a.create(Session);
        s.* = try .init(a, &.{});
        const proc = @import("../names/proc.zig");
        const fake = try a.create(proc.Fake);
        fake.* = .{ .a = a };
        const expander: ?proc.Expander = if (macros) .{ .context = fake, .run = proc.Fake.run } else null;
        const deps = try a.alloc(@import("../names/crate.zig").Dependency, @intFromBool(macros));
        for (deps) |*dep| {
            dep.* = .{
                .name = "m",
                .crate = try s.add(.{
                    .symbols = s.symbols,
                    .id = @fromBackingInt(0),
                    .name = "m",
                    .file = proc.Fake.macros,
                    .read = proc.Fake.read,
                    .edition = .rust2021,
                }),
            };
        }
        const c = try s.add(.{
            .symbols = s.symbols,
            .id = @fromBackingInt(@as(u32, @intFromBool(macros))),
            .deps = deps,
            .expander = expander,
            .name = "small",
            .file = "file",
            .read = read,
            .edition = edition,
            .again = edited != null,
            .env = script.env,
            .cfg = script.cfg,
        });
        if (edited) |after| {
            const splice = @import("../names/splice.zig");
            try splice.prepare(a, @constCast(c), &.empty);
            var scratch: @import("../scratch.zig").Scratch = .init(a);
            const out = try splice.into(
                a,
                &scratch,
                @constCast(c),
                &.{c},
                try .of(a, &.{c}),
                expander,
                &.{.{ .buffer = @fromBackingInt(0), .src = after }},
            );
            functions = out.functions;
            gone = out.gone;
        }
        const db = try a.create(Database);
        db.* = try s.queries(1);
        if (edited != null) {
            for (gone) |d| {
                db.definitions[db.offsets[d.crate] + d.index] = .none;
            }
        }
        var q = db.worker(a, 0);
        try q.buildIndex();
        return .read(a, std.testing.allocator, db, .{ .pool = null });
    }

    /// Of the items: s shell, b body, c children, + new, - gone.
    fn changes(a: A, old: Facts, new: Facts) ![]const u8 {
        var out: ArrayList(u8) = .empty;
        var at: IdMap(u128, usize) = .empty;
        for (new.names, 0..) |name, i| try std.testing.expect(try at.fetchPut(a, name, i) == null);
        for (old.names, old.db.definitions, 0..) |name, d, i| {
            if (item(old.db.crates.unkept[0], d)) {
                const was = old.digests[i * parts ..][0..parts];
                const j = at.fetchRemove(name) orelse {
                    try out.print(a, " -{s}", .{try path(a, old.db, d)});
                    continue;
                };
                const is = new.digests[j.value * parts ..][0..parts];
                for (was, is, "sbct") |x, y, part| {
                    if (x != y and part != 't') try out.print(a, " {c}{s}", .{ part, try path(a, old.db, d) });
                }
            }
        }
        for (new.names, new.db.definitions) |name, d| {
            if (at.contains(name) and item(new.db.crates.unkept[0], d)) {
                try out.print(a, " +{s}", .{try path(a, new.db, d)});
            }
        }
        return mem.trim(u8, out.items, " ");
    }

    fn path(a: A, db: *Database, d: Def) ![]const u8 {
        const c = db.crates.unkept[d.crate];
        const row = c.row(d);
        const name = if (row.name == .empty) @tagName(row.kind) else c.symbols.get(row.name);
        return if (row.parent == Def.none)
            ""
        else
            std.fmt.allocPrint(a, "{s}.{s}", .{ try path(a, db, row.parent), name });
    }
};

test "rust.facts an edit changes the parts that it is in and nothing else" {
    const t = std.testing;
    const base =
        \\#![no_core]
        \\#[lang="sized"] trait Sized {} #[lang="copy"] trait Copy {}
        \\macro_rules! twice { ($e:expr) => { ($e, $e) } }
        \\mod inner { pub trait T { fn t(&self) -> u8; const N: usize; } pub struct S { pub a: u8, b: [u8; 1] } }
        \\use inner::T;
        \\impl T for u8 { fn t(&self) -> u8 { 1 } const N: usize = 3; }
        \\impl<X: T> T for [X; 2] { fn t(&self) -> u8 { 2 } const N: usize = 4; }
        \\enum E { A(u8), B { x: u16 } }
        \\fn one(a: u8, b: u8) -> (u8, u8) { let c = a; twice!(c) }
        \\fn two<L>(x: L) -> L { let f = |y: L| y; f(x) }
    ;
    // What is replaced, by what, and what changes.
    for ([_][3][]const u8{
        .{ "let c = a", "/* said */ let  c = a", "" },
        .{ "enum E", "\n\n/// Said.\nenum E", "" },
        .{ "let c = a", "let c = b", "b.one" },
        .{ "let c = a; twice!(c)", "let d = a; twice!(d)", "b.one" },
        .{ "($e, $e)", "($e, a)", "b.one" },
        .{ "a: u8, b: u8)", "a: u8, b: u16)", "s.one" },
        .{ "|y: L| y", "|y: L| { y }", "b.two" },
        .{ "b: [u8; 1]", "b: [u8; 2]", "s.inner.S" },
        .{ "B { x: u16 }", "B { x: u32 }", "s.E" },
        .{ "{ 2 }", "{ 3 }", "b.impl.t" },
        .{ "N: usize = 4", "N: usize = 5", "b.impl.N" },
        .{ "enum E", "fn new() {} enum E", "c +.new" },
        .{ "impl T for u8", "impl T for u16", "c -.impl -.impl.t -.impl.N +.impl +.impl.t +.impl.N" },
        .{ "use inner::T;", "use inner::{T, S};", "" },
    }) |case| {
        var arena: heap.ArenaAllocator = .init(t.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        const old = try Small.facts(a, base, null);
        errdefer debug.print("{s} -> {s}\n", .{ case[0], case[1] });
        try t.expectEqual(1, mem.count(u8, base, case[0]));
        const new = try Small.facts(a, try mem.replaceOwned(u8, a, base, case[0], case[1]), null);
        try t.expectEqualStrings(case[2], try Small.changes(a, old, new));
    }
}

// The text is the same here, and only what a build script printed is not. All that an answer can read of that is in
// these digests, because no key of a body of the program's own crates has it.
test "rust.facts another environment or configuration changes the parts that it made and nothing else" {
    const t = std.testing;
    const macros =
        \\#![no_core] #[lang="sized"] trait Sized {} #[lang="copy"] trait Copy {}
        \\#[rustc_builtin_macro] macro_rules! env {()=>{}} #[rustc_builtin_macro] macro_rules! option_env {()=>{}}
        \\#[rustc_builtin_macro] macro_rules! concat {()=>{}} #[rustc_builtin_macro] macro_rules! global_asm {()=>{}}
        \\#[rustc_builtin_macro] macro_rules! cfg {()=>{}} enum Option<T> { Some(T), None } use Option::{Some, None};
        \\macro_rules! own { ($e:expr) => { ($e, 1) } }
        \\fn apart() {}
        \\
    ;
    const Case = struct { source: []const u8, changes: []const u8 };
    var wrong: usize = 0;
    for ([_]Case{
        .{ .source = "fn one() -> u8 { 1 }", .changes = "" },
        .{
            .source = "fn one() -> &'static str { env!(\"X\") } fn two() -> &'static str { one() }",
            .changes = "b.one",
        },
        .{ .source = "fn one() -> &'static str { concat!(\"a\", env!(\"X\")) }", .changes = "b.one" },
        .{ .source = "fn one() -> (&'static str, i32) { own!(env!(\"X\")) }", .changes = "b.one" },
        .{ .source = "fn one() -> bool { cfg!(on) }", .changes = "b.one" },
        .{ .source = "const ONE: &str = env!(\"X\"); fn two() -> &'static str { ONE }", .changes = "b.ONE" },
        .{ .source = "fn one(#[cfg(on)] x: u8) {}", .changes = "s.one" },
        .{ .source = "struct One { a: u8, #[cfg(on)] b: u8 }", .changes = "s.One c.One" },
        // What these decide is in no token of the item.
        .{ .source = "#[export_name = env!(\"X\")] fn one() {}", .changes = "s.one" },
        .{ .source = "#[link_section = env!(\"X\")] static ONE: u8 = 1;", .changes = "s.ONE" },
        .{ .source = "struct One { #[cfg_attr(on, allow(dead_code))] a: u8 }", .changes = "s.One" },
        .{ .source = "enum One { #[cfg_attr(on, allow(dead_code))] A, B }", .changes = "s.One" },
        .{
            .source = "enum One { #[cfg_attr(on, allow(dead_code))] A(u8), #[cfg_attr(on, allow(dead_code))] B { b: u8 } }",
            .changes = "s.One",
        },
        .{ .source = "global_asm!(env!(\"X\"));", .changes = "s.global_asm" },
    }) |case| {
        var arena: heap.ArenaAllocator = .init(t.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        const source = try mem.concat(a, u8, &.{ macros, case.source });
        defer Small.script = .{};
        Small.script = .{ .env = &.{.{ .key = "X", .value = ".text" }} };
        const old = try Small.facts(a, source, null);
        const same = try Small.facts(a, source, null);
        try t.expectEqualStrings("", try Small.changes(a, old, same));
        Small.script = .{ .env = &.{.{ .key = "X", .value = ".data" }}, .cfg = .{ .flags = &.{"on"} } };
        const new = try Small.facts(a, source, null);
        const changes = try Small.changes(a, old, new);
        if (new.db.crates.unkept[0].faults().len == 0 and mem.eql(u8, case.changes, changes)) continue;
        debug.print("{s}\nchanges `{s}` with {d} faults\n", .{
            case.source,                          changes,
            new.db.crates.unkept[0].faults().len,
        });
        wrong += 1;
    }
    try t.expectEqual(0, wrong);
}

test "rust.facts an edited body with calls of procedural macros says the same as one that is read again" {
    const t = std.testing;
    const base =
        \\#![no_core]
        \\#[lang="sized"] trait Sized {} #[lang="copy"] trait Copy {} trait T { fn t(&self) -> u8 { 9 } }
        \\macro_rules! made { ($n:ident) => { mod util { m::build!{ pub(super) enum Out { $n, Off } pub(super) type Mask = u8; } } use util::Out; } }
        \\m::build!{ struct Before; }
        \\fn one() -> u8 { m::build!(7) }
        \\fn two(a: u8) -> u8 { let b = a; made!(On); let o = Out::On; b }
        \\fn three() -> u8 { 3 }
    ;
    for ([_]struct { []const u8, []const u8, bool }{
        // The same input, and another.
        .{ "m::build!(7)", "let x = 1; m::build!(7)", true },
        .{ "m::build!(7)", "m::build!(8)", true },
        .{ "let b = a; made!", "let b = 1; let c = b; made!", true },
        .{ "let o = Out::On", "let o = Out::Off; let m: util::Mask = 1", true },
        .{ "made!(On); let o = Out::On; b", "a", true },
        .{
            "{ 3 }",
            "{ m::build!{ struct A; impl T for A { fn t(&self) -> u8 { m::build!(1) } } fn f() -> u8 { 2 } } A.t() }",
            true,
        },
        .{ "{ 3 }", "{ made!(X); let m::build!(y) = 3; let z: m::build!(u8) = y; z }", true },
        // It says no.
        .{ "{ 3 }", "{ m::broken!{} }", true },
        // An item that a macro replaces.
        .{ "{ 3 }", "{ #[m::wrap] struct A; 3 }", true },
        // A derive, also in front of the macro that replaces the item: the crate has lists of these.
        .{ "{ 3 }", "{ #[derive(m::Show)] #[m::wrap] struct A; 3 }", false },
        .{ "{ 3 }", "{ #[derive(m::Show)] struct A; 3 }", false },
        .{ "{ 3 }", "{ m::build!{ #[derive(m::Show)] struct A; } 3 }", false },
    }) |case| {
        var arena = heap.ArenaAllocator.init(t.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        errdefer debug.print("{s} -> {s}\n", .{ case[0], case[1] });
        try t.expectEqual(1, mem.count(u8, base, case[0]));
        const after = try mem.replaceOwned(u8, a, base, case[0], case[1]);
        if (!case[2]) {
            try t.expectError(error.NotSpliced, Small.with(a, base, after, true));
            continue;
        }
        const new = try Small.with(a, after, null, true);
        const put = try Small.with(a, base, after, true);
        var at: IdMap(u128, usize) = .empty;
        for (new.names, 0..) |name, i| {
            if (new.db.definitions[i] != Def.none) try t.expect(try at.fetchPut(a, name, i) == null);
        }
        for (put.names, put.db.definitions, 0..) |name, d, i| {
            if (d != Def.none) {
                const j = at.fetchRemove(name) orelse return error.UnknownName;
                try t.expectEqualSlices(
                    u128,
                    new.digests[j.value * parts ..][0..parts],
                    put.digests[i * parts ..][0..parts],
                );
            }
        }
        try t.expectEqual(0, at.count());
        const faults = .{ new.db.crates.unkept[1].faults(), put.db.crates.unkept[1].faults() };
        try t.expectEqual(faults[0].len, faults[1].len);
        for (faults[0], faults[1]) |x, y| {
            try t.expectEqual(x.code, y.code);
            try t.expectEqualStrings(x.text, y.text);
        }
    }
}

test "rust.facts an edit of the room before a `.` counts where it decides what `fail` means" {
    const t = std.testing;
    Small.edition = .blaze2027;
    defer Small.edition = .rust2021;
    const before = "#![no_core] type E { a } fn f() -> u8 ! E { fail .a }";
    // One blank makes it a variant that `f` fails with. Else it is a field of `fail`, which does not exist.
    for ([_][]const u8{ "fail  .a", "fail\n    .a", "fail/* */.a", "fail.a" }) |body| {
        errdefer debug.print("{s}\n", .{body});
        var arena: heap.ArenaAllocator = .init(t.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        const after = try mem.replaceOwned(u8, a, before, "fail .a", body);
        const faults = (try Small.facts(a, before, after)).db.crates.unkept[0].faults();
        try t.expectEqual(1, faults.len);
        try t.expectEqualStrings("fail", faults[0].text);
    }
}

test "rust.facts spaces count where a message quotes them" {
    const t = std.testing;
    defer Small.edition = .rust2021;
    for ([_]struct { ids.Edition, [4][]const u8 }{
        .{ .blaze2027, .{ "fn f(x: u8) -> u8 requires x>0 { x+1 }", "x>0", "x > 0", "s.f" } },
        .{ .blaze2027, .{ "fn f(x: u8) -> u8 ensures result>0 { x+1 }", "result>0", "result > 0", "s.f" } },
        .{ .blaze2027, .{ "fn f(x: u8) -> u8 requires x>0 { x+1 }", "x+1", "x + 1", "" } },
        .{ .rust2021, .{ "#[blaze::requires(x>0)] fn f(x: u8) -> u8 { x+1 }", "x>0", "x > 0", "s.f" } },
        .{ .rust2021, .{ "fn all(code x: bool) {} fn f(x: u8) { all(x>0) }", "x>0", "x > 0", "b.f" } },
        .{ .rust2021, .{ "fn all(code x: bool) {} fn f(x: bool) { all(!x) }", "!x", "! x", "" } },
        .{ .rust2021, .{ "fn all(code x: bool) {} fn f(x: bool) { all((!x)) }", "!x", "! x", "" } },
        .{ .rust2021, .{ "fn all(code x: u8) {} fn f(x: u8) { all(x+1) }", "x+1", "x + 1", "" } },
        .{ .rust2021, .{ "fn all(code x: bool) {} fn f(x: u8) { all((x>0 && x<9)) }", "x>0", "x > 0", "b.f" } },
        .{ .rust2021, .{ "fn all(code x: bool) {} fn f(x: u8) { all(x>0 && !(x==9)) }", "!(x", "! (x", "" } },
        .{ .rust2021, .{ "fn all(code x: bool) {} fn f(x: u8) { all(x>0 && x<9) }", "x<9", "x < 9", "b.f" } },
        .{
            .rust2021,
            .{ "fn all(code x: bool) {} fn f(x: u8) { all(x>0 && (x<9 && x!=5)) }", "x!=5", "x != 5", "b.f" },
        },
        // The words of a comment are not known here, and must not hide the comparison beside it.
        .{
            .rust2021,
            .{
                "fn all(code x: bool) {} fn f(x: u8) { all(x>0 && { /** said */ fn g() {} true }) }",
                "x>0",
                "x > 0",
                "b.f",
            },
        },
        .{ .rust2021, .{ "fn all(x: bool) {} fn f(x: u8) { all(x>0) }", "x>0", "x > 0", "" } },
    }) |case| {
        const source, const from, const to, const changes = case[1];
        errdefer debug.print("{s}: {s} -> {s}\n", .{ source, from, to });
        Small.edition = case[0];
        var arena: heap.ArenaAllocator = .init(t.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        const base = try mem.concat(a, u8, &.{ "#![no_core] #[lang=\"sized\"] trait Sized {} ", source });
        const old = try Small.facts(a, base, null);
        try t.expectEqual(0, old.db.crates.unkept[0].faults().len);
        const new = try Small.facts(a, try mem.replaceOwned(u8, a, base, from, to), null);
        try t.expectEqualStrings(changes, try Small.changes(a, old, new));
    }
}

test "rust.facts a crate with an edited body put in says the same as one that is read again" {
    const t = std.testing;
    const base =
        \\#![no_core]
        \\#[lang="sized"] trait Sized {} #[lang="copy"] trait Copy {}
        \\macro_rules! twice { ($e:expr) => { ($e, $e) } }
        \\mod inner { pub trait T { fn t(&self) -> u8 { 9 } const N: usize; } pub struct S { pub a: u8 } pub fn free() -> u8 { 1 } }
        \\use inner::T;
        \\impl T for u8 { fn t(&self) -> u8 { 1 } const N: usize = 3; }
        \\fn one(a: u8, b: u8) -> (u8, u8) { let c = a; twice!(c) }
        \\macro_rules! twice { ($e:expr) => { ($e, 1) } }
        \\fn two<'x, L>(x: &'x L, n: [u8; 2]) -> &'x L { let f = |y: L| y; let g = |z: u8| [z; 4]; x }
        \\/// Said.
        \\async fn three(s: inner::S) -> u8 { let S = 1; loop { if S == 1 { break 'a'; } } S }
        \\fn four() { fn five() {} five() }
        \\fn six<X: T>(x: X) -> u8 { 6 }
        \\fn nine() -> u8 { struct N; impl T for N { fn t(&self) -> u8 { fn ten() -> u8 { 10 } ten() } const N: usize = 0; } N.t() }
        \\fn wide(n: [u8; { fn own() -> usize { 12 } 1 }]) { let c = || 11; }
        \\fn later(n: [u8; { let g = async || 1; 1 }]) { let c = || 15; }
        \\fn marked(n: [u8; { let g = #[inline] || 1; 1 }]) { let c = || 18; }
        \\#[cfg(any())] mod off { use super::*; fn seven() { 7 } }
        \\#[cfg(any())] fn eight() { 8 }
    ;
    // The third says whether the edit can be put in.
    for ([_]struct { []const u8, []const u8, bool }{
        .{ "let c = a", "\n// said\nlet  c = a", true },
        .{ "let c = a", "let c = b", true },
        .{ "let c = a; twice!(c)", "let d = a; (d, twice!(d))", true },
        .{ "twice!(c) }", "a }", true },
        .{ "{ 9 }", "{ super::inner::free() }", true },
        .{ "|z: u8| [z; 4]", "|z: u8| [z; { 4 + 1 }]", true },
        .{ "|y: L| y", "|y: &'x L| y", true },
        .{ "let S = 1;", "let S = s.a; let r: &'static u8 = &S;", true },
        .{ "{ 6 }", "{ let y = &x; y.t() + X::N + <X as T>::N }", true },
        .{ "// Said.", "// Said now.", true },
        .{ "let f = |y: L| y;", "", true },
        .{ "{ 6 }", "{ || 6 }", true },
        .{ "{ 6 }", "{ missing }", true },
        .{ "{ 6 }", "{ use inner::S; 6 }", true },
        .{ "{ 6 }", "{ const K: u8 = 6; static H: [u8; 2] = [K; 2]; fn own(x: u8) -> u8 { x } own(K) }", true },
        .{ "fn five() {} five()", "fn seven() {} seven()", true },
        .{
            "{ 6 }",
            "{ #[allow(unused_imports)] use inner::S; #[inline] fn own() {} #[allow(dead_code)] static H: u8 = 1; 6 }",
            true,
        },
        .{ "|y: L| y", "#[allow(unused)] |y: L| y", true },
        .{ "{ 6 }", "{ #[no_mangle] fn own() {} 6 }", false },
        .{ "{ 6 }", "{ struct Own; 6 }", true },
        .{
            "{ 6 }",
            "{ #[repr(u8)] enum Own<A> { One(A) = 1, Two { a: A } = { 1 + 1 } } type Of = Own<u8>; let own: Of = Own::One(1); 6 }",
            true,
        },
        .{
            "{ 6 }",
            "{ mod own { pub trait More { const M: u8; type O; fn more(&self) -> u8 { 1 } } } use own::More; 6 }",
            true,
        },
        .{ "{ 6 }", "{ union Own { a: u8 } impl Own { fn own(self) -> u8 { 6 } } Own { a: 1 }.own() }", true },
        .{ "{ 6 }", "{ #[lang = \"own\"] struct Own; 6 }", false },
        .{ "{ 6 }", "{ extern \"C\" { fn own(); } 6 }", false },
        // The signature has a block with an item, which gets a new module. That item's own body is like any other.
        .{ "|| 11", "|| 13", false },
        .{ "{ 12 }", "{ let x = 13; x }", true },
        // A closure with an attribute there gets a new definition too, as `Splice.next` matches none that has one.
        .{ "|| 18", "|| 19", false },
        // The two closures of an async one in the signature share a place.
        .{ "|| 15", "|| 17", true },
        .{ "{ 7 }", "{ missing } struct Seven; #[cfg(any())] mod inner {}", true },
        .{ "{ 8 }", "{ let x = 9; }", true },
        .{ "{ 10 }", "{ let c = || 11; c() }", true },
        .{ "ten() }", "ten(); 9 }", true },
        .{ "{ 10 } ten() }", "{ 11 } 9 }", true },
        .{ "N.t() }", "N.t(); 9 }", true },
        .{ "{ 7 }", "{ 7 + ; }", false },
        .{ "{ 8 }", "{ fn }", false },
        .{ "fn eight()", "fn eight(x: u8)", false },
        .{ "{ 6 }", "{ impl T for u16 { const N: usize = 1; } 6 }", true },
        .{ "five() }", "five(); }", true },
        .{ "a: u8, b: u8)", "a: u8, b: u16)", false },
        .{ "{ 6 }", "{ 6 ) }", false },
        .{ "{ 6 }", "{ 6 + ; }", false },
    }) |case| {
        var arena: heap.ArenaAllocator = .init(t.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        errdefer debug.print("{s} -> {s}\n", .{ case[0], case[1] });
        try t.expectEqual(1, mem.count(u8, base, case[0]));
        const after = try mem.replaceOwned(u8, a, base, case[0], case[1]);
        if (!case[2]) {
            try t.expectError(error.NotSpliced, Small.facts(a, base, after));
            continue;
        }
        const new = try Small.facts(a, after, null);
        var put = try Small.facts(a, base, after);
        const old = try Small.facts(a, base, null);
        var at: IdMap(u128, usize) = .empty;
        for (new.names, 0..) |name, i| try t.expect(try at.fetchPut(a, name, i) == null);
        for (put.names, put.db.definitions, 0..) |name, d, i| {
            if (d != Def.none) {
                const j = at.fetchRemove(name) orelse return error.UnknownName;
                try t.expectEqualSlices(
                    u128,
                    new.digests[j.value * parts ..][0..parts],
                    put.digests[i * parts ..][0..parts],
                );
            }
        }
        try t.expectEqual(0, at.count());
        const c = .{ new.db.crates.unkept[0], put.db.crates.unkept[0] };
        try t.expectEqual(c[0].faults().len, c[1].faults().len);
        // Where definitions came or went, the places differ: `project/program_image.zig` tests how they are filled.
        if (new.names.len != old.names.len or
            mem.indexOfScalar(Def, put.db.definitions[0..old.names.len], .none) != null)
        {
            continue;
        }
        // Behind them is only room for more.
        put.names = put.names[0..new.names.len];
        put.digests = put.digests[0..new.digests.len];
        try t.expectEqualSlices(u128, new.names, put.names);
        // The same from those of before.
        const again: Facts = .{
            .db = put.db,
            .crates = 0,
            .below = 0,
            .names = old.names,
            .digests = try a.dupe(u128, old.digests),
        };
        const changed = try again.again(a, t.allocator, @constCast(again.digests), Small.functions, &.{});
        try t.expectEqualSlices(u128, new.digests, again.digests);
        var count: usize = 0;
        for (old.digests, new.digests) |x, y| count += @intFromBool(x != y);
        try t.expectEqual(count, changed.len);
        for (new.db.definitions) |d| {
            const x = try c[0].find(c[0].row(d).place, null);
            const y = try c[1].find(c[1].row(d).place, null);
            try t.expectEqual(x == null, y == null);
            if (x) |spot| try t.expectEqual(spot.offset, y.?.offset);
        }
    }
}

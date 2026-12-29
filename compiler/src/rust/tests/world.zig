//! `blaze world` on small programs, from their text to the records.
const std = @import("std");
const rust = @import("../mod.zig");
const check = @import("../check.zig");
const world = @import("../world/mod.zig");
const reuse = @import("../reuse.zig");
const edits = @import("reuse.zig");
const rustSession = @import("../session.zig").Session;
const ArrayList = std.ArrayList;
const Io = std.Io;
const debug = std.debug;
const heap = std.heap;
const json = std.json;
const Allocator = std.mem.Allocator;
const testing = std.testing;
const header = rust.mono.fixture[0..std.mem.indexOf(u8, rust.mono.fixture, "fn leaf").?];
const S = []const u8;

threadlocal var text: S = "";
/// Another crate of the same check, which has nothing wrong.
const beside = "#![feature(no_core)] #![no_core] pub struct Beside;";

fn read(_: Allocator, file: S) !S {
    if (std.mem.eql(u8, file, "leaf.rs") or std.mem.eql(u8, file, "renamed.rs")) return leaf_text;
    if (std.mem.eql(u8, file, "bridge.rs")) return bridge_text;
    return if (std.mem.eql(u8, file, "beside.rs")) beside else text;
}

/// One `blaze world`, with what it leaves for the next.
const Run = struct {
    report: S,
    asked: [3]usize,
    text: S,
    named_edits: usize,
    copies: S,
    left: []align(16) const u8,
    /// Bodies' heads, bodies and functions that were read.
    made: [3]usize,

    fn run(of_: *anyopaque, db: *@import("../session.zig").Database, keeping: ?reuse.Keeping) Allocator.Error!void {
        return @as(*world.Asked, @ptrCast(@alignCast(of_))).run(db, keeping);
    }

    /// Null keeps nothing.
    fn of(a: Allocator, src: S, before: ?[]align(16) const u8) !Run {
        return inEdition(a, src, before, .rust2024);
    }

    fn inEdition(a: Allocator, src: S, before: ?[]align(16) const u8, edition: rust.ids.Edition) !Run {
        return query(a, src, before, edition, null);
    }

    fn query(
        a: Allocator,
        src: S,
        before: ?[]align(16) const u8,
        edition: rust.ids.Edition,
        request: ?world.fact.Request,
    ) !Run {
        return visitQuery(a, src, before, edition, request, null);
    }

    fn inspect(
        a: Allocator,
        src: S,
        before: ?[]align(16) const u8,
        edition: rust.ids.Edition,
        comptime visitor: anytype,
    ) !Run {
        return visitQuery(a, src, before, edition, null, visitor);
    }

    fn visitQuery(
        a: Allocator,
        src: S,
        before: ?[]align(16) const u8,
        edition: rust.ids.Edition,
        request: ?world.fact.Request,
        comptime visitor: anytype,
    ) !Run {
        var arena: heap.ArenaAllocator = .init(testing.allocator);
        defer arena.deinit();
        const mem = arena.allocator();
        text = src;
        var s = try rustSession.init(mem, &.{});
        const other = try s.add(.{
            .symbols = s.symbols,
            .id = @fromBackingInt(0),
            .name = "beside",
            .file = "beside.rs",
            .read = read,
            .edition = .rust2024,
        });
        const c = try s.add(.{
            .symbols = s.symbols,
            .id = @fromBackingInt(1),
            .name = "entry",
            .file = "entry.rs",
            .read = read,
            .edition = edition,
            .cfg = .{ .flags = &.{"test"} },
        });
        return finish(
            a,
            mem,
            &s,
            &.{ .{ .crate = other }, .{ .crate = c } },
            before,
            edition,
            @splat(7),
            request,
            visitor,
        );
    }

    fn finish(
        a: Allocator,
        mem: Allocator,
        s: *rustSession,
        roots: []const check.Root,
        before: ?[]align(16) const u8,
        edition: rust.ids.Edition,
        key: reuse.Key,
        request: ?world.fact.Request,
        comptime visitor: anytype,
    ) !Run {
        const c = roots[roots.len - 1].crate;
        // What a harness would run.
        const tests = try mem.alloc(rust.ids.Def, c.builtins.tests.items.len);
        for (tests, c.builtins.tests.items) |*to, x| to.* = c.owners.get(x.place).?;
        @constCast(c).tests = tests;
        var db = try s.queries(1);
        var asked: world.Asked = .{
            .a = mem,
            .backing = testing.allocator,
            .c = c,
            .dir = "",
            .read = read,
            .request = request,
        };
        var past: reuse.Past = .{ .key = key, .bytes = before orelse &.{}, .also = .{ .of = &asked, .run = run } };
        // As the command does.
        const found = try check.program(
            mem,
            testing.allocator,
            &db,
            roots,
            .{},
            if (before == null) null else &past,
            .flow,
            null,
        );
        var diagnostics: ArrayList(u8) = .empty;
        try diagnostics.print(a, "{d} {d}/{d} {any}\n", .{ found.status(), found.checked, found.bodies, found.clean });
        for (found.faults) |f| {
            try diagnostics.print(a, "{any} {any} {any} {s} {s} {s} {s} {s}", .{
                f.cause,
                f.codes,
                f.certain,
                f.reason,
                f.left,
                f.right,
                f.field,
                f.through,
            });
            for ([_]?check.Site{ f.at, f.related, f.implied_by }) |site| {
                try diagnostics.append(a, '|');
                if (site) |x| {
                    if (try x.crate.find(x.place, x.token)) |spot| {
                        try diagnostics.print(a, "{s}:{d}+{d}", .{ spot.file, spot.offset, spot.len });
                    }
                }
            }
            try diagnostics.append(a, '\n');
        }
        if (before == null) try asked.run(&db, null);
        const w = try asked.made;
        if (comptime @TypeOf(visitor) != @TypeOf(null)) try visitor(mem, &w);
        try testing.expectEqual(null, try w.outline.broken());
        var to: Io.Writer.Allocating = .init(a);
        if (request != null) {
            try w.writeFacts(&to.writer);
        } else {
            try w.write(
                mem,
                .{ .name = "entry", .version = "1.0.0", .edition = edition.name(), .target = "none" },
                &to.writer,
            );
        }
        const left = try a.alignedAlloc(u8, .@"16", (past.left orelse past.bytes).len);
        @memcpy(left, past.left orelse past.bytes);
        var named_edits: usize = 0;
        for (w.facts) |fact| {
            if (fact.name == .named_arguments) {
                if (try w.nameArguments(mem, fact.owner)) |fix| named_edits += fix.edits.len;
            }
        }
        var copies: world.Copies = .{};
        try copies.collect(mem, "entry", &w);
        var groups: Io.Writer.Allocating = .init(a);
        try copies.write(&groups.writer);
        return .{
            .report = diagnostics.items,
            .asked = past.counts.asked,
            .text = to.written(),
            .named_edits = named_edits,
            .copies = groups.written(),
            .left = left,
            .made = w.made orelse @splat(0),
        };
    }
};

test "rust.world typed facts survive moving a definition and invalidate on type change" {
    var arena: heap.ArenaAllocator = .init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const r: world.fact.Request = .{ .definition = "crate::f", .kind = .type };
    const body = "fn f(x: u32) -> u32 { let y = x; y }";
    const cold = try Run.query(a, header ++ body, &.{}, .rust2024, r);
    try testing.expect(std.mem.indexOf(u8, cold.text, "u32") != null);
    const warm = try Run.query(a, header ++ body, cold.left, .rust2024, r);
    try testing.expectEqualStrings(cold.text, warm.text);
    try testing.expectEqual(0, warm.made[1]);
    const moved = try Run.query(a, header ++ "fn g() {} " ++ body, warm.left, .rust2024, r);
    try testing.expectEqualStrings(cold.text, moved.text);
    const fresh = try Run.query(a, header ++ "fn g() {} " ++ body, null, .rust2024, r);
    try testing.expectEqualStrings(fresh.text, moved.text);
    const changed = try Run.query(a, header ++ "fn f(x: u64) -> u64 { x }", moved.left, .rust2024, r);
    try testing.expect(std.mem.indexOf(u8, changed.text, "u64") != null);
}

test "rust.world private rename covers calls and doc links and refuses capture" {
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const source = header ++ "fn old() -> i32 { 1 }\n/// See [`old`] and [`crate::old`].\nfn taken() -> i32 { old() }";
    _ = try Run.inspect(arena.allocator(), source, null, .rust2024, struct {
        fn visit(a: Allocator, w: *const world.World) !void {
            const plan = try w.rename(a, "crate::old", "fresh");
            try testing.expect(plan == .edits);
            try testing.expectEqual(4, plan.edits.len);
            for (plan.edits) |e| try testing.expectEqualStrings("old", e.original[e.start..e.end]);
            try testing.expect((try w.rename(a, "crate::old", "taken")) == .refusal);
            try testing.expect((try w.rename(a, "crate::old", "a b")) == .refusal);
        }
    }.visit);
}

const Records = struct {
    lines: []const json.Value,
    src: S,

    fn of(a: Allocator, own: S) !Records {
        return inEdition(a, own, .rust2024);
    }

    fn inEdition(a: Allocator, own: S, edition: rust.ids.Edition) !Records {
        const src = try std.mem.concat(a, u8, &.{ header, own });
        const run = try Run.inEdition(a, src, null, edition);
        var lines: ArrayList(json.Value) = .empty;
        var it = std.mem.tokenizeScalar(u8, run.text, '\n');
        while (it.next()) |line| try lines.append(a, try json.parseFromSliceLeaky(json.Value, a, line, .{}));
        return .{ .lines = lines.items, .src = src };
    }

    /// The bodies that nobody read, which say nothing of what they do: a test that wants no `?` asks this too.
    fn unreadBodies(r: *const Records, a: Allocator) !S {
        var out: ArrayList(u8) = .empty;
        for (r.lines[r.lines.len - 1].object.get("unread").?.array.items) |x| {
            const why = x.object.get("why").?.string;
            if (std.mem.startsWith(u8, why, "body: ")) {
                try out.print(a, "{s} {s}\n", .{ x.object.get("id").?.string, why });
            }
        }
        return out.items;
    }

    fn item(r: *const Records, id: S) !json.ObjectMap {
        for (r.lines) |x| {
            if (x.object.get("kind") != null and std.mem.eql(u8, x.object.get("id").?.string, id)) return x.object;
        }
        return error.NoSuchItem;
    }

    /// `word=id` of each ref, or `word=?`.
    fn refs(r: *const Records, a: Allocator, id: S) !S {
        var out: ArrayList(u8) = .empty;
        for ((try r.item(id)).get("refs").?.array.items) |x| {
            const row = x.array.items;
            try out.print(a, "{s}{s}={s}", .{
                if (out.items.len == 0) "" else " ",
                r.src[@intCast(row[0].integer)..@intCast(row[1].integer)],
                if (std.mem.eql(u8, row[2].string, "unresolved")) "?" else row[2].string,
            });
        }
        return out.items;
    }

    /// `fact value why` of each fact, with the text at its place.
    fn facts(r: *const Records, a: Allocator, id: S) !S {
        var out: ArrayList(u8) = .empty;
        for ((try r.item(id)).get("facts").?.array.items) |x| {
            const f = x.object;
            const at: S = if (f.get("at").? == .array) r.cut(f.get("at").?) else "-";
            try out.print(a, "{s}{s} @{s}: {s}{s}{s}\n", .{
                if (std.mem.eql(u8, f.get("state").?.string, "derived")) "" else "? ",
                f.get("fact").?.string,
                at,
                f.get("value").?.string,
                if (f.get("why").?.string.len == 0) "" else ", ",
                f.get("why").?.string,
            });
        }
        return out.items;
    }

    fn cut(r: *const Records, span: json.Value) S {
        const x = span.array.items;
        return r.src[@intCast(x[0].integer)..@intCast(x[1].integer)];
    }
};

test "rust.world spans, parents, uses and refs of a small crate" {
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const r: Records = try .of(
        a,
        "mod m { /// Two.\n pub struct P(pub i32); impl P { pub fn get(&self) -> i32 { self.0 } } } use m::P; fn f(p: &P) -> i32 { p.get() } fn run() -> i32 { f(&P(1)) }",
    );
    try testing.expectEqualStrings(
        "/// Two.\n pub struct P(pub i32);",
        r.cut((try r.item("crate::m::P")).get("span").?),
    );
    try testing.expectEqualStrings("crate::m", (try r.item("crate::m::P")).get("parent").?.string);
    const f = try r.item("crate::f");
    try testing.expectEqualStrings("fn f(p: &P) -> i32 { p.get() }", r.cut(f.get("span").?));
    try testing.expectEqualStrings("crate::m::P", f.get("uses").?.object.get("head").?.array.items[0].string);
    // The method is known from the type of `p`.
    var method = false;
    for (f.get("refs").?.array.items) |ref| {
        const x = ref.array.items;
        if (std.mem.eql(u8, r.src[@intCast(x[0].integer)..@intCast(x[1].integer)], "get")) {
            method = std.mem.endsWith(u8, x[2].string, "::get");
        }
    }
    try testing.expect(method);
    const end = r.lines[r.lines.len - 1].object;
    try testing.expectEqual(@as(i64, @intCast(r.lines.len - 2)), end.get("definitions").?.integer);
}

test "rust.world facts: what nobody wrote, and what a call can do through others" {
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const r: Records = try .of(a,
        \\unsafe extern "C" { fn getenv() -> i32; fn mystery() -> i32; }
        \\fn deep() -> i32 { unsafe { getenv() } }
        \\fn env() -> i32 { deep() }
        \\fn quiet() -> i32 { let x = 3; x }
        \\fn odd() -> i32 { unsafe { mystery() } }
        \\fn pointer(f: fn() -> i32) -> i32 { f() }
        \\fn run() -> i32 { quiet() }
    );
    try testing.expectEqualStrings("type @x: i32\n", try r.facts(a, "crate::quiet"));
    try testing.expectEqualStrings("reaches @deep: environment, crate::deep\n", try r.facts(a, "crate::env"));
    try testing.expect(std.mem.indexOf(u8, try r.facts(a, "crate::deep"), "foreign @getenv: crate::getenv") != null);
    for ([_]S{ "crate::odd", "crate::pointer" }) |id| {
        for ([_]S{ "? panics", "? allocates", "? blocks", "? reaches" }) |x|
            try testing.expect(std.mem.indexOf(u8, try r.facts(a, id), x) != null);
    }
}

test "rust.world lifetimes that a head leaves out" {
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const r: Records = try .of(a,
        \\struct W<'a>(&'a i32);
        \\impl W<'_> { fn both(&self, other: &i32) -> &i32 { self.0 } }
        \\fn one<'x>(n: i32, p: &'x i32) -> &i32 { p }
        \\fn from(n: i32, p: &i32) -> &i32 { p }
        \\static K: &i32 = &1;
        \\fn run() -> i32 { *from(1, &2) }
    );
    try testing.expectEqualStrings("lifetime @&: its own\nlifetime @&: of p\n", try r.facts(a, "crate::from"));
    try testing.expectEqualStrings("lifetime @&: 'x\n", try r.facts(a, "crate::one"));
    try testing.expectEqualStrings("lifetime @&: 'static\n", try r.facts(a, "crate::K"));
    var method: ?S = null;
    for (r.lines) |x| {
        if (x.object.get("name")) |n| {
            if (n == .string and std.mem.eql(u8, n.string, "both")) {
                method = try r.facts(a, x.object.get("id").?.string);
            }
        }
    }
    try testing.expectEqualStrings("lifetime @&: its own\nlifetime @&: its own\nlifetime @&: of self\n", method.?);
}

test "rust.world what is unsafe in a head, with a body or without one" {
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const r: Records = try .of(a,
        \\unsafe extern "C" { fn raw() -> i32; safe fn calm() -> i32; }
        \\unsafe trait Vow { unsafe fn asks(&self); fn free(&self) {} }
        \\struct P;
        \\unsafe impl Vow for P { unsafe fn asks(&self) {} }
        \\fn run() -> i32 { calm() }
    );
    var seen: ArrayList(u8) = .empty;
    for (r.lines) |x| {
        if (x.object.get("facts")) |list| {
            for (list.array.items) |f| {
                if (!std.mem.eql(u8, f.object.get("fact").?.string, "unsafe")) continue;
                try seen.print(a, "{s}: {s}\n", .{ x.object.get("id").?.string, f.object.get("value").?.string });
            }
        }
    }
    for ([_]S{
        "crate::raw: unsafe fn\n", "crate::Vow: unsafe trait\n", "crate::Vow::asks: unsafe fn\n",
        ": unsafe impl\n",         ": unsafe extern\n",
    }) |x|
        try testing.expect(std.mem.indexOf(u8, seen.items, x) != null);
    // The method of the impl too, and nothing for `calm`, `free`, `P` and `run`.
    try testing.expectEqual(6, std.mem.count(u8, seen.items, "\n"));
}

test "rust.world an impl whose type a macro gives has a name" {
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const r: Records = try .of(
        a,
        "trait T { fn n() -> i32; } macro_rules! all { ($($t:ty)*) => { $(impl T for $t { fn n() -> i32 { 1 } })* } } all! { i32 [u8; 2] } fn run() -> i32 { <i32 as T>::n() }",
    );
    try testing.expectEqualStrings("fn", (try r.item("crate::<impl T for i32>::n")).get("kind").?.string);
    const made = try r.item("crate::<impl T for [u8; 2]>");
    try testing.expectEqualStrings("crate::all!", made.get("made_by").?.string);
    try testing.expect(made.get("span").? == .null);
}

test "rust.world code that cfg turned off has no refs and is named as unread" {
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const r: Records = try .of(
        a,
        "#[cfg(nothing)] mod off { fn g(x: u8) { x.count(); all!(x); } } fn run() -> i32 { 1 }",
    );
    try testing.expectEqual(0, (try r.item("crate")).get("refs").?.array.items.len);
    var named = false;
    for (r.lines[r.lines.len - 1].object.get("unread").?.array.items) |x|
        named = named or
            std.mem.eql(u8, x.object.get("why").?.string, "cfg off") and
                std.mem.startsWith(u8, r.cut(x.object.get("span").?), "#[cfg(nothing)] mod off");
    try testing.expect(named);
}

test "rust.world a statement that cfg turned off is named as unread, and so are its words" {
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const r: Records = try .of(
        a,
        "struct S { #[cfg(nothing)] f: Gone } fn run() -> i32 { #[cfg(nothing)] x.count(g(1)); #[cfg(nothing)] { y.count() } 1 }",
    );
    for ([_]S{ "crate::S", "crate::run" }) |id| {
        for ((try r.item(id)).get("refs").?.array.items) |x| {
            try testing.expect(!std.mem.eql(u8, x.array.items[2].string, "unresolved"));
        }
    }
    const wanted = [_]S{ "#[cfg(nothing)] f: Gone", "#[cfg(nothing)] x.count(g(1));", "#[cfg(nothing)] { y.count() }" };
    const unread = r.lines[r.lines.len - 1].object.get("unread").?.array.items;
    try testing.expectEqual(wanted.len, unread.len);
    for (wanted, unread) |want, x| {
        try testing.expectEqualStrings("cfg off", x.object.get("why").?.string);
        try testing.expectEqualStrings(want, r.cut(x.object.get("span").?));
    }
}

test "rust.world what stands behind an impl Trait says what a call of it does" {
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const r: Records = try .of(a,
        \\#[lang="copy"] trait Copy {} #[lang="drop"] trait Drop { fn drop(&mut self); } trait Go { fn go(&self) -> i32; }
        \\struct Loud; impl Go for Loud { fn go(&self) -> i32 { unsafe { missing() } } }
        \\struct Quiet; impl Go for Quiet { fn go(&self) -> i32 { 1 } }
        \\struct Around<T>(T); impl<T: Go> Go for Around<T> { fn go(&self) -> i32 { self.0.go() } }
        \\extern "C" { fn missing() -> i32; }
        \\fn around(x: impl Go) -> impl Go { Around(x) }
        \\fn quiet() -> i32 { around(Quiet).go() }
        \\fn deep() -> i32 { around(around(Quiet)).go() }
        \\fn loud() -> i32 { around(Loud).go() }
        \\fn run() -> i32 { 1 }
    );
    try testing.expectEqualStrings("", try r.unreadBodies(a));
    for ([_]S{ "crate::quiet", "crate::deep" }) |id| {
        try testing.expect(std.mem.indexOf(u8, try r.facts(a, id), "?") == null);
    }
    try testing.expect(std.mem.indexOf(u8, try r.facts(a, "crate::loud"), "? reaches") != null);
}

test "rust.world a closure behind an impl Trait brings what it does to who calls it" {
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const r: Records = try .of(a,
        \\#[lang="copy"] trait Copy {} impl Copy for i32 {} #[lang="tuple_trait"] trait Tuple {}
        \\#[lang="fn_once"] #[rustc_paren_sugar] trait FnOnce<A: Tuple> { #[lang="fn_once_output"] type Output; extern "rust-call" fn call_once(self, a: A) -> Self::Output; }
        \\#[lang="fn_mut"] #[rustc_paren_sugar] trait FnMut<A: Tuple>: FnOnce<A> { extern "rust-call" fn call_mut(&mut self, a: A) -> Self::Output; }
        \\extern "C" { fn usleep(n: i32) -> i32; }
        \\fn still() -> impl FnMut(i32) -> i32 { |x: i32| x }
        \\fn sleeper() -> impl FnMut(i32) -> i32 { |x: i32| unsafe { usleep(x) } }
        \\fn faller() -> impl FnMut(i32) -> i32 { |x: i32| 5 / x }
        \\fn twice(mut f: impl FnMut(i32) -> i32) -> impl FnMut(i32) -> i32 { move |x: i32| { let y = f(x); f(y) } }
        \\fn neither() -> i32 { let mut f = still(); f(1) }
        \\fn sleeps() -> i32 { let mut f = sleeper(); f(1) }
        \\fn falls() -> i32 { let mut f = faller(); f(1) }
        \\fn deep() -> i32 { let mut f = twice(faller()); f(1) }
        \\fn run() -> i32 { 1 }
    );
    try testing.expectEqualStrings("", try r.unreadBodies(a));
    const Case = struct { id: S, panics: bool, blocks: bool };
    for ([_]Case{
        .{ .id = "crate::neither", .panics = false, .blocks = false },
        .{ .id = "crate::sleeps", .panics = false, .blocks = true },
        .{ .id = "crate::falls", .panics = true, .blocks = false },
        .{ .id = "crate::deep", .panics = true, .blocks = false },
    }) |x| {
        const said = try r.facts(a, x.id);
        errdefer debug.print("{s}:\n{s}", .{ x.id, said });
        try testing.expect(std.mem.indexOf(u8, said, "?") == null);
        try testing.expectEqual(x.panics, std.mem.indexOf(u8, said, "panics @") != null);
        try testing.expectEqual(x.blocks, std.mem.indexOf(u8, said, "blocks @") != null);
    }
}

test "rust.world an impl Trait that nobody can look behind leaves a call unknown" {
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const r: Records = try .of(a,
        \\#[lang="copy"] trait Copy {} #[lang="drop"] trait Drop { fn drop(&mut self); } #[lang="drop_glue"] fn drop_glue<T>(_: &mut T) {} trait Go { fn go(&self) -> i32; } trait Make { fn make(&self) -> impl Go; }
        \\struct Two<T, U>(T, U); impl<T: Go, U: Go> Go for Two<T, U> { fn go(&self) -> i32 { self.0.go() } }
        \\fn asked<M: Make>(m: &M) -> i32 { m.make().go() }
        \\fn first() -> impl Go { Two(second(), second()) }
        \\fn second() -> impl Go { Two(first(), first()) }
        \\fn circle() -> i32 { first().go() }
        \\fn broken() -> impl Go { absent() }
        \\fn lost() -> i32 { broken().go() }
        \\fn run() -> i32 { 1 }
    );
    try testing.expectEqualStrings("crate::broken body: RefusedName\n", try r.unreadBodies(a));
    for ([_]S{ "crate::asked", "crate::circle", "crate::lost" }) |id| {
        const said = try r.facts(a, id);
        errdefer debug.print("{s}:\n{s}", .{ id, said });
        for ([_]S{ "? panics", "? allocates", "? blocks", "? reaches" }) |x| {
            try testing.expect(std.mem.indexOf(u8, said, x) != null);
        }
    }
}

test "rust.world an item that cfg turned off after a macro gave it is named as unread" {
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const r: Records = try .of(a,
        \\macro_rules! some { ($($x:item)*) => { $(#[cfg(nothing)] $x)* } }
        \\macro_rules! one { ($n:ident, $t:ty, $b:block) => { #[cfg(nothing)] fn $n() -> $t { Gone.f() } #[cfg(not(nothing))] fn $n() -> i32 $b } }
        \\some! { fn lost(x: A) -> i32 { x.count() } struct T; }
        \\one!(kept, Never<u8>, { run() });
        \\fn run() -> i32 { 1 }
    );
    const unread = r.lines[r.lines.len - 1].object.get("unread").?.array.items;
    for ([_]S{ "fn lost(x: A) -> i32 { x.count() }", "struct T;" }) |want| for (unread) |x| {
        if (x.object.get("span")) |at| if (at == .array and std.mem.eql(u8, want, r.cut(at))) break;
    } else return error.NotNamed;
    var off: usize = 0;
    for (r.lines) |line| {
        if (line.object.get("refs")) |refs| {
            for (refs.array.items) |x| {
                if (std.mem.eql(u8, x.array.items[2].string, "unresolved")) {
                    try testing.expect(!std.mem.eql(u8, x.array.items[3].string, "needs types"));
                    if (std.mem.eql(u8, x.array.items[3].string, "cfg off")) off += 1;
                }
            }
        }
    }
    try testing.expectEqual(2, off);
}

test "rust.world memory that runs out ends the program, which is not what others can see of it" {
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const r: Records = try .of(a,
        \\extern "C" { fn abort() -> !; fn getpid() -> i32; }
        \\fn out() -> i32 { unsafe { abort() } }
        \\fn number() -> i32 { unsafe { getpid() } }
        \\fn both() -> i32 { out(); number() }
        \\fn run() -> i32 { 1 }
    );
    const said = try r.facts(a, "crate::both");
    try testing.expect(std.mem.indexOf(u8, said, "reaches @out: abort, crate::out") != null);
    try testing.expect(std.mem.indexOf(u8, said, "reaches @number: process, crate::number") != null);
    try testing.expect(std.mem.indexOf(u8, said, "@out: process") == null);
}

test "rust.world what only a build with checks does is not counted in callees" {
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const r: Records = try .of(a,
        \\fn add(a: i32, b: i32) -> i32 { a + b }
        \\fn run() -> i32 { add(1, 2) }
        \\fn split(a: i32, b: i32) -> i32 { a / b }
        \\fn over() -> i32 { split(1, 2) }
    );
    try testing.expectEqualStrings("panics @+: overflow of add, where checked\n", try r.facts(a, "crate::add"));
    try testing.expectEqualStrings("", try r.facts(a, "crate::run"));
    try testing.expectEqualStrings("panics @split: call, crate::split\n", try r.facts(a, "crate::over"));
}

test "rust.world in the blaze edition every build has the overflow checks, so callers count them" {
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const r = try Records.inEdition(a,
        \\fn add(a: i32, b: i32) -> i32 { a + b }
        \\fn run() -> i32 { add(a: 1, b: 2) }
        \\fn small(a: u32) -> u32 { a % 8 + 1 }
        \\fn over() -> u32 { small(2) }
    , .blaze2027);
    try testing.expectEqualStrings("panics @+: overflow of add\n", try r.facts(a, "crate::add"));
    try testing.expectEqualStrings("panics @add: call, crate::add\n", try r.facts(a, "crate::run"));
    try testing.expectEqualStrings("", try r.facts(a, "crate::small"));
    try testing.expectEqualStrings("", try r.facts(a, "crate::over"));
}

test "rust.world associated types have refs, and the end of a type parameter is unknown" {
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const r: Records = try .of(a,
        \\trait Has { type Item; }
        \\fn one<T: Has>(x: &T::Item) -> &T::Item { x }
        \\fn two<T: Has<Item = i32>>(x: T) {}
        \\trait Made { fn make() -> i32; }
        \\trait Deep { type Item: Made; }
        \\fn three<T: Deep>() -> i32 { T::Item::make() + <T as Deep>::Item::make() }
        \\fn run() -> i32 { 1 }
    );
    {
        const refs = (try r.item("crate::three")).get("refs").?.array.items;
        var n: usize = 0;
        for (refs) |x| {
            try testing.expect(!std.mem.eql(u8, x.array.items[2].string, "unresolved"));
            n += @intFromBool(std.mem.eql(u8, x.array.items[2].string, "crate::Deep::Item"));
        }
        try testing.expectEqual(2, n);
    }
    for ([_]S{ "crate::one", "crate::two" }, [_]usize{ 2, 1 }) |id, times| {
        var n: usize = 0;
        for ((try r.item(id)).get("refs").?.array.items) |x| {
            n += @intFromBool(std.mem.eql(u8, x.array.items[2].string, "crate::Has::Item"));
        }
        try testing.expectEqual(times, n);
    }
    try testing.expect(std.mem.indexOf(u8, try r.facts(a, "crate::two"), "? panics @}: call, the end of T") != null);
}

test "rust.world the checked bodies: one line each, with the types that they name" {
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var s = try @import("../session.zig").Session.init(a, &.{});
    var out: rust.mono.Product = .{};
    const c = try rust.compile.add(
        &s,
        header ++
            "#[lang = \"copy\"] trait Copy {} #[lang = \"drop\"] trait Drop { fn drop(&mut self); } mod m { pub enum E { A = 3, B } } fn big(e: m::E) -> u128 { 340282366920938463463374607431768211455 } fn kept() -> &'static i32 { &7 } fn run() -> i32 { 1 }",
        &out,
        .rust2024,
        &.{},
    );
    var db = try s.queries(1);
    var to: Io.Writer.Allocating = .init(a);
    try @import("../world/graphs.zig").Graphs.write(a, c, &db, null, &to.writer);
    var body = false;
    var data = false;
    var kept = false;
    var it = std.mem.tokenizeScalar(u8, to.written(), '\n');
    while (it.next()) |line| {
        const x = (try json.parseFromSliceLeaky(json.Value, a, line, .{})).object;
        if (x.get("body")) |id| {
            if (std.mem.eql(u8, id.string, "crate::big")) {
                body = true;
                try testing.expect(x.get("graph").?.object.get("blocks").?.array.items.len != 0);
                try testing.expect(std.mem.indexOf(u8, line, "\"340282366920938463463374607431768211455\"") != null);
            }
        }
        if (x.get("body")) |id| {
            if (std.mem.eql(u8, id.string, "crate::kept")) {
                const promoted = x.get("graph").?.object.get("promoted").?.array.items;
                try testing.expectEqual(1, promoted.len);
                try testing.expectEqual(0, promoted[0].object.get("promoted").?.array.items.len);
                kept = true;
            }
        }
        if (x.get("data")) |id| {
            if (std.mem.eql(u8, id.string, "crate::m::E")) {
                data = true;
                const variants = x.get("variants").?.array.items;
                try testing.expectEqualStrings("3", variants[0].object.get("value").?.string);
                try testing.expectEqualStrings("4", variants[1].object.get("value").?.string);
            }
        }
    }
    try testing.expect(body and data and kept);
}

test "rust.world the checked bodies say which trait an impl is for, where two have one name" {
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var s = try @import("../session.zig").Session.init(a, &.{});
    var out: rust.mono.Product = .{};
    const c = try rust.compile.add(
        &s,
        header ++
            "mod a { pub trait T { fn f(&self) -> i32; } } mod b { pub trait T<X> { fn f(&self) -> X; } } struct P; impl a::T for P { fn f(&self) -> i32 { 1 } } mod other { use crate::b::T; impl T<i32> for crate::P { fn f(&self) -> i32 { 2 } } } impl P { fn g(&self) -> i32 { a::T::f(self) + b::T::f(self) } } fn run() -> i32 { P.g() }",
        &out,
        .rust2024,
        &.{},
    );
    var db = try s.queries(1);
    var to: Io.Writer.Allocating = .init(a);
    try @import("../world/graphs.zig").Graphs.write(a, c, &db, null, &to.writer);
    const wanted = [_]S{
        \\{"impl":"crate::<impl a::T for P>","trait":"crate::a::T","args":[{"adt":"crate::P","args":[]}],"for":{"adt":"crate::P","args":[]},"generics":[]}
        ,
        \\{"impl":"crate::other::<impl T<i32> for crate::P>","trait":"crate::b::T","args":[{"adt":"crate::P","args":[]},"i32"],"for":{"adt":"crate::P","args":[]},"generics":[]}
        ,
        \\{"impl":"crate::<impl P>","trait":null,"for":{"adt":"crate::P","args":[]},"generics":[]}
        ,
    };
    for (wanted) |line| try testing.expectEqual(1, std.mem.count(u8, to.written(), line));
    try testing.expectEqual(wanted.len, std.mem.count(u8, to.written(), "{\"impl\":"));
}

test "rust.world global assembly is one call" {
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const r: Records = try .of(
        a,
        "#[rustc_builtin_macro] macro_rules! global_asm { () => {} } global_asm!(\"nop\"); fn run() -> i32 { 1 }",
    );
    var n: usize = 0;
    for (r.lines) |x| {
        if (x.object.get("kind")) |kind| {
            if (std.mem.eql(u8, kind.string, "call")) {
                n += 1;
                try testing.expectEqualStrings("global_asm!(\"nop\");", r.cut(x.object.get("span").?));
            }
        }
    }
    try testing.expectEqual(1, n);
}

test "rust.world what is behind a question for checks is in no other build" {
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const r: Records = try .of(a,
        \\#[rustc_intrinsic] const fn ub_checks() -> bool;
        \\fn other() -> bool { true }
        \\fn library() -> bool { ub_checks() }
        \\fn language() -> bool { other() && ub_checks() }
        \\fn split(a: i32, b: i32) -> i32 { a / b }
        \\fn one() { if library() { split(1, 2); } }
        \\fn two() { if language() { split(1, 2); } }
        \\fn three() { if other() { split(1, 2); } }
        \\const SIX: i32 = 6;
        \\fn run(x: i32) -> i32 { one(); two(); three(); x / 2 % SIX }
    );
    try testing.expectEqualStrings("panics @three: call, crate::three\n", try r.facts(a, "crate::run"));
}

test "rust.world an assertion is left out only when constants decide it" {
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const r: Records = try .of(a,
        \\const LESS: i32 = -1; const NONE: i32 = 0; const TWO: usize = 2; const LEAST: i32 = -2147483648;
        \\fn least() -> i32 { LEAST / LESS }
        \\fn copied(x: usize) -> usize { let mut d = x; let e = d; d = 5; 9 / e }
        \\fn less(x: i32) -> i32 { x / LESS }
        \\fn none(x: i32) -> i32 { x / NONE }
        \\fn other(x: i32) -> i32 { let mut y = 7; let p = &mut y; *p = 0; x / y }
        \\fn far(x: i32) -> i32 { x << 32 }
        \\fn near(x: i32) -> i32 { x << 31 }
        \\fn inside(x: [u8; 4]) -> u8 { x[TWO] }
        \\fn outside(x: [u8; 2]) -> u8 { x[TWO] }
        \\fn run() -> i32 { 1 }
    );
    for ([_][2]S{
        .{ "crate::less", "panics @/: overflow of div, where checked\n" },
        .{ "crate::least", "panics @/: overflow of div, where checked\n" },
        .{ "crate::copied", "type @d: usize\ntype @e: usize\npanics @/: division by zero\n" },
        .{ "crate::none", "panics @/: division by zero\n" },
        .{ "crate::far", "panics @<<: overflow of shl, where checked\n" },
        .{ "crate::near", "" },
        .{ "crate::inside", "" },
        .{ "crate::outside", "panics @x: index out of bounds\n" },
    }) |x| try testing.expectEqualStrings(x[1], try r.facts(a, x[0]));
    try testing.expect(std.mem.indexOf(u8, try r.facts(a, "crate::other"), "division by zero") != null);
}

test "rust.world an impl is named by its trait, whatever word the source has for it" {
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const r: Records = try .of(
        a,
        "mod m { pub trait Clone<X> {} pub trait Plain {} } use m::Clone as __Trait; use m::Plain as __P; struct V; struct r#type; impl __Trait<i32> for r#V {} impl __P for r#type {} fn run() -> i32 { 1 }",
    );
    _ = try r.item("crate::<impl Clone<i32> for V>");
    _ = try r.item("crate::<impl Plain for r#type>");
}

test "rust.world a wrong name in a crate hides none of its impls" {
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const r: Records = try .of(a,
        \\struct P(i32);
        \\impl P { fn get(&self) -> i32 { self.0 } }
        \\fn wrong() -> i32 { nowhere() }
        \\fn run(p: &P) -> i32 { let x = p.get(); x }
    );
    try testing.expectEqualStrings("lifetime @&: its own\ntype @x: i32\n", try r.facts(a, "crate::run"));
}

test "rust.world a function that the harness runs says so" {
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const r: Records = try .of(
        a,
        "#[rustc_builtin_macro(test)] macro test($t:item) {} mod m { macro_rules! two { ($n:ident) => { #[crate::test] fn $n() {} } } two!(one); #[crate::test] #[ignore = \"slow\"] fn off() {} fn no() {} }",
    );
    for ([_][2]S{ .{ "crate::m::one", "" }, .{ "crate::m::off", "ignore" } }) |case| {
        const said = for ((try r.item(case[0])).get("facts").?.array.items) |x| {
            if (std.mem.eql(u8, x.object.get("fact").?.string, "test")) break x.object.get("value").?.string;
        } else return error.NoTest;
        try testing.expectEqualStrings(case[1], said);
    }
    for ((try r.item("crate::m::no")).get("facts").?.array.items) |x| {
        try testing.expect(!std.mem.eql(u8, x.object.get("fact").?.string, "test"));
    }
}

// What its calls made says what the words of a macro mean. Where two calls disagree, nothing does.
test "rust.world a word in the body of a macro means what its calls say" {
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const r: Records = try .of(
        a,
        "struct A; struct B; struct Q; impl Q { fn get(&self) -> i32 { 1 } } mod x { pub struct P; } mod y { pub struct P; } macro_rules! make { ($n:ident, $m:ident) => { fn $n(q: $crate::Q, a: A, p: $m::P) -> i32 { q.get() } } } make!(f, x); make!(g, y); macro_rules! idle { () => { B } } macro_rules! apart { ($n:ident) => { mod $n { pub struct C; pub fn h(_: C) {} } } } apart!(v); apart!(w);",
    );
    try testing.expectEqualStrings(
        "make=crate::make Q=crate::Q A=crate::A P=? get=crate::<impl Q>::get",
        try r.refs(a, "crate::make"),
    );
    try testing.expectEqualStrings("idle=crate::idle", try r.refs(a, "crate::idle"));
    try testing.expectEqualStrings("apart=crate::apart C=? h=? C=?", try r.refs(a, "crate::apart"));
}

test "rust.world an edit makes again what reads it, and nothing else" {
    const t = testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const src = header ++
        \\struct P(i32);
        \\fn low(a: i32) -> i32 { a }
        \\fn mid(a: i32) -> i32 { low(a) }
        \\fn top(a: i32) -> i32 { mid(a) }
        \\fn other(a: i32) -> i32 { let b = a; b }
        \\fn user(p: &P) -> i32 { p.0 }
        \\macro_rules! make { ($n:ident) => { fn $n(a: i32) -> i32 { low(a) } } }
        \\make!(one);
        \\
    ;
    const first: Run = try .of(a, src, &.{});
    try t.expectEqualStrings((try Run.of(a, src, null)).text, first.text);
    for ([_]struct { S, S, [3]usize }{
        .{ "fn user", "fn user", .{ 0, 0, 0 } },
        .{ "fn user", "// said\nfn user", .{ 0, 0, 0 } },
        .{ "let b = a; b", "let b = 1; b", .{ 1, 1, 0 } },
        // Who calls it hears that it can panic, and none of them is read again.
        .{ "{ a }", "{ a / a }", .{ 1, 1, 1 } },
        .{ "struct P(i32)", "struct P(i32, i32)", .{ 1, 1, 0 } },
        .{ "make!(one)", "make!(two)", .{ 1, 1, 0 } },
        // Every answer is keyed by the names that are wrong.
        .{ "fn other", "nothing!{} fn other", .{ 9, 6, 2 } },
    }) |case| {
        errdefer debug.print("{s} -> {s}\n", .{ case[0], case[1] });
        const now = try std.mem.replaceOwned(u8, a, src, case[0], case[1]);
        const again: Run = try .of(a, now, first.left);
        try t.expectEqualStrings((try Run.of(a, now, null)).text, again.text);
        try t.expectEqual(case[2], again.made);
        try t.expectEqualStrings(first.text, (try Run.of(a, src, again.left)).text);
    }
    // A body that is at fault itself is read again each time, and no other one.
    const wrong = try std.mem.concat(a, u8, &.{ src, "nothing!{}\nfn lost() -> Absent { loop {} }\n" });
    const before: Run = try .of(a, wrong, &.{});
    try t.expectEqual([3]usize{ 0, 1, 0 }, (try Run.of(a, wrong, before.left)).made);
    const now = try std.mem.replaceOwned(u8, a, wrong, "let b = a; b", "let b = 1; b");
    const again: Run = try .of(a, now, before.left);
    try t.expectEqualStrings((try Run.of(a, now, null)).text, again.text);
    try t.expectEqual([3]usize{ 1, 2, 0 }, again.made);
    // What a type owes is an answer like any other.
    const owing = try std.mem.concat(
        a,
        u8,
        &.{
            src,
            "#[blaze::linear] struct Owed(i32);\nfn end(o: Owed) -> i32 { let Owed(n) = o; n }\nfn pass(o: Owed) -> i32 { end(o) }\n",
        },
    );
    const due: Run = try .of(a, owing, &.{});
    try t.expectEqual([3]usize{ 0, 0, 0 }, (try Run.of(a, owing, due.left)).made);
    try t.expectEqual(
        [3]usize{ 1, 1, 0 },
        (try Run.of(a, try std.mem.replaceOwned(u8, a, owing, "let b = a; b", "let b = 1; b"), due.left)).made,
    );
}

test "rust.world after any edits the records are those of a run from nothing" {
    const t = testing;
    const trial = try edits.EditRun.init();
    errdefer debug.print("BLAZE_EDIT_FUEL={d} BLAZE_SEED={d}\n", .{ trial.count, trial.seed });
    var prng: std.Random.DefaultPrng = .init(trial.seed);
    const random = prng.random();
    const order = std.simd.iota(u8, edits.pieces.len);
    var state: edits.State = .{ .order = order };
    var held: heap.ArenaAllocator = .init(t.allocator);
    defer held.deinit();
    var before: []align(16) const u8 = &.{};
    var undo = state;
    var made: [3]usize = @splat(0);
    var all: [3]usize = @splat(0);
    var n: usize = 0;
    while (n < trial.count) : (n += 1) {
        var arena: heap.ArenaAllocator = .init(t.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        if (n % 40 == 39) state = .{ .order = order };
        const last = state;
        if (n % 7 == 6) {
            state = undo;
        } else {
            undo = state;
            _ = state.edit(random);
        }
        const source = try state.source(a);
        errdefer debug.print("edit {d} of\n{s}\nto\n{s}\n", .{ n, last.source(a) catch "", source });
        const whole: Run = try .of(a, source, null);
        const again: Run = try .of(a, source, before);
        try t.expectEqualStrings(whole.text, again.text);
        const fresh: Run = if (trial.verbose) try .of(a, source, &.{}) else again;
        for (&made, &all, again.made, fresh.made) |*x, *y, m, f| {
            x.* += m;
            y.* += f;
        }
        _ = held.reset(.retain_capacity);
        const to = try held.allocator().alignedAlloc(u8, .@"16", again.left.len);
        @memcpy(to, again.left);
        before = to;
    }
    if (trial.verbose) {
        debug.print("{d} edits: of {d} heads, {d} bodies and {d} functions, {d}, {d} and {d} were read again\n", .{
            n,
            all[0],
            all[1],
            all[2],
            made[0],
            made[1],
            made[2],
        });
    }
}

test "rust.world hidden holder and shared result lifetime facts" {
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const r = try Records.inEdition(a,
        \\type Parser(text: &str)
        \\fn both(a: str, b: str) -> &str { &a }
        \\fn word(p: Parser) -> &str from p.text { p.text }
    , .blaze2027);
    const parser = try r.facts(a, "crate::Parser");
    try testing.expect(std.mem.indexOf(u8, parser, "hidden lifetime parameter") != null);
    try testing.expect(std.mem.indexOf(u8, parser, "lifetime @&: of the hidden lifetime parameter") != null);
    const both = try r.facts(a, "crate::both");
    try testing.expectEqual(2, std.mem.count(u8, both, "shared with the result"));
    try testing.expect(std.mem.indexOf(u8, both, "lifetime @&: of a, b") != null);
    try testing.expect(std.mem.indexOf(u8, try r.facts(a, "crate::word"), "lifetime @&: of p.text") != null);
    for ([_]rust.ids.Edition{ .rust2024, .blaze }) |edition| {
        const old = try Records.inEdition(a, "struct X; fn take(a:X){}", edition);
        try testing.expectEqualStrings("", try old.facts(a, "crate::take"));
    }
}

test "rust.world reached bodies distinguish two versions of the same crate" {
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var s = try @import("../session.zig").Session.init(a, &.{});
    var out: rust.mono.Product = .{};
    const one = try rust.compile.add(&s, beside ++ " pub fn same() -> i32 { 11 }", &out, .rust2024, &.{});
    const two = try rust.compile.add(&s, beside ++ " pub fn same() -> i32 { 22 }", &out, .rust2024, &.{});
    const c = try rust.compile.add(
        &s,
        header ++ "fn same() -> i32 { two::same() } fn run() -> i32 { one::same() }",
        &out,
        .rust2024,
        &.{ .{ .name = "one", .crate = one }, .{ .name = "two", .crate = two } },
    );
    var db = try s.queries(1);
    var to: Io.Writer.Allocating = .init(a);
    var errors: Io.Writer.Allocating = .init(a);
    try @import("../world/graphs.zig").Graphs.write(a, c, &db, &errors.writer, &to.writer);
    try testing.expectEqualStrings("", errors.written());
    for ([_]S{ "crate::same", "crate::run", "entry::same", "entry#2::same" }, [_]S{
        "\"fn\":\"entry#2::same\"",
        "\"fn\":\"entry::same\"",
        "\"int\":\"11\"",
        "\"int\":\"22\"",
    }) |name, expected| {
        const prefix = try std.fmt.allocPrint(a, "{{\"body\":\"{s}\"", .{name});
        try testing.expectEqual(1, std.mem.count(u8, to.written(), prefix));
        const rest = to.written()[std.mem.indexOf(u8, to.written(), prefix).?..];
        const line = rest[0..std.mem.findScalar(u8, rest, '\n').?];
        errdefer debug.print("{s}\n", .{line});
        try testing.expect(std.mem.indexOf(u8, line, expected) != null);
    }
}

// For each copied package in BLAZE_WORLD_SAMPLE, save blaze world DIR >DIR/world.jsonl.
// Count source spellings once, including macro input and inactive code in loaded files.
// A missing receiver type alone cannot distinguish bounds, projections or closures.
// Attribute those only when recorded, never from a variable's spelling.
const Cause = enum {
    resolved,
    bound,
    closure,
    macro,
    associated,
    deref,
    impl_trait,
    cfg,
    unread,
    other,

    fn reason(s: S) Cause {
        if (std.mem.eql(u8, s, "macro tokens") or std.mem.eql(u8, s, "several meanings")) return .macro;
        if (std.mem.eql(u8, s, "cfg off")) return .cfg;
        return .other;
    }

    // Body-level attribution: one failure can block every projection in a body.
    fn blocked(why: S) Cause {
        if (std.mem.eql(u8, why, "AmbiguousCallBound")) return .bound;
        if (std.mem.eql(u8, why, "UnnormalizedClosureExpectation")) return .closure;
        if (std.mem.eql(u8, why, "MissingProjectionParent")) return .associated;
        if (std.mem.eql(u8, why, "AmbiguousDerefTarget") or std.mem.eql(u8, why, "endless_deref")) return .deref;
        if (std.mem.eql(u8, why, "OpaqueReturnDepth")) return .impl_trait;
        return .unread;
    }
};

test "rust.world sample dot accesses" {
    if (@import("builtin").os.tag == .windows) return error.SkipZigTest;
    const path = testing.environ.getPosix("BLAZE_WORLD_SAMPLE") orelse return error.SkipZigTest;
    const io = testing.io;
    const root = try Io.Dir.cwd().openDir(io, path, .{ .iterate = true });
    defer root.close(io);
    var it = root.iterate();
    var counts: [std.enums.values(Cause).len][2]usize = @splat(.{ 0, 0 });
    var crates: usize = 0;
    var labels: [2]usize = @splat(0);
    var missing: usize = 0;
    while (try it.next(io)) |entry| {
        if (entry.kind != .directory) continue;
        var arena = heap.ArenaAllocator.init(testing.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        const dir = try root.openDir(io, entry.name, .{});
        defer dir.close(io);
        const data = try dir.readFileAlloc(io, "world.jsonl", a, .limited(128 << 20));
        var lines = std.mem.tokenizeScalar(u8, data, '\n');
        var rows: ArrayList(json.Value) = .empty;
        while (lines.next()) |line| try rows.append(a, try json.parseFromSliceLeaky(json.Value, a, line, .{}));
        const header_row = rows.items[0].object;
        const unread = rows.items[rows.items.len - 1].object.get("unread").?.array.items;
        var blocked: std.StringHashMapUnmanaged(Cause) = .empty;
        for (unread) |u| {
            const why = u.object.get("why").?.string;
            if (std.mem.startsWith(u8, why, "body: ")) {
                try blocked.put(a, u.object.get("id").?.string, Cause.blocked(why[6..]));
            }
        }
        const symbols = try a.create(rust.names.Symbols);
        try symbols.init(a);
        defer symbols.deinit();
        for (header_row.get("files").?.array.items) |file| {
            const name = file.object.get("path").?.string;
            const src = try dir.readFileAlloc(io, name, a, .limited(16 << 20));
            const tokens = try @import("../syntax/source.zig").lex(
                a,
                symbols,
                src,
                .fromString(header_row.get("edition").?.string),
            );
            const marks = try a.alloc(Cause, src.len);
            @memset(marks, .other);
            const Label = struct { checked: bool = false, refs: u16 = 0, end: u32 = 0, short: bool = false };
            const sites = try a.alloc(Label, src.len);
            @memset(sites, .{});
            for (rows.items[1 .. rows.items.len - 1]) |row| {
                const f = row.object.get("file").?;
                if (f == .null or !std.mem.eql(u8, f.string, name)) continue;
                if (std.mem.eql(u8, row.object.get("kind").?.string, "fn")) {
                    const span = row.object.get("span").?.array.items;
                    const checked = !blocked.contains(row.object.get("id").?.string);
                    for (sites[@intCast(span[0].integer)..@intCast(span[1].integer)]) |*site| site.checked = checked;
                }
                if (blocked.get(row.object.get("id").?.string)) |cause| {
                    const span = row.object.get("span").?.array.items;
                    @memset(marks[@intCast(span[0].integer)..@intCast(span[1].integer)], cause);
                }
                for (row.object.get("refs").?.array.items) |ref| {
                    const x = ref.array.items;
                    const mark = &marks[@intCast(x[0].integer)];
                    if (std.mem.indexOf(u8, x[2].string, "::<field ") != null) {
                        const site = &sites[@intCast(x[0].integer)];
                        site.refs +|= 1;
                        site.end = @intCast(x[1].integer);
                        site.short = x.len == 4 and std.mem.eql(u8, x[3].string, "shorthand");
                    }
                    if (!std.mem.eql(u8, x[2].string, "unresolved")) {
                        mark.* = .resolved;
                    } else if (mark.* == .other) {
                        mark.* = Cause.reason(x[3].string);
                    }
                }
            }
            for (unread) |u| {
                const f = u.object.get("file") orelse continue;
                if (!std.mem.eql(u8, f.string, name) or Cause.reason(u.object.get("why").?.string) != .cfg) continue;
                const span = u.object.get("span").?.array.items;
                @memset(marks[@intCast(span[0].integer)..@intCast(span[1].integer)], .cfg);
            }
            const tree = (try rust.syntax.parseFull(a, &tokens)).tree;
            const parsed = try a.alloc(bool, tokens.tags.len);
            @memset(parsed, false);
            for (0..tree.len()) |i| switch (tree.get(@fromBackingInt(@as(u32, @intCast(i))))) {
                inline .expr_method, .expr_field => |x| parsed[@backingInt(x.name)] = true,
                inline .expr_struct_field, .pat_field => |x, tag| {
                    const token = @backingInt(x.name);
                    const start = tokens.starts.?.at(token);
                    const site = sites[start];
                    if (!site.checked or marks[start] == .cfg) continue;
                    const size = symbols.get(tokens.text.at(token)).len + @as(
                        usize,
                        if (tokens.tags[token] == .raw_ident) 2 else 0,
                    );
                    if (site.refs != 1 or site.end != start + size or site.short != (x.shorthand == .yes)) {
                        debug.print("{s}/{s} byte {d} {t} {d} field refs ({t})\n", .{
                            entry.name,
                            name,
                            start,
                            tag,
                            site.refs,
                            marks[start],
                        });
                        missing += 1;
                    } else labels[@intFromBool(tag == .pat_field)] += 1;
                },
                else => {},
            };
            for (tokens.tags, 0..) |tag, i| {
                if (i == 0 or tokens.tags[i - 1] != .dot or (tag != .ident and tag != .raw_ident and tag != .int_lit)) {
                    continue;
                }
                const cause = marks[tokens.starts.?.at(@intCast(i))];
                const method = tokens.tags[i + 1] == .l_paren or tokens.tags[i + 1] == .colon_colon;
                counts[
                    @backingInt(if (!parsed[i] and cause == .other)
                        Cause.macro
                    else
                        cause)
                ][@intFromBool(!method)] += 1;
            }
        }
        crates += 1;
    }
    debug.print("{d} crates: methods fields\n", .{crates});
    for (std.enums.values(Cause), counts) |cause, pair| debug.print("{t} {d} {d}\n", .{ cause, pair[0], pair[1] });
    debug.print("checked functions: {d} literal labels, {d} pattern labels, {d} mismatches\n", .{
        labels[0],
        labels[1],
        missing,
    });
    try testing.expectEqual(0, missing);
    try testing.expect(crates >= 12);
}

test "rust.world checked fields and trait methods ignore same-name decoys" {
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const r = try Records.of(a,
        \\struct A { value: i32 }
        \\struct B { value: i32 }
        \\impl B { fn read(&self) -> i32 { self.value } }
        \\trait Read { fn read(&self) -> i32; }
        \\fn bound<T: Read>(x: &T) -> i32 { x.read() }
        \\fn opaque(x: &impl Read) -> i32 { x.read() }
        \\trait Has { type Output: Read; }
        \\fn projection<T: Has>(x: &T::Output) -> i32 { x.read() }
        \\fn chain(x: &&A) -> i32 { x.value }
        \\fn closure() { let _f = |x: &A| x.value; }
        \\macro_rules! access { ($x:expr) => { $x.value } }
        \\fn expanded(x: &A) -> i32 { access!(x) }
    );
    for ([_]S{ "crate::bound", "crate::opaque", "crate::projection" }) |owner| {
        var found = false;
        for ((try r.item(owner)).get("refs").?.array.items) |ref| {
            const row = ref.array.items;
            if (!std.mem.eql(u8, r.cut(ref), "read")) continue;
            try testing.expectEqualStrings("crate::Read::read", row[2].string);
            // A fourth element is only ever the reason that there is no target.
            try testing.expectEqual(3, row.len);
            found = true;
        }
        try testing.expect(found);
    }
    for ([_]S{ "crate::A", "crate::chain", "crate::closure", "crate::access" }) |owner| {
        const refs = try r.refs(a, owner);
        try testing.expect(std.mem.indexOf(u8, refs, "value=crate::A::<field value>") != null);
    }
}

test "rust.world numbered projections distinguish tuple structs from tuples" {
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const r = try Records.of(a,
        \\struct Pair(i32, i32);
        \\struct Decoy(i32, i32);
        \\fn named(p: &Pair) -> i32 { p.1 }
        \\fn plain(p: &(i32, i32)) -> i32 { p.1 }
    );
    try testing.expect(std.mem.endsWith(u8, try r.refs(a, "crate::named"), "1=crate::Pair::<field 1>"));
    const refs = (try r.item("crate::plain")).get("refs").?.array.items;
    const last = refs[refs.len - 1].array.items;
    try testing.expectEqualStrings("unresolved", last[2].string);
    try testing.expectEqualStrings("tuple element has no declaration", last[3].string);
}

/// Include the spelling so a shifted span fails even if the target is right.
fn fieldRefs(r: Records, a: Allocator, owner: S, want: S) !void {
    var got: ArrayList(u8) = .empty;
    for ((try r.item(owner)).get("refs").?.array.items) |ref| {
        const row = ref.array.items;
        const id = row[2].string;
        const end = std.mem.indexOf(u8, id, "::<field ") orelse continue;
        if (got.items.len != 0) try got.append(a, ' ');
        try got.print(a, "{s}={s}.{s}", .{
            r.cut(ref),                              id["crate::".len..end],
            id[end + "::<field ".len .. id.len - 1],
        });
        if (row.len == 4) {
            try testing.expectEqualStrings("shorthand", row[3].string);
            try got.append(a, '*');
        } else try testing.expectEqual(3, row.len);
    }
    try testing.expectEqualStrings(want, got.items);
}

test "rust.world record labels follow checked constructors" {
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const r = try Records.of(a,
        \\struct P<T> { x: T, y: i32 }
        \\type A = P<i32>;
        \\struct Other { x: A }
        \\impl Other { fn make(x: A) -> Self { let Self { x } = Self { x }; Self { x } } }
        \\fn update(p: A) -> A { A { x: 1, ..p } }
        \\fn generic<T>(P { x, .. }: P<T>) -> T { x }
        \\fn nested(mut o: Other) { let Other { x: P { ref mut x, y: _ } } = o; }
        \\fn closure() { let f = |A { y, x }: A| P { y, x }; }
        \\enum E { One { x: i32 }, Two { x: i32 } }
        \\fn pick(e: E) -> E { match e { E::One { x } => E::Two { x }, E::Two { x: v } => E::One { x: v } } }
        \\fn branch(mut p: A) { if let A { ref mut x, y: 0 } = p {} }
        \\union U { x: i32, y: u32 }
        \\unsafe fn union_field(x: i32) { let U { x } = U { x }; }
        \\struct Pair(i32, i32);
        \\fn pair(Pair { 0: a, .. }: Pair) -> Pair { Pair { 1: a, 0: 2 } }
        \\struct Raw { r#type: i32 }
        \\fn raw(Raw { r#type }: Raw) -> Raw { Raw { r#type } }
        \\fn assign(p: A) -> i32 { let x; P { x, .. } = p; x }
        \\fn active(x: i32) -> A { P { #[cfg(no)] absent: 0, y: 1, x } }
    );
    try fieldRefs(r, a, "crate::<impl Other>::make", "x=Other.x* x=Other.x* x=Other.x*");
    try fieldRefs(r, a, "crate::update", "x=P.x");
    try fieldRefs(r, a, "crate::generic", "x=P.x*");
    try fieldRefs(r, a, "crate::nested", "x=Other.x x=P.x* y=P.y");
    try fieldRefs(r, a, "crate::closure", "y=P.y* x=P.x* y=P.y* x=P.x*");
    try fieldRefs(r, a, "crate::E", "x=E::One.x x=E::Two.x");
    try fieldRefs(r, a, "crate::pick", "x=E::One.x* x=E::Two.x* x=E::Two.x x=E::One.x");
    try fieldRefs(r, a, "crate::branch", "x=P.x* y=P.y");
    try fieldRefs(r, a, "crate::union_field", "x=U.x* x=U.x*");
    try fieldRefs(r, a, "crate::pair", "0=Pair.0 1=Pair.1 0=Pair.0");
    try fieldRefs(r, a, "crate::Raw", "r#type=Raw.type");
    try fieldRefs(r, a, "crate::raw", "r#type=Raw.type* r#type=Raw.type*");
    try fieldRefs(r, a, "crate::assign", "x=P.x*");
    try fieldRefs(r, a, "crate::active", "y=P.y x=P.x*");
}

test "rust.world record labels from associated types and macros" {
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const r = try Records.of(a,
        \\struct P { x: i32 }
        \\trait Has { type Out; fn new() -> Self::Out; }
        \\impl Has for P { type Out = P; fn new() -> Self::Out { let Self::Out { x } = Self::Out { x: 1 }; Self::Out { x } } }
        \\type Projected = <P as Has>::Out;
        \\fn unpack(Projected { x }: Projected) -> i32 { x }
        \\macro_rules! matches { ($e:expr, $p:pat) => { match $e { $p => true, _ => false } } }
        \\fn test(p: P) -> bool { matches!(p, P { x: 0 }) }
        \\macro_rules! make { ($v:expr) => { P { x: $v } } }
        \\fn made() -> P { make!(1) }
        \\macro_rules! pass { ($label:ident) => { P { $label: 1 } } }
        \\fn passed() -> P { pass!(r#x) }
        \\macro_rules! both { ($s:ident) => { $s { x: 0 } } }
        \\struct Q { x: i32 }
        \\fn conflict() { let a = both!(P); let b = both!(Q); }
    );
    try fieldRefs(r, a, "crate::<impl Has for P>::new", "x=P.x* x=P.x x=P.x*");
    try fieldRefs(r, a, "crate::unpack", "x=P.x*");
    try fieldRefs(r, a, "crate::test", "x=P.x");
    try fieldRefs(r, a, "crate::make", "x=P.x");
    try fieldRefs(r, a, "crate::made", "");
    try fieldRefs(r, a, "crate::passed", "r#x=P.x");
    try fieldRefs(r, a, "crate::pass", "");
    try fieldRefs(r, a, "crate::both", "");
    try testing.expect(std.mem.indexOf(u8, try r.refs(a, "crate::both"), "x=?") != null);
}

test "rust.world record labels need a checked body" {
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const r = try Records.of(a,
        \\struct P { x: i32 }
        \\fn wrong() -> P { P { x: false } }
        \\fn absent(p: P) { let P { unknown } = p; }
        \\fn broken(p: Missing) -> i32 { p.x }
    );
    for ([_]S{ "crate::wrong", "crate::absent", "crate::broken" }) |owner| {
        for ((try r.item(owner)).get("refs").?.array.items) |ref| {
            try testing.expect(!std.mem.eql(u8, r.cut(ref), "x"));
            try testing.expect(!std.mem.eql(u8, r.cut(ref), "unknown"));
        }
    }
}

test "rust.world record labels survive reuse and field reordering" {
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const src = header ++
        \\enum E { A { x: i32, y: i32 } }
        \\fn f(E::A { x, y }: E) -> E { E::A { y, x } }
    ;
    const first = try Run.of(a, src, &.{});
    try testing.expectEqual(4, std.mem.count(u8, first.text, "\"shorthand\""));
    try testing.expectEqualStrings(first.text, (try Run.of(a, src, first.left)).text);
    const moved = try std.mem.replaceOwned(u8, a, src, "x: i32, y: i32", "y: i32, x: i32");
    try testing.expectEqualStrings((try Run.of(a, moved, null)).text, (try Run.of(a, moved, first.left)).text);
}

threadlocal var leaf_text: S = "";
threadlocal var bridge_text: S = "";

const Live = struct {
    front: rustSession,
    source: S = "",
    key: rust.session.Key = @splat(0),
};

const Project = struct {
    const Change = enum {
        body,
        signature,
        implementation,
        visibility,
        attribute,
        feature,
        target,
        rename,
        comment,
        move,
        extra,
        effect,
        dependency,
        expansion,
        undo,
        forbid,
    };
    const Part = enum { generic, errors, record, unrelated, macros };
    flags: std.EnumSet(Change) = .{},
    parts: std.EnumSet(Part) = .full,

    fn unit(name: S, file: S) rust.package.Unit {
        return .{
            .package = .{ .name = name, .version = "1.0.0" },
            .target = .{ .kind = .lib, .name = name, .path = file },
            .crate_name = name,
            .root = file,
            .edition = .rust2024,
            .features = &.{},
            .cfgs = &.{},
            .env = &.{},
            .run_env = &.{},
            .dependencies = &.{},
            .build_script = null,
            .host = false,
            .harness = false,
        };
    }

    fn run(p: Project, a: Allocator, before: ?[]align(16) const u8, live: ?*Live) !Run {
        const f = p.flags;
        const generic = p.parts.contains(.generic);
        const extra = if (p.parts.contains(.unrelated) and f.contains(.extra)) "pub fn spare() {}" else "";
        leaf_text = try std.mem.concat(a, u8, &.{
            header,
            "#[lang=\"copy\"] pub trait Copy {} #[lang=\"drop\"] pub trait Drop { fn drop(&mut self); }",
            "#[allow(overflowing_literals)] fn small()->u8 { 256 }",
            if (f.contains(.move)) extra else "",
            if (f.contains(.comment)) "// changed\n" else "",
            if (p.parts.contains(.macros))
                "#[rustc_builtin_macro] macro_rules! stringify {()=>{}} fn label()->&'static str { "
            else
                "",
            if (p.parts.contains(.macros))
                (if (f.contains(.expansion)) "stringify!(changed) }" else "stringify!(original) }")
            else
                "",
            "#[cfg(feature=\"wide\")] pub const N:i32=5; #[cfg(not(feature=\"wide\"))] pub const N:i32=7;",
            if (generic) "pub trait Get { fn get(&self)->i32 { N } } pub struct Item; impl Get for Item {" else "",
            if (generic and f.contains(.implementation)) "fn get(&self)->i32 { 2 }" else "",
            if (generic) "} fn via<T:Get>(x:&T)->i32 { x.get() }" else "",
            if (f.contains(.attribute)) "#[inline(always)]" else "",
            if (f.contains(.visibility)) "" else "pub ",
            if (f.contains(.signature))
                "fn value()->bool { true }"
            else if (f.contains(.body))
                "fn value()->i32 { 4 }"
            else if (generic)
                "fn value()->i32 { via(&Item) }"
            else
                "fn value()->i32 { N }",
            if (f.contains(.move)) "" else extra,
        });
        bridge_text = "pub use leaf::value; pub fn middle()->i32 { value() }";
        // The inferred error edit from rust.reuse, and the field reorder from world.
        text = try std.mem.concat(a, u8, &.{
            "fn top()->i32 { bridge::middle() } fn indirect()->i32 { bridge::value() }",
            "#[cfg(target_arch=\"aarch64\")] fn arch()->i32 { top() }",
            if (p.parts.contains(.record))
                (if (f.contains(.move)) "struct P { y:i32,x:i32 }" else "struct P { x:i32,y:i32 }")
            else
                "",
            if (p.parts.contains(.record)) "fn make(x:i32,y:i32)->P { P { x,y } }" else "",
            if (p.parts.contains(.errors))
                "enum Result<T,E> { #[lang=\"Ok\"] Ok(T), #[lang=\"Err\"] Err(E) } use Result::*; struct Low; struct High; fn first()->Result<i32,_> { "
            else
                "",
            if (p.parts.contains(.errors)) (if (f.contains(.effect)) "Err(High)" else "Err(Low)") else "",
            if (p.parts.contains(.errors))
                "} fn second()->Result<i32,_> { first() } fn third()->Result<i32,_> { second() }"
            else
                "",
        });
        var arena = heap.ArenaAllocator.init(testing.allocator);
        defer arena.deinit();
        var local: Live = undefined;
        if (live == null) local = .{ .front = try rustSession.init(arena.allocator(), &.{}) };
        const state = live orelse &local;
        const s = &state.front;
        const mem = s.a;
        // A definition number can now mean another type. Keep the symbol
        // table and unchanged dependency crates, never the old term table.
        s.global = null;
        const manifest = try rust.package.manifest.parse(mem, if (f.contains(.dependency))
            "[package]\nname=\"entry\"\n[dependencies]\nother={package=\"bridge\",path=\"bridge\"}\n"
        else
            "[package]\nname=\"entry\"\n[dependencies]\nbridge={path=\"bridge\"}\n");
        var units = [_]rust.package.Unit{
            unit("leaf", if (f.contains(.rename)) "renamed.rs" else "leaf.rs"),
            unit("bridge", "bridge.rs"),
            unit("entry", "entry.rs"),
        };
        units[0].features = if (f.contains(.feature)) &.{"wide"} else &.{};
        units[0].package.overflowing = if (f.contains(.forbid)) .forbidden else .wrong;
        units[1].dependencies = &.{.{ .extern_name = "leaf", .unit = 0 }};
        units[2].dependencies = &.{.{ .extern_name = manifest.dependencies.items[0].name, .unit = 1 }};
        units[2].edition = .blaze;
        units[2].cfgs = if (f.contains(.target)) &.{"target_arch=\"aarch64\""} else &.{"target_arch=\"x86_64\""};
        for (&units) |*u| {
            u.triple = if (f.contains(.target)) "aarch64-unknown-linux-gnu" else "x86_64-unknown-linux-gnu";
        }
        var plan = try rust.session.Plan.init(mem, &units, &.{2});
        const keys = try plan.keys(mem);
        if (std.mem.eql(u8, state.source, leaf_text) and std.mem.eql(u8, &state.key, &keys[1])) {
            s.crates.shrinkRetainingCapacity(2);
            for (s.crates.items, 0..) |c, i| plan.built[i] = c;
        } else {
            s.crates.clearRetainingCapacity();
            state.source = try mem.dupe(u8, leaf_text);
            state.key = keys[1];
            leaf_text = state.source;
        }
        var roots: [3]check.Root = undefined;
        for (&roots) |*root| root.* = .{ .crate = (try plan.next(s, read)).? };
        return Run.finish(a, mem, s, &roots, before, .blaze, keys[1] ++ keys[2], null, null);
    }
};

const Simulation = struct {
    const Change = Project.Change;
    const Difference = enum {
        diagnostics,
        records,
        reopened_diagnostics,
        reopened_records,
        session_diagnostics,
        session_records,
    };
    checks: [3]usize = @splat(0),
    records: [3]usize = @splat(0),

    // The session lives for one bounded tape. The warm check gets only bytes.
    fn play(sim: *Simulation, initial: Project, tape: []const ?Change, verbose: bool) !?Difference {
        var held = heap.ArenaAllocator.init(testing.allocator);
        defer held.deinit();
        var bytes: []align(16) const u8 = &.{};
        var p = initial;
        var undo = p;
        var session_arena = heap.ArenaAllocator.init(testing.allocator);
        defer session_arena.deinit();
        var live: Live = .{ .front = try rustSession.init(session_arena.allocator(), &.{}) };
        var prior: []align(16) const u8 = &.{};
        for (0..tape.len + 1) |i| {
            if (i != 0) {
                const change = tape[i - 1] orelse continue;
                const last = p;
                if (change == .undo) p = undo else p.flags.toggle(change);
                undo = last;
            }
            var arena = heap.ArenaAllocator.init(testing.allocator);
            defer arena.deinit();
            const a = arena.allocator();
            const fresh = try p.run(a, null, null);
            const warm = try p.run(a, bytes, null);
            const reopened = try p.run(a, warm.left, null);
            const current = try p.run(session_arena.allocator(), prior, &live);
            prior = current.left;
            for ([_]Run{ warm, reopened, current }, 0..) |got, j| {
                const diagnostic = !std.mem.eql(u8, fresh.report, got.report);
                if (diagnostic or !std.mem.eql(u8, fresh.text, got.text)) {
                    if (verbose) {
                        debug.print("edit {d}\n{s}\n{s}\n{s}\nfresh\n{s}\nkept\n{s}\n", .{
                            i,
                            leaf_text,
                            bridge_text,
                            text,
                            if (diagnostic) fresh.report else fresh.text,
                            if (diagnostic) got.report else got.text,
                        });
                    }
                    if (j == 2) return if (diagnostic) .session_diagnostics else .session_records;
                    if (diagnostic) return if (j == 0) .diagnostics else .reopened_diagnostics;
                    return if (j == 0) .records else .reopened_records;
                }
            }
            for (&sim.checks, reopened.asked) |*n, k| n.* += k;
            for (&sim.records, reopened.made) |*n, k| n.* += k;
            _ = held.reset(.retain_capacity);
            const next = try held.allocator().alignedAlloc(u8, .@"16", warm.left.len);
            @memcpy(next, warm.left);
            bytes = next;
        }
        return null;
    }

    fn reduce(initial: Project, tape: []?Change, difference: Difference) !void {
        var scratch: Simulation = .{};
        var p = initial;
        var changed = true;
        while (changed) {
            changed = false;
            for (tape) |*slot| {
                const saved = slot.* orelse continue;
                slot.* = null;
                if (try scratch.play(p, tape, false) != difference) slot.* = saved else changed = true;
            }
            for (std.enums.values(Project.Part)) |part| {
                if (!p.parts.contains(part)) continue;
                p.parts.remove(part);
                if (try scratch.play(p, tape, false) != difference) p.parts.insert(part) else changed = true;
            }
        }
        debug.print("{t} initial {any} parts {any} edits {any}\n", .{ difference, p.flags, p.parts, tape });
        _ = try scratch.play(p, tape, true);
    }
};

test "rust.world cache reselects a default method when the override disappears" {
    var sim: Simulation = .{};
    const overriding: Project = .{ .parts = .initOne(.generic), .flags = .initOne(.implementation) };
    try testing.expectEqual(null, try sim.play(overriding, &.{ .implementation, .undo }, true));
}

test "rust.world the manifest forbids overflowing literals without an edit to the source" {
    var sim: Simulation = .{};
    try testing.expectEqual(null, try sim.play(.{ .parts = .{} }, &.{ .forbid, .undo }, false));
}

test "rust.world cache simulation" {
    const trial = try edits.EditRun.init();
    debug.print("cache BLAZE_SEED={d} BLAZE_EDIT_FUEL={d}\n", .{ trial.seed, trial.count });
    var generator = std.Random.DefaultPrng.init(trial.seed);
    const random = generator.random();
    var sim: Simulation = .{};
    var remaining = trial.count;
    while (remaining != 0) {
        var initial: Project = .{};
        if (random.boolean()) initial.flags.insert(.feature);
        if (random.boolean()) initial.flags.insert(.extra);
        var buf: [16]?Project.Change = undefined;
        const tape = buf[0..@min(buf.len, remaining)];
        for (tape) |*slot| slot.* = random.enumValue(Project.Change);
        if (try sim.play(initial, tape, false)) |difference| {
            try Simulation.reduce(initial, tape, difference);
            return error.TestUnexpectedResult;
        }
        remaining -= tape.len;
    }
    debug.print("unchanged replay answer/rule/body {any} world head/body/function {any}\n", .{
        sim.checks,
        sim.records,
    });
}

test "rust.world ambiguous literals ask once at the function" {
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const r: Records = try .inEdition(
        a,
        "fn point(x:i32,y:i32){} fn flag(on:bool){} fn other(x:u8,y:i32){} fn run(){point(1,2);point(3,4);flag(true);other(1,2);}",
        .blaze,
    );
    try testing.expectEqual(@as(usize, 1), std.mem.count(u8, try r.facts(a, "crate::point"), "named_arguments @point"));
    try testing.expectEqual(@as(usize, 1), std.mem.count(u8, try r.facts(a, "crate::flag"), "named_arguments @flag"));
    try testing.expectEqual(@as(usize, 0), std.mem.count(u8, try r.facts(a, "crate::other"), "named_arguments"));
    // A call that names its literals has done what the finding asks for.
    const named: Records = try .inEdition(
        a,
        "fn point(x:i32,y:i32){} fn part(x:i32,y:i32,z:i32){} fn flag(on:bool){} fn run(){point(x:1,y:2);point(y:3,x:4);part(1,2,z:3);flag(on:true);}",
        .blaze2027,
    );
    for ([_]S{ "crate::point", "crate::flag" }) |name|
        try testing.expectEqual(@as(usize, 0), std.mem.count(u8, try named.facts(a, name), "named_arguments"));
    try testing.expectEqual(
        @as(usize, 1),
        std.mem.count(u8, try named.facts(a, "crate::part"), "named_arguments @part"),
    );
}

test "rust.world naming parameters edits every call or none" {
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const src = header ++ "fn point(x:i32,y:i32){} fn run(){point(1,2);point(3,4);}";
    try testing.expectEqual(4, (try Run.inEdition(a, src, null, .blaze)).named_edits);
    try testing.expectEqual(0, (try Run.inEdition(a, src ++ "fn other(){let f = point;}", null, .blaze)).named_edits);
}

test "rust.world typed facts retain numeric ranges and a separate reason at each call" {
    const t = testing;
    var arena: heap.ArenaAllocator = .init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const src = header ++
        \\fn add(a: i32, b: i32) -> i32 { a + b }
        \\fn small(a: u32) -> u32 { a % 8 + 1 }
        \\fn run(a: i32) -> i32 { add(add(a, 1), 2) }
    ;
    const checks = try Run.query(a, src, &.{}, .blaze2027, .{ .kind = .check });
    try t.expect(std.mem.indexOf(u8, checks.text, "\"gone\"") != null);
    try t.expect(std.mem.indexOf(u8, checks.text, "\"stays\"") != null);
    const ranges = try Run.query(a, src, checks.left, .blaze2027, .{ .kind = .range, .definition = "crate::small" });
    try t.expect(std.mem.indexOf(u8, ranges.text, "\"max\":7") != null);
    const wanted: world.fact.Request = .{ .definition = "crate::run" };
    const first = try Run.query(a, src, ranges.left, .blaze2027, wanted);
    const again = try Run.query(a, src, first.left, .blaze2027, wanted);
    try t.expectEqualStrings(first.text, again.text);
    try t.expectEqual(2, std.mem.count(u8, again.text, "\"target\":{"));
    try t.expectEqual(4, std.mem.count(u8, again.text, "\"argument\":{"));
    try t.expectEqual(2, std.mem.count(u8, again.text, "\"because\":[{"));
}

test "rust.world claims name the premise and leave each unsafe site open" {
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const r: Records = try .inEdition(a,
        \\#[blaze::requires(x < 100)]
        \\#[blaze::ensures(|out| *out > x)]
        \\fn next(x: u32) -> u32 { x + 1 }
        \\fn same(x: u32) -> u32 { x }
        \\unsafe(contract) fn raw() -> i32 { unsafe(contract) { 1 } }
        \\fn run() -> i32 { 0 }
    , .blaze2027);
    const t = testing;
    const claims = (try r.item("crate::next")).get("claims").?.array.items;
    try t.expectEqual(7, claims.len);
    try t.expectEqualStrings("requires", claims[0].object.get("kind").?.string);
    try t.expectEqualStrings("open", claims[0].object.get("state").?.string);
    try t.expectEqualStrings("proven", claims[1].object.get("state").?.string);
    try t.expectEqual(0, claims[1].object.get("assumes").?.array.items[0].integer);
    const scalar = (try r.item("crate::same")).get("claims").?.array.items;
    try t.expectEqual(5, scalar.len);
    for (scalar) |c| try t.expectEqualStrings("proven", c.object.get("state").?.string);
    var sites: usize = 0;
    for ((try r.item("crate::raw")).get("claims").?.array.items) |c| {
        if (!std.mem.eql(u8, c.object.get("kind").?.string, "sound")) continue;
        try t.expectEqualStrings("open", c.object.get("state").?.string);
        sites += 1;
    }
    try t.expectEqual(2, sites);
}

test "rust.world editing only the helper invalidates a law" {
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const src = header ++
        "#[blaze::law] fn valid(x: u8) -> bool { ok(x) } fn ok(x:u8)->bool { x != 7 } fn run()->i32 { 0 }";
    const first = try Run.inEdition(a, src, &.{}, .blaze2027);
    try testing.expect(std.mem.indexOf(u8, first.text, "valid(7)") != null);
    const changed = try std.mem.replaceOwned(u8, a, src, "x != 7", "x != 9");
    const again = try Run.inEdition(a, changed, first.left, .blaze2027);
    try testing.expect(std.mem.indexOf(u8, again.text, "valid(9)") != null);
    try testing.expectEqualStrings((try Run.inEdition(a, changed, null, .blaze2027)).text, again.text);
}

test "rust.world a broken default law belongs to the implementation" {
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const r: Records = try .inEdition(arena.allocator(),
        \\trait Check: Sized {
        \\    fn valid(x: Self) -> bool;
        \\    #[blaze::law]
        \\    fn accepts(x: Self) -> bool { Self::valid(x) }
        \\}
        \\impl Check for u8 { fn valid(x: Self) -> bool { x != 7 } }
    , .blaze2027);
    for (r.lines) |line| {
        const kind = line.object.get("kind") orelse continue;
        if (!std.mem.eql(u8, kind.string, "impl")) continue;
        const law = line.object.get("claims").?.array.items[0].object;
        try testing.expectEqualStrings("crate::Check::accepts", law.get("declaration").?.string);
        try testing.expectEqualStrings("accepts(7)", law.get("call").?.string);
        return;
    }
    try testing.expect(false);
}

test "rust.world duplicate candidates ignore labels and docs but keep constants" {
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const run = try Run.of(arena.allocator(), header ++
        "fn left() -> i32 { 3 }\n/// Another label\nfn right() -> i32 { 3 }\nfn different() -> i32 { 4 }", null);
    try testing.expect(std.mem.indexOf(u8, run.copies, "crate::left") != null);
    try testing.expect(std.mem.indexOf(u8, run.copies, "crate::right") != null);
    try testing.expect(std.mem.indexOf(u8, run.copies, "crate::different") == null);
}

test "rust.world a number has its sign, and all its digits, in a type of any size" {
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var s = try @import("../session.zig").Session.init(a, &.{});
    var out: rust.mono.Product = .{};
    const c = try rust.compile.add(
        &s,
        header ++
            \\const LOW: i24 = -3;
            \\fn low() -> i24 { LOW }
            \\const HIGH: u128 = 170141183460469231731687303715884105728;
            \\fn high() -> u128 { HIGH }
            \\fn run() -> i32 { -7 }
        ,
        &out,
        .rust2024,
        &.{},
    );
    var db = try s.queries(1);
    var to: Io.Writer.Allocating = .init(a);
    var errors: Io.Writer.Allocating = .init(a);
    try @import("../world/graphs.zig").Graphs.write(a, c, &db, &errors.writer, &to.writer);
    try testing.expectEqualStrings("", errors.written());
    errdefer debug.print("{s}\n", .{to.written()});
    for ([_]S{ "\"-3\"", "\"-7\"", "\"170141183460469231731687303715884105728\"" }) |number| {
        try testing.expect(std.mem.indexOf(u8, to.written(), number) != null);
    }
}

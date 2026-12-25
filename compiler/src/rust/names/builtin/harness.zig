//! The `main` of a crate built with `--test`: it hands the crate's tests to the library's `test` crate, as rustc's
//! does.
const std = @import("std");
const ids = @import("../../ids.zig");
const tt = @import("../tt.zig");
const defs = @import("../defs.zig");
const builtin = @import("../builtin.zig");
const attribute = @import("../stability.zig").attribute;
const Crate = @import("../crate.zig").Crate;
const Def = ids.Def;
const Str = []const u8;
const fmt = std.fmt;
const mem = std.mem;

const name = "__test_main";
const ignore = "ignore";
/// What the text of `main` names, by paths in `test`. Each word stands for the item itself, whatever the crate calls
/// it.
const words = [_]struct { Str, defs.Namespace, []const Str }{
    .{ "__Exit", .types, &.{"ExitCode"} },
    .{ "__Case", .types, &.{"TestDescAndFn"} },
    .{ "__Desc", .types, &.{"TestDesc"} },
    .{ "__name", .values, &.{"StaticTestName"} },
    .{ "__test", .values, &.{"StaticTestFn"} },
    .{ "__bench", .values, &.{"StaticBenchFn"} },
    .{ "__Unknown", .values, &.{ "TestType", "Unknown" } },
    .{ "__No", .values, &.{ "ShouldPanic", "No" } },
    .{ "__Yes", .values, &.{ "ShouldPanic", "Yes" } },
    .{ "__Message", .values, &.{ "ShouldPanic", "YesWithMessage" } },
    .{ "__None", .values, &.{"None"} },
    .{ "__Some", .values, &.{"Some"} },
    .{ "__check", .values, &.{"assert_test_result"} },
    .{ "__run", .values, &.{"test_main_env_args"} },
};

const Case = struct {
    path: Str,
    def: Def,
    bench: bool,

    fn before(_: void, x: Case, y: Case) bool {
        return mem.lessThan(u8, x.path, y.path);
    }
};

/// Adds `main` and sets `c.harness`. Every macro has run, so no more tests come.
pub fn main(c: *Crate, walk: anytype) !void {
    const root: defs.Place = c.column(c.table.root, .place);
    const lib = for (c.options.libraries) |l| {
        if (mem.eql(u8, l.options.name, "test")) break l;
    } else return c.fault(root, .gap, "tests without the library's `test`");
    try c.borrow(lib);
    var known: std.AutoHashMapUnmanaged(ids.Symbol, Def) = .empty;
    for (words) |w| {
        var path: [2]ids.Symbol = undefined;
        for (w[2], path[0..w[2].len]) |word, *to| to.* = try c.intern(word);
        const found = lib.table.resolve(lib.table.root, w[1], path[0..w[2].len], .scope);
        if (found == null or found.?.unresolved != 0 or found.?.res != .def) {
            return c.fault(root, .gap, try fmt.allocPrint(c.a, "`test` has no {s}", .{w[2][w[2].len - 1]}));
        }
        try known.put(c.work, try c.intern(w[0]), found.?.res.def);
    }
    var cases: std.ArrayList(Case) = .empty;
    for (c.builtins.tests.items) |case| {
        if (case.kind == .case) return c.fault(case.place, .gap, "test_case: custom test type");
        const d = c.owners.get(case.place) orelse return error.MissingTestDefinition;
        // Nothing outside a body can name what is inside, so rustc leaves it out too.
        const path = try modulePath(c, d) orelse continue;
        try cases.append(c.work, .{ .path = path, .def = d, .bench = case.kind == .bench });
    }
    // `test` finds a test by halving.
    mem.sort(Case, cases.items, {}, Case.before);
    const defined = try c.a.alloc(Def, cases.items.len);
    for (defined, cases.items) |*to, case| to.* = case.def;
    c.tests = defined;
    const said = try c.a.alloc(@import("../crate.zig").Case, cases.items.len);
    c.cases = said;
    var out: std.ArrayList(u8) = .empty;
    try out.appendSlice(c.work, "fn " ++ name ++ "()->__Exit{");
    for (cases.items, 0..) |case, i| {
        const f = try fmt.allocPrint(c.work, "__f{d}", .{i});
        try known.put(c.work, try c.intern(f), case.def);
        const ignored = try message(c, case.def, ignore, "__None", "__Some");
        const panics = try message(
            c,
            case.def,
            "should_panic",
            if (attribute(c, case.def, "should_panic") == null) "__No" else "__Yes",
            "__Message",
        );
        said[i] = .{
            .path = try c.a.dupe(u8, case.path),
            .how = try fmt.allocPrint(c.a, "{} {} {s} {s}", .{
                case.bench, attribute(c, case.def, ignore) != null,
                ignored,    panics,
            }),
            .ignored = attribute(c, case.def, ignore) != null,
        };
        const p = c.column(case.def, .place);
        const token = @backingInt(c.ast(p.buffer).as(.item_fn, p.node).name);
        const at = try c.find(p, token);
        const from = if (at) |x| x.text.place(x.offset) else null;
        const to = if (at) |x| x.text.place(@intCast(x.offset + x.len)) else null;
        const file = if (at) |x| (if (c.options.printed) |shown| try shown.file(c.work, x.file) else x.file) else "";
        try out.print(
            c.work,
            "static __t{d}:__Case=__Case{{desc:__Desc{{name:__name({s}),ignore:{},ignore_message:{s},source_file:{s},start_line:{d},start_col:{d},end_line:{d},end_col:{d},should_panic:{s},compile_fail:false,no_run:false,test_type:__Unknown}},testfn:",
            .{
                i,
                try builtin.quote(c.work, case.path, false),
                attribute(c, case.def, ignore) != null,
                ignored,
                try builtin.quote(c.work, file, false),
                if (from) |x| x.line else 0,
                if (from) |x| x.column else 0,
                if (to) |x| x.line else 0,
                if (to) |x| x.column else 0,
                panics,
            },
        );
        if (case.bench) {
            try out.print(c.work, "__bench(|b|__check({s}(b)))}};", .{f});
        } else {
            try out.print(c.work, "__test(||__check({s}()))}};", .{f});
        }
    }
    try out.appendSlice(c.work, "__run(&[");
    for (0..cases.items.len) |i| try out.print(c.work, "&__t{d},", .{i});
    try out.appendSlice(c.work, "])}");
    const tokens = try builtin.generated(
        c.work,
        c.view(root.buffer),
        @backingInt(c.ast(root.buffer).token(root.node)),
        out.items,
    );
    const target: ids.Buffer = @fromBackingInt(@as(u32, @intCast(c.buffers.items.len)));
    for (tokens.text.all, 0..) |word, i| {
        if (tokens.tags[i] == .ident) {
            if (known.get(word)) |d| {
                try c.direct.put(c.a, .{ .buffer = target, .token = @intCast(i) }, d);
            }
        }
    }
    try walk.derived(c.table.root, root, tokens);
    // A place in the new buffer, so a `main` of the crate's own stays what it is.
    c.harness = for (c.rows.items(.place), c.rows.items(.kind), 0..) |p, kind, i| {
        if (kind == .fn_ and p.buffer == target) break try Def.init(c.options.id, @intCast(i));
    } else return error.MissingTestMain;
}

/// What the attribute's string says, given to `with`, or `without` when it has none.
fn message(c: *Crate, d: Def, attr: Str, without: Str, with: Str) !Str {
    const p = attribute(c, d, attr) orelse return without;
    const args = c.ast(p.buffer).as(.attr, p.node).args;
    const v = c.view(p.buffer);
    for (@backingInt(args.start)..@backingInt(args.end)) |i| switch (v.tokens.tags[i]) {
        .str_lit, .raw_str_lit => return fmt.allocPrint(c.work, "{s}({s})", .{ with, v.word(@intCast(i)) }),
        else => {},
    };
    return without;
}

/// From the root, without the name of the crate. Null inside a body.
fn modulePath(c: *Crate, d: Def) !?Str {
    var out: Str = c.text(c.column(d, .name));
    var at = c.column(d, .parent);
    while (at != c.table.root) : (at = c.column(at, .parent)) {
        const word = c.column(at, .name);
        if (c.column(at, .kind) != .module or word == .empty) return null;
        out = try mem.concat(c.work, u8, &.{ c.text(word), "::", out });
    }
    return out;
}

test "rust.builtin test declarations are reserved for the runner" {
    const fixture = struct {
        fn read(_: mem.Allocator, src: Str) anyerror!Str {
            return src;
        }
    };
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const syms = try a.create(tt.Symbols);
    try syms.init(a);
    defer syms.deinit();
    for ([_]struct { Str, bool, ?defs.Code }{
        .{ "test omitted { absent() }", false, null },
        .{ "test kept { absent() }", true, .unresolved_path },
        .{ "test only {} fn calls() { only(); }", true, .unresolved_path },
        .{ "mod m { test only {} } test calls { let _ = m::only; }", true, .unresolved_path },
        .{ "test both {} test both {}", true, .duplicate },
        .{ "fn both() {} test both {}", true, .duplicate },
        .{ "test both {} fn both() {}", true, .duplicate },
        .{ "test both {} mod m { test both {} }", true, null },
    }) |case| {
        errdefer std.debug.print("{s}\n", .{case[0]});
        const c = try @import("../crate.zig").build(a, .{
            .symbols = syms,
            .id = @fromBackingInt(0),
            .name = "client",
            .file = case[0],
            .read = fixture.read,
            .edition = .blaze2027,
            .cfg = .{ .flags = if (case[1]) &.{"test"} else &.{} },
        });
        if (case[2]) |code| {
            try t.expectEqual(1, c.faults().len);
            try t.expectEqual(code, c.faults()[0].code);
        } else {
            try t.expectEqual(0, c.faults().len);
            try t.expectEqual(@as(usize, if (case[1]) 2 else 0), c.builtins.tests.items.len);
        }
    }
}

test "rust.builtin a crate built with --test has a main that names its tests in order" {
    const fixture = struct {
        fn read(_: mem.Allocator, file: Str) anyerror!Str {
            if (mem.eql(u8, file, "test")) return
            \\pub struct ExitCode; pub struct TestDescAndFn; pub struct TestDesc; pub struct StaticTestName(u8); pub struct StaticTestFn(u8); pub struct StaticBenchFn(u8);
            \\pub enum TestType{Unknown} pub enum ShouldPanic{No,Yes,YesWithMessage(u8)} pub enum Opt{None,Some(u8)} pub use Opt::*;
            \\pub fn assert_test_result(){} pub fn test_main_env_args(){}
            ;
            if (mem.eql(u8, file, "old")) return "";
            if (mem.eql(u8, file, "off")) return "#![cfg(absent)] mod missing; #[test] fn a(){}";
            if (mem.eql(u8, file, "short")) return
            \\test z {}
            \\mod m { #[should_panic(expected="no")] test a {} #[ignore="later"] test b {} }
            \\#[cfg(any())] test absent { missing() }
            ;
            return
            \\#[rustc_builtin_macro(test)] macro test($t:item){}
            \\fn main(){}
            \\#[test] fn z(){}
            \\mod m { #[crate::test] #[should_panic(expected="no")] fn a(){} #[crate::test] #[ignore="later"] fn b(){} fn f(){ #[crate::test] fn hidden(){} } }
            ;
        }
    };
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    for ([_]Str{ "client", "off", "old", "short" }) |file| {
        const syms = try a.create(tt.Symbols);
        try syms.init(a);
        defer syms.deinit();
        const build = @import("../crate.zig").build;
        const lib = try build(a, .{
            .symbols = syms,
            .id = @fromBackingInt(0),
            .name = "test",
            .file = if (mem.eql(u8, file, "old")) file else "test",
            .read = fixture.read,
            .edition = .rust2024,
        });
        const short = mem.eql(u8, file, "short");
        const c = try build(a, .{
            .symbols = syms,
            .id = @fromBackingInt(1),
            .name = "client",
            .file = if (mem.eql(u8, file, "old")) "client" else file,
            .read = fixture.read,
            .edition = if (short) .blaze2027 else .rust2021,
            .libraries = &.{&lib},
            .harness = true,
            .cfg = .{ .flags = &.{"test"} },
        });
        if (mem.eql(u8, file, "old")) {
            try t.expectEqual(1, c.faults().len);
            try t.expectEqualStrings("`test` has no ExitCode", c.faults()[0].text);
            continue;
        }
        for (c.faults()) |f| std.debug.print("{t} {s}\n", .{ f.code, f.text });
        try t.expectEqual(0, c.faults().len);
        const v = c.view(c.column(c.harness, .place).buffer);
        var said: std.ArrayList(u8) = .empty;
        for (v.tokens.tags, 0..) |tag, i| if (tag == .str_lit) try said.print(a, "{s} ", .{v.word(@intCast(i))});
        if (mem.eql(u8, file, "off")) try t.expectEqualStrings("", said.items) else if (short) {
            try t.expectEqualStrings(
                "\"m::a\" \"short\" \"no\" \"m::b\" \"later\" \"short\" \"z\" \"short\" ",
                said.items,
            );
            try t.expect(c.lookup(c.table.root, .values, try c.intern("z")) == null);
        } else try t.expectEqualStrings(
            "\"m::a\" \"client\" \"no\" \"m::b\" \"later\" \"client\" \"z\" \"client\" ",
            said.items,
        );
    }
}

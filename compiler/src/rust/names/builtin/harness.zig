//! The `main` of a crate built with `--test`: it hands the crate's tests to the library's `test` crate, as rustc's
//! does.
const std = @import("std");
const ids = @import("../../ids.zig");
const tt = @import("../tt.zig");
const defs = @import("../defs.zig");
const builtin = @import("../builtin.zig");
const input = @import("input.zig");
const attribute = @import("../stability.zig").attribute;
const Crate = @import("../crate.zig").Crate;
const Text = @import("../text.zig").Text;
const Def = ids.Def;
const Str = []const u8;
const fmt = std.fmt;
const mem = std.mem;
const StringHashMapUnmanaged = std.StringHashMapUnmanaged;
const heap = std.heap;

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
    if (c.atMacroLimit(root.buffer)) return c.fault(root, .recursion_limit, "test harness");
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
        const span = try testSpan(c, p, token);
        const from = span.from;
        const to = span.to;
        const file = span.file;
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

const Span = struct { file: Str = "", from: ?Text.At = null, to: ?Text.At = null };

/// Resolves a test's name span, recording `.harness_line`/`.harness_column` in `c.lines` so `splice.zig` can splice
/// test files whose test positions did not move instead of marking the file fixed via `Text.place`.
fn testSpan(c: *Crate, p: defs.Place, token: u32) !Span {
    const at = try c.find(p, token) orelse return .{};
    const file = if (c.options.printed) |shown| try shown.file(c.work, at.file) else at.file;
    std.debug.assert(at.offset + at.len <= at.text.len);
    const pos: ?input.Position = input.position(c, p.buffer, token) catch |err| switch (err) {
        error.MissingLocation, error.InvalidOffset => null,
        else => return err,
    };
    if (pos) |loc| {
        const src = &c.sources()[@backingInt(loc.at.buffer)];
        std.debug.assert(loc.at.token < src.tokens.tags.len);
        const tag = src.tokens.tags[loc.at.token];
        const noted_from = at.text.noted(at.offset);
        const noted_to = at.text.noted(@intCast(at.offset + at.len));
        if (loc.text == at.text and
            loc.byte == at.offset and
            src.from == .file and
            tag != .doc_outer and
            tag != .doc_inner and
            noted_from.line == noted_to.line)
        {
            const list = try c.lines.getOrPutValue(c.a, loc.at.buffer, .empty);
            try list.value_ptr.appendSlice(c.a, &.{
                .{ .token = loc.at.token, .what = .harness_line, .is = noted_from.line },
                .{ .token = loc.at.token, .what = .harness_column, .is = noted_from.column },
            });
            return .{ .file = file, .from = noted_from, .to = noted_to };
        }
    }
    return .{
        .file = file,
        .from = at.text.place(at.offset),
        .to = at.text.place(@intCast(at.offset + at.len)),
    };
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
    var arena = heap.ArenaAllocator.init(t.allocator);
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
            if (mem.eql(u8, file, "zero")) return "#![recursion_limit=\"0\"] fn f(){}";
            if (mem.eql(u8, file, "one")) return "#![recursion_limit=\"1\"] fn f(){}";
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
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    for ([_]Str{ "client", "off", "old", "short", "one", "zero" }) |file| {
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
        if (mem.eql(u8, file, "zero")) {
            try t.expectEqual(1, c.faults().len);
            try t.expectEqual(.recursion_limit, c.faults()[0].code);
            try t.expectEqual(Def.none, c.harness);
            continue;
        }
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
        if (mem.eql(u8, file, "off") or mem.eql(u8, file, "one")) {
            try t.expectEqualStrings("", said.items);
        } else if (short) {
            try t.expectEqualStrings(
                "\"m::a\" \"short\" \"no\" \"m::b\" \"later\" \"short\" \"z\" \"short\" ",
                said.items,
            );
            try t.expect(c.lookup(c.table.root, .values, try c.intern("z")) == null);
        } else {
            try t.expectEqualStrings(
                "\"m::a\" \"client\" \"no\" \"m::b\" \"later\" \"client\" \"z\" \"client\" ",
                said.items,
            );
        }
    }
}

test "rust.builtin harness tracks test spans in Crate.lines for splicing" {
    const splice = @import("../splice.zig");
    const Scratch = @import("../../scratch.zig").Scratch;
    const t = std.testing;
    const test_lib =
        \\pub struct ExitCode; pub struct TestDescAndFn; pub struct TestDesc; pub struct StaticTestName(u8); pub struct StaticTestFn(u8); pub struct StaticBenchFn(u8);
        \\pub enum TestType{Unknown} pub enum ShouldPanic{No,Yes,YesWithMessage(u8)} pub enum Opt{None,Some(u8)} pub use Opt::*;
        \\pub fn assert_test_result(){} pub fn test_main_env_args(){}
    ;
    const base_src =
        \\#[rustc_builtin_macro(test)] macro test($t:item){}
        \\#[test] fn first() { let _x = 1; }
        \\#[test] fn second() { let _y = 2; }
    ;
    const Fixture = struct {
        fn read(_: mem.Allocator, file: Str) anyerror!Str {
            return if (mem.eql(u8, file, "test")) test_lib else base_src;
        }
    };
    const buildHarness = struct {
        fn go(a: mem.Allocator, syms: *tt.Symbols) !Crate {
            const build = @import("../crate.zig").build;
            const lib = try build(a, .{
                .symbols = syms,
                .id = @fromBackingInt(0),
                .name = "test",
                .file = "test",
                .read = Fixture.read,
                .edition = .rust2024,
            });
            return build(a, .{
                .symbols = syms,
                .id = @fromBackingInt(1),
                .name = "client",
                .file = "client.rs",
                .read = Fixture.read,
                .edition = .rust2021,
                .libraries = &.{&lib},
                .harness = true,
                .again = true,
                .cfg = .{ .flags = &.{"test"} },
            });
        }
    }.go;

    // 1. Same-line body edit succeeds and does not mark `placed` or `text.fixed`.
    {
        var arena = heap.ArenaAllocator.init(t.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        const syms = try a.create(tt.Symbols);
        try syms.init(a);
        defer syms.deinit();
        var c = try buildHarness(a, syms);
        try t.expectEqual(0, c.faults().len);
        const buf: ids.Buffer = @fromBackingInt(0);
        try t.expect(!c.texts.getPtr(buf).?.placed.?.load(.monotonic));
        try t.expect(c.placed(buf));
        const recorded = c.lines.get(buf).?.items;
        try t.expectEqual(4, recorded.len);
        try t.expectEqual(Crate.Line.What.harness_line, recorded[0].what);
        try t.expectEqual(2, recorded[0].is);
        try t.expectEqual(Crate.Line.What.harness_column, recorded[1].what);
        try t.expectEqual(12, recorded[1].is);
        try t.expectEqual(Crate.Line.What.harness_line, recorded[2].what);
        try t.expectEqual(3, recorded[2].is);
        try t.expectEqual(Crate.Line.What.harness_column, recorded[3].what);
        try t.expectEqual(12, recorded[3].is);
        var raw: StringHashMapUnmanaged(void) = .empty;
        try splice.prepare(t.allocator, &c, &raw);
        try t.expect(!c.texts.getPtr(buf).?.fixed);
        var scratch: Scratch = .init(t.allocator);
        defer scratch.deinit();
        const same_line =
            \\#[rustc_builtin_macro(test)] macro test($t:item){}
            \\#[test] fn first() { let _x = 99; }
            \\#[test] fn second() { let _y = 2; }
        ;
        const out = try splice.into(
            a,
            &scratch,
            &c,
            &.{&c},
            try splice.Written.of(a, &.{&c}),
            null,
            &.{.{ .buffer = buf, .src = same_line }},
        );
        try t.expectEqual(1, out.functions.len);
    }

    // 2. Shifting a later test's line or column, or editing a body containing a harness token, returns NotSpliced.
    const line_shift =
        \\#[rustc_builtin_macro(test)] macro test($t:item){}
        \\#[test] fn first() {
        \\    let _x = 99;
        \\}
        \\#[test] fn second() { let _y = 2; }
    ;
    const col_shift =
        \\#[rustc_builtin_macro(test)] macro test($t:item){}
        \\#[test] fn first() { let _x = 1; }
        \\  #[test] fn second() { let _y = 2; }
    ;
    const same_line_edit =
        \\#[rustc_builtin_macro(test)] macro test($t:item){}
        \\#[test] fn first() { let _x = 77; }
        \\#[test] fn second() { let _y = 2; }
    ;
    for ([_]struct { src: Str, inside_body: bool }{
        .{ .src = line_shift, .inside_body = false },
        .{ .src = col_shift, .inside_body = false },
        .{ .src = same_line_edit, .inside_body = true },
    }) |case| {
        var arena = heap.ArenaAllocator.init(t.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        const syms = try a.create(tt.Symbols);
        try syms.init(a);
        defer syms.deinit();
        var c = try buildHarness(a, syms);
        const buf: ids.Buffer = @fromBackingInt(0);
        if (case.inside_body) {
            // Simulate a harness token located inside `first`'s body: editing `first` must still return NotSpliced.
            const v = c.view(buf);
            const fn_node = c.column(c.tests[0], .place).node;
            const open = @backingInt(c.ast(buf).token(c.ast(buf).as(.item_fn, fn_node).body));
            const inside_tok = open + 1;
            const at = c.texts.getPtr(buf).?.noted(v.tokens.starts.?.at(inside_tok));
            try c.lines.getPtr(buf).?.append(a, .{ .token = inside_tok, .what = .harness_line, .is = at.line });
        }
        var raw: StringHashMapUnmanaged(void) = .empty;
        try splice.prepare(t.allocator, &c, &raw);
        var scratch: Scratch = .init(t.allocator);
        defer scratch.deinit();
        try t.expectError(error.NotSpliced, splice.into(
            a,
            &scratch,
            &c,
            &.{&c},
            try splice.Written.of(a, &.{&c}),
            null,
            &.{.{ .buffer = buf, .src = case.src }},
        ));
    }

    // 3. Multi-edit splice: simultaneous edits + appending a plain helper succeeds; inserting before a test fails.
    {
        var arena = heap.ArenaAllocator.init(t.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        const syms = try a.create(tt.Symbols);
        try syms.init(a);
        defer syms.deinit();
        var c = try buildHarness(a, syms);
        const buf: ids.Buffer = @fromBackingInt(0);
        var raw: StringHashMapUnmanaged(void) = .empty;
        try splice.prepare(t.allocator, &c, &raw);
        var scratch: Scratch = .init(t.allocator);
        defer scratch.deinit();
        const both_and_tail =
            \\#[rustc_builtin_macro(test)] macro test($t:item){}
            \\#[test] fn first() { let _x = 11; }
            \\#[test] fn second() { let _y = 22; }
            \\fn tail_helper() {}
        ;
        const out = try splice.into(
            a,
            &scratch,
            &c,
            &.{&c},
            try splice.Written.of(a, &.{&c}),
            null,
            &.{.{ .buffer = buf, .src = both_and_tail }},
        );
        try t.expectEqual(3, out.functions.len);
    }
    {
        var arena = heap.ArenaAllocator.init(t.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        const syms = try a.create(tt.Symbols);
        try syms.init(a);
        defer syms.deinit();
        var c = try buildHarness(a, syms);
        const buf: ids.Buffer = @fromBackingInt(0);
        var raw: StringHashMapUnmanaged(void) = .empty;
        try splice.prepare(t.allocator, &c, &raw);
        var scratch: Scratch = .init(t.allocator);
        defer scratch.deinit();
        const inserted_before =
            \\#[rustc_builtin_macro(test)] macro test($t:item){}
            \\fn before_helper() {}
            \\#[test] fn first() { let _x = 1; }
            \\#[test] fn second() { let _y = 2; }
        ;
        try t.expectError(error.NotSpliced, splice.into(
            a,
            &scratch,
            &c,
            &.{&c},
            try splice.Written.of(a, &.{&c}),
            null,
            &.{.{ .buffer = buf, .src = inserted_before }},
        ));
    }

    // 4. Macro-generated tests, benches, CRLF, and Blaze 2027 `test name {}` also track spans via Crate.lines, while
    //    `include!` test files conservatively fall back to `Text.place` (`fixed == true`).
    const Extra = struct {
        fn read(_: mem.Allocator, file: Str) anyerror!Str {
            if (mem.eql(u8, file, "test")) return test_lib;
            if (mem.eql(u8, file, "macro.rs")) return "#[rustc_builtin_macro(test)] macro test($t:item){}\r\n" ++
                "#[rustc_builtin_macro(bench)] macro bench($t:item){}\r\n" ++
                "macro_rules! mk { ($n:ident) => { #[test] fn $n() {} }; }\r\n" ++
                "mk!(gen);\r\n#[bench] fn speed(_: &mut u8) { let _a = 1; }\r\n";
            if (mem.eql(u8, file, "short.rs")) return "test alpha { let _a = 1; }\ntest beta { let _b = 2; }\n";
            if (mem.eql(u8, file, "inc.rs")) return "#[test] fn from_inc() {}\n";
            if (mem.eql(u8, file, "with_inc.rs")) return "#[rustc_builtin_macro(test)] macro test($t:item){}\n" ++
                "#[rustc_builtin_macro(include)] macro include($p:expr){}\ninclude!(\"inc.rs\");\n";
            return error.FileNotFound;
        }
    };
    for ([_]struct { file: Str, edition: ids.Edition, want_fixed: bool }{
        .{ .file = "macro.rs", .edition = .rust2021, .want_fixed = false },
        .{ .file = "short.rs", .edition = .blaze2027, .want_fixed = false },
        .{ .file = "with_inc.rs", .edition = .rust2021, .want_fixed = true },
    }) |case| {
        var arena = heap.ArenaAllocator.init(t.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        const syms = try a.create(tt.Symbols);
        try syms.init(a);
        defer syms.deinit();
        const build = @import("../crate.zig").build;
        const lib = try build(a, .{
            .symbols = syms,
            .id = @fromBackingInt(0),
            .name = "test",
            .file = "test",
            .read = Extra.read,
            .edition = .rust2024,
        });
        var c = try build(a, .{
            .symbols = syms,
            .id = @fromBackingInt(1),
            .name = "client",
            .file = case.file,
            .read = Extra.read,
            .edition = case.edition,
            .libraries = &.{&lib},
            .harness = true,
            .again = true,
            .cfg = .{ .flags = &.{"test"} },
        });
        try t.expectEqual(0, c.faults().len);
        var raw: StringHashMapUnmanaged(void) = .empty;
        try splice.prepare(t.allocator, &c, &raw);
        const test_buf = c.column(c.tests[0], .place).buffer;
        const origin_buf = (try c.whence(
            test_buf,
            @backingInt(c.ast(test_buf).as(.item_fn, c.column(c.tests[0], .place).node).name),
        )).buffer;
        try t.expectEqual(case.want_fixed, c.texts.getPtr(origin_buf).?.fixed);
        try t.expectEqual(!case.want_fixed, c.lines.contains(origin_buf));
    }
}

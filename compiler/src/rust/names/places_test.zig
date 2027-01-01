//! Where the tokens of macros stand, with a macro of this crate and of another one.
const std = @import("std");
const names = @import("crate.zig");
const Place = @import("defs.zig").Place;
const Str = []const u8;
const t = std.testing;
const debug = std.debug;
const mem = std.mem;

const fixture = @import("places_fixture.zig");
const client = fixture.client;
const clientOf = fixture.clientOf;
const newest = fixture.newest;
const heap = std.heap;

fn everyMacroTokenHasPlace(c: *const names.Crate) !void {
    try t.expect(c.sources().len > 1);
    for (c.sources(), 0..) |src, b| {
        for (0..src.tokens.tags.len) |i| {
            if (src.tokens.tags[i] == .eof) continue;
            const place: Place = .{ .buffer = @fromBackingInt(@as(u32, @intCast(b))), .node = .none };
            const spot = (try c.find(place, @intCast(i))) orelse return error.TokenWithoutPlace;
            if (!spot.expanded) {
                try t.expectEqualStrings(
                    c.view(place.buffer).word(@intCast(i)),
                    spot.text.bytes.?[spot.offset..][0..spot.len],
                );
            }
        }
    }
}

test "rust.names what a macro of another crate adds is at its call" {
    // `say!` complains where it is. The padding gives the later macros tokens that no file of the caller has.
    const provider = "#![feature(macro_attr)] #[macro_export] macro_rules! near { () => { crate::say!{} } }" ++
        "#[macro_export] macro_rules! pass { ($($t:tt)*) => { $($t)* } }" ++
        "macro_rules! padding { () => { " ++ @as([400]u8, @splat(',')) ++ " } }" ++
        "#[macro_export] macro_rules! far { () => { crate::say!{} } }" ++
        "#[macro_export] macro_rules! passed { () => { $crate::pass!{ crate::say!{} } } }" ++
        "#[macro_export] macro_rules! marks { attr() ($i:item) => { crate::say!{} } }" ++
        "#[macro_export] macro_rules! checks { () => { crate::check!(0 != 1) } }" ++
        "#[rustc_macro_transparency = \"transparent\"] pub macro clear() { crate::say!{} }";
    const caller = "#![feature(macro_attr)] #[lang = \"panic\"] fn plain(x: &str) -> ! { loop {} }" ++
        "#[rustc_builtin_macro(compile_error)] macro_rules! error { () => {} }" ++
        "#[rustc_builtin_macro(assert)] macro_rules! check { () => {} } pub(crate) use check;" ++
        "macro_rules! complain { () => { error!(\"here\"); } } pub(crate) use complain as say;";
    // `at` begins the place of the complaint. Null: nothing complains.
    for ([_]struct { call: Str, at: ?Str }{
        .{ .call = "crate::say!{}", .at = "crate::say!{}" },
        .{ .call = "macro_rules! own { () => { say!{} } } own!{}", .at = "own!{}" },
        .{ .call = "#[provider::marks] struct S;", .at = "#[provider::marks]" },
        .{ .call = "provider::near!{}", .at = "provider::near!{}" },
        .{ .call = "provider::far!{}", .at = "provider::far!{}" },
        .{ .call = "provider::clear!{}", .at = "provider::clear!{}" },
        .{ .call = "provider::pass!{ crate::say!{} }", .at = "crate::say!{}" },
        .{ .call = "provider::passed!{}", .at = "provider::passed!{}" },
        .{ .call = "provider::pass!{ provider::far!{} }", .at = "provider::far!{}" },
        .{ .call = "macro_rules! own { () => { provider::far!{} } } own!{}", .at = "own!{}" },
        .{ .call = "fn f(v: u8) { check!(v != 0); }", .at = null },
        .{ .call = "macro_rules! own { ($v:expr) => { check!($v != 0) } } fn f(v: u8) { own!(v); }", .at = null },
        .{ .call = "fn f() { provider::checks!(); }", .at = null },
    }) |case| {
        errdefer debug.print("{s}\n", .{case.call});
        var arena = heap.ArenaAllocator.init(t.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        const c = try client(a, provider, try mem.concat(a, u8, &.{ caller, case.call }));
        errdefer for (c.faults()) |f| debug.print("{t}: {s}\n", .{ f.code, f.text });
        try everyMacroTokenHasPlace(c);
        try t.expectEqual(@intFromBool(case.at != null), c.faults().len);
        const at = case.at orelse continue;
        try t.expectEqualStrings("here", c.faults()[0].text);
        const spot = (try c.find(c.faults()[0].place, null)).?;
        try t.expectEqual(1, mem.count(u8, case.call, at));
        try t.expectEqual(caller.len + mem.find(u8, case.call, at).?, spot.offset);
        try t.expect(spot.expanded);
    }
}

test "rust.names an eager foreign macro gives a procedural macro the call and argument locations" {
    try expectEagerLocations("const S: &str = concat!(provider::emit!(argument));", "provider::emit!");
    try expectEagerLocations(
        \\macro_rules! wrap { ($x:ident) => { concat!(provider::emit!($x)) } }
        \\const S: &str = wrap!(argument);
    , "wrap!");
    try expectEagerLocations(
        \\macro_rules! wrap { ($x:ident) => { concat!(provider::emit!($x)) } }
        \\const S: &str = concat!(wrap!(argument));
    , "wrap!");
    try expectEagerLocations(
        \\macro_rules! pass { ($($t:tt)*) => { $($t)* } }
        \\const S: &str = concat!(pass!(provider::emit!(argument)));
    , "provider::emit!");
}

test "rust.names an eager foreign macro keeps its writer through a captured forwarding name" {
    try expectEagerLocations(
        \\macro_rules! pass { ($($t:tt)*) => { $($t)* } }
        \\macro_rules! wrap { ($p:ident, $x:ident) => { concat!($p!(provider::emit!($x))) } }
        \\const S: &str = wrap!(pass, argument);
    , "wrap!");
    try expectEagerLocations(
        \\macro_rules! pass { ($($t:tt)*) => { $($t)* } }
        \\macro_rules! wrap { ($p:ident, $x:ident) => { $p!(provider::emit!($x)) } }
        \\const S: &str = concat!(wrap!(pass, argument));
    , "wrap!");
    try expectEagerLocations(
        \\macro_rules! pass { ($($t:tt)*) => { $($t)* } }
        \\macro_rules! wrap { ($p:ident, $x:ident) => { $p!(concat!(provider::emit!($x))) } }
        \\const S: &str = wrap!(pass, argument);
    , "wrap!");
    try expectEagerLocations(
        \\macro_rules! pass { ($($t:tt)*) => { $($t)* } }
        \\macro_rules! wrap { ($p:ident, $($t:tt)*) => { concat!($p!($($t)*)) } }
        \\const S: &str = wrap!(pass, provider::emit!(argument));
    , "provider::emit!");
}

test "rust.names an eager foreign macro in a transparent template stands at the template call" {
    try expectEagerLocations(
        \\#[rustc_macro_transparency = "transparent"]
        \\pub macro wrap($x:ident) { provider::emit!($x) }
        \\const S: &str = concat!(wrap!(argument));
    , "wrap!");
}

test "rust.names an eager foreign macro forwarded by a transparent template keeps its location" {
    try expectEagerLocations(
        \\#[rustc_macro_transparency = "transparent"]
        \\pub macro pass($($t:tt)*) { $($t)* }
        \\const S: &str = concat!(pass!(provider::emit!(argument)));
    , "provider::emit!");
    try expectEagerLocations(
        \\#[rustc_macro_transparency = "transparent"]
        \\pub macro pass($($t:tt)*) { $($t)* }
        \\#[rustc_macro_transparency = "transparent"]
        \\pub macro wrap($x:ident) { provider::emit!($x) }
        \\const S: &str = concat!(pass!(wrap!(argument)));
    , "wrap!");
}

test "rust.names an eager foreign macro inside a transparent wrapper of concat stands at the wrapper" {
    try expectEagerLocations(
        \\#[rustc_macro_transparency = "transparent"]
        \\pub macro wrap($x:ident) { concat!(provider::inspect!(crate marker $x)) }
        \\const S: &str = wrap!(argument);
    , "wrap!");
    try expectEagerLocations(
        \\#[rustc_macro_transparency = "transparent"]
        \\pub macro wrap($x:ident) { concat!(provider::emit!($x)) }
        \\const S: &str = wrap!(argument);
    , "wrap!");
    try expectEagerLocations(
        \\#[rustc_macro_transparency = "transparent"]
        \\pub macro pass($($t:tt)*) { $($t)* }
        \\#[rustc_macro_transparency = "transparent"]
        \\pub macro wrap($x:ident) { concat!(pass!(provider::emit!($x))) }
        \\const S: &str = wrap!(argument);
    , "wrap!");
}

fn expectEagerLocations(comptime source: Str, comptime call: Str) !void {
    const provider =
        \\#[proc_macro] pub fn inspect() {}
        \\#[macro_export] macro_rules! emit { ($x:ident) => { crate::inspect!(crate marker $x) } }
    ;
    const caller =
        \\pub use provider::inspect;
        \\#[rustc_builtin_macro(concat)] macro_rules! concat { () => {} }
        \\
    ++ source;
    const Inspector = struct {
        const proc = @import("proc.zig");

        fn run(_: *anyopaque, c: *names.Crate, calls: []const proc.Call, answers: []proc.Answer) !void {
            try t.expectEqual(1, calls.len);
            const input = calls[0].input;
            try t.expectEqual(3, input.last - input.first);
            try t.expectEqual(.root, input.view.origin(input.first).context);
            try t.expectEqual(.root, input.view.origin(input.last - 1).context);
            for ([_]Str{ call, call, "argument" }, input.first..) |want, i| {
                const origin = input.view.origin(@intCast(i));
                const spot = try c.findOrigin(origin) orelse (try c.find(calls[0].at, null)).?;
                try t.expectEqual(mem.find(u8, caller, want).?, spot.offset);
            }
            answers[0] = .{ .tokens = (try @import("tt.zig").lex(c.work, c.symbols, "\"ok\"", .rust2021)).tokens };
        }
    };
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const c = try clientOf(arena.allocator(), provider, caller, .{
        .expander = .{ .context = &arena, .run = Inspector.run },
    });
    try t.expectEqual(0, c.faults().len);
    try t.expectEqualStrings("\"ok\"", c.view(newest(c)).word(0));
}

test "rust.names a refused include leaves the next expansion at its own call" {
    const files = struct {
        fn read(_: mem.Allocator, file: Str) !Str {
            if (mem.eql(u8, file, "x.rs")) return "struct Included;";
            return error.FileNotFound;
        }
    };
    const caller =
        \\#![recursion_limit = "1"]
        \\#[rustc_builtin_macro(include)] macro_rules! include { () => {} }
        \\macro_rules! wrap { () => { include!("x.rs"); } }
        \\macro_rules! fine { () => { pub struct Fresh; } }
        \\wrap!();
        \\fine!();
    ;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const syms = try a.create(names.Symbols);
    try syms.init(a);
    const c = try names.build(a, .{
        .symbols = syms,
        .id = @fromBackingInt(0),
        .name = "caller",
        .file = "main.rs",
        .source = caller,
        .read = files.read,
        .edition = .rust2021,
    });
    try t.expectEqual(1, c.faults().len);
    try t.expectEqual(.recursion_limit, c.faults()[0].code);
    const fresh = c.lookup(c.table.root, .types, try c.intern("Fresh")).?.def;
    const spot = (try c.find(c.row(fresh).place, null)).?;
    try t.expectEqualStrings("main.rs", spot.file);
    try t.expectEqual(mem.find(u8, caller, "fine!()").?, spot.offset);
}

test "rust.names what an old assertion takes from a foreign or transparent macro has places of its own" {
    // Before 2021 the message is given to a macro of `core`, and what that adds goes into the answer of `assert!`.
    const check = "#[rustc_builtin_macro(assert)] pub macro check() {}";
    const old = "#[rustc_diagnostic_item = \"core_panic_2015_macro\"] pub macro old($x:expr) { { let _ = 1; $x } }";
    try expectPastedLocations(check ++ old, "fn f(v: bool) { provider::check!(v, \"message\"); }");
    try expectPastedLocations("", check ++ "#[rustc_macro_transparency = \"transparent\"]" ++ old ++
        "fn f(v: bool) { check!(v, \"message\"); }");
}

fn expectPastedLocations(provider: Str, caller: Str) !void {
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const c = try clientOf(arena.allocator(), provider, caller, .{ .edition = .rust2018 });
    errdefer for (c.faults()) |f| debug.print("{t}: {s}\n", .{ f.code, f.text });
    try t.expectEqual(0, c.faults().len);
    try everyMacroTokenHasPlace(c);
    const buffer = newest(c);
    const view = c.view(buffer);
    const binding = mem.findScalar(@TypeOf(view.tokens.tags[0]), view.tokens.tags, .kw_let) orelse
        return error.MissingBinding;
    try t.expectEqual(buffer, view.origin(@intCast(binding)).span.buffer);
    for (0..view.tokens.tags.len) |i| {
        const span = view.origin(@intCast(i)).span;
        if (span.buffer == buffer) try t.expectEqual(i, span.token);
    }
}

// Every row was run through the pinned rustc.
test "rust.names `line!` in what a macro of another crate adds is the line of its call" {
    const provider = "macro_rules! padding { () => { " ++ @as([400]u8, @splat(',')) ++ " } }" ++
        "#[macro_export] macro_rules! here { () => { crate::line!() } }" ++
        "#[macro_export] macro_rules! pass { ($($t:tt)*) => { $($t)* } }";
    const caller = "#[rustc_builtin_macro(concat)] macro_rules! concat { () => {} } pub(crate) use concat;" ++
        "#[rustc_builtin_macro(line)] macro_rules! line { () => {} } pub(crate) use line;" ++
        "macro_rules! own { () => { line!() } }\n";
    for ([_]struct { call: Str, line: Str }{
        .{ .call = "line!()", .line = "2" },
        .{ .call = "own!()", .line = "2" },
        .{ .call = "provider::here!()", .line = "2" },
        .{ .call = "provider::pass!(\nline!())", .line = "3" },
        .{ .call = "provider::pass!(\nown!())", .line = "3" },
        .{ .call = "provider::pass!(\nprovider::here!())", .line = "3" },
        .{ .call = "concat!(\nline!())", .line = "3" },
    }) |case| {
        errdefer debug.print("{s}\n", .{case.call});
        var arena = heap.ArenaAllocator.init(t.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        const c = try client(a, provider, try mem.concat(a, u8, &.{ caller, "const X: u8 = ", case.call, ";" }));
        errdefer for (c.faults()) |f| debug.print("{t}: {s}\n", .{ f.code, f.text });
        try t.expectEqual(0, c.faults().len);
        const word = c.view(newest(c)).word(0);
        // `concat!` gives a text, and `line!` a number.
        try t.expectEqualStrings(case.line, mem.cutSuffix(u8, word, "u32") orelse mem.trim(u8, word, "\""));
    }
}

test "rust.names the writer of an expression or an item decides whether it can use our extensions" {
    const files = struct {
        fn read(_: mem.Allocator, file: Str) !Str {
            // `main.rs` and `main.bl` share one text, so an include of either name finds it.
            return texts.get(std.fs.path.stem(file)) orelse error.FileNotFound;
        }

        fn build(
            a: mem.Allocator,
            syms: *names.Symbols,
            id: u32,
            name: Str,
            file: Str,
            deps: []const names.Dependency,
        ) !names.Crate {
            const c = try names.build(a, .{
                .symbols = syms,
                .id = @fromBackingInt(id),
                .name = name,
                .file = file,
                .read = read,
                .edition = .rust2024,
                .deps = deps,
            });
            try t.expectEqual(0, c.faults().len);
            return c;
        }

        const dep =
            \\#[macro_export] macro_rules! pair {
            \\    ($left:expr, $right:expr $(,)?) => { pub struct Fragment; };
            \\    ($($tokens:tt)*) => { pub struct Tokens; };
            \\}
            \\#[macro_export] macro_rules! relay {
            \\    ($e:expr) => { $crate::pair!{ $e, 9 } };
            \\    ($($tokens:tt)*) => { pub struct Tokens; };
            \\}
            \\#[macro_export] macro_rules! after {
            \\    ($v:vis $word:ident $($tokens:tt)*) => { $crate::item!{ $v $word $($tokens)* } };
            \\}
            \\#[macro_export] macro_rules! item {
            \\    ($item:item) => { pub struct Fragment; };
            \\    ($($tokens:tt)*) => { pub struct Tokens; };
            \\}
            \\#[macro_export] macro_rules! generated {
            \\    () => { $crate::pair!{ with rate = credit { paid(2) }, 9 } };
            \\}
            \\#[macro_export] macro_rules! make {
            \\    () => { #[macro_export] macro_rules! made { () => { $crate::pair!{ with rate = credit { paid(2) }, 9 } } } };
            \\}
            \\#[macro_export] macro_rules! wrap {
            \\    ($($body:tt)*) => { #[macro_export] macro_rules! wrapped { () => { $($body)* } } };
            \\}
            \\#[rustc_macro_transparency = "transparent"] pub macro clear() {
            \\    $crate::pair!{ with rate = credit { paid(2) }, 9 }
            \\}
        ;
        const include = "#[rustc_builtin_macro(include)] macro_rules! include {()=>{}}";
        const texts = std.StaticStringMap(Str).initComptime(.{
            .{ "lib", dep },
            .{ "beside", "#[path=\"other.bl\"] mod other;" ++ dep },
            .{ "other", "" },
            .{ "middle", "dep::make!(); dep::wrap!{ dep::pair!{ with rate = credit { paid(2) }, 9 } }" },
            .{ "main", "dep::pair!(with rate = credit { paid(2) }, 9,);" },
            .{ "outer", include ++ "include!(\"main.bl\");" },
            .{ "inner", include ++ "include!(\"main.rs\");" },
            .{ "forward", "dep::relay!(with rate = credit { paid(2) });" },
            .{ "after", "dep::after!(type Either = u8 | u16;);" },
            .{ "generated", "dep::generated!();" },
            .{ "made", "middle::made!();" },
            .{ "here", "dep::make!(); made!();" },
            .{ "wrapped", "middle::wrapped!();" },
            .{ "clear", "dep::clear!();" },
        });
    };
    // The writer of the expression or item decides: the caller, or the crate whose macro has it in its template.
    for ([_]struct { lib: Str, middle: Str, caller: Str, fragment: bool }{
        .{ .lib = "lib.rs", .middle = "middle.rs", .caller = "main.rs", .fragment = false },
        .{ .lib = "lib.rs", .middle = "middle.rs", .caller = "main.bl", .fragment = true },
        // What is included has its own writer.
        .{ .lib = "lib.rs", .middle = "middle.rs", .caller = "outer.rs", .fragment = true },
        .{ .lib = "lib.rs", .middle = "middle.rs", .caller = "inner.bl", .fragment = false },
        .{ .lib = "lib.rs", .middle = "middle.rs", .caller = "forward.rs", .fragment = false },
        .{ .lib = "lib.rs", .middle = "middle.rs", .caller = "forward.bl", .fragment = true },
        // The macro writes the invisible group of the visibility, also of none. The item after it is the caller's.
        .{ .lib = "lib.rs", .middle = "middle.rs", .caller = "after.bl", .fragment = true },
        .{ .lib = "lib.rs", .middle = "middle.rs", .caller = "generated.bl", .fragment = false },
        .{ .lib = "lib.bl", .middle = "middle.rs", .caller = "generated.rs", .fragment = true },
        // The buffers of the caller say nothing of the files of the other crate.
        .{ .lib = "beside.rs", .middle = "middle.rs", .caller = "generated.rs", .fragment = false },
        // A macro of `dep` writes the macro that is called, in `middle` or in the caller.
        .{ .lib = "lib.rs", .middle = "middle.bl", .caller = "made.bl", .fragment = false },
        .{ .lib = "lib.bl", .middle = "middle.rs", .caller = "made.rs", .fragment = true },
        .{ .lib = "lib.rs", .middle = "middle.rs", .caller = "here.bl", .fragment = false },
        .{ .lib = "lib.bl", .middle = "middle.rs", .caller = "here.rs", .fragment = true },
        // `middle` gives a macro of `dep` the body of that macro.
        .{ .lib = "lib.rs", .middle = "middle.bl", .caller = "wrapped.rs", .fragment = true },
        .{ .lib = "lib.bl", .middle = "middle.rs", .caller = "wrapped.bl", .fragment = false },
        // The tokens of a transparent macro have the context of the call.
        .{ .lib = "lib.rs", .middle = "middle.rs", .caller = "clear.bl", .fragment = false },
        .{ .lib = "lib.bl", .middle = "middle.rs", .caller = "clear.rs", .fragment = true },
    }) |case| {
        errdefer debug.print("{s} and {s}, called in {s}\n", .{ case.lib, case.middle, case.caller });
        var arena = heap.ArenaAllocator.init(t.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        const syms = try a.create(names.Symbols);
        try syms.init(a);
        const dep = try files.build(a, syms, 0, "dep", case.lib, &.{});
        const lib: names.Dependency = .{ .name = "dep", .crate = &dep };
        const middle = try files.build(a, syms, 1, "middle", case.middle, &.{lib});
        const c = try files.build(
            a,
            syms,
            2,
            "caller",
            case.caller,
            &.{ lib, .{ .name = "middle", .crate = &middle } },
        );
        const expected = if (case.fragment) "Fragment" else "Tokens";
        try t.expect(c.lookup(c.table.root, .types, try c.intern(expected)) != null);
    }
}

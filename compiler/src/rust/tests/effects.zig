const std = @import("std");
const rust = @import("../mod.zig");
const mono = rust.mono;
const header = mono.fixture[0..std.mem.indexOf(u8, mono.fixture, "fn leaf").?];
const entry = "#[unsafe(no_mangle)] pub extern \"C\" fn main()->i32 ";
const leaf = "unsafe extern \"C\" { fn leaf()->i32; } fn bridge()->i32 { unsafe(ffi) {leaf()} } ";
test "rust.ext_effects instances and witnesses" {
    const cases = [_]struct { []const u8, ?[]const u8 }{
        .{ "#[blaze::pure] " ++ entry ++ "{ 3 }", null },
        .{ leaf ++ "#[blaze::noalloc] fn outer()->i32 { bridge() } #[blaze::sans_io] " ++ entry ++ "{ outer() }", "Forbidden effects in 2 function instances\n    alloc in 1, including outer -> bridge -> leaf\n    io in 1, including main -> outer -> bridge -> leaf" },
        .{ leaf ++ "#[blaze::noalloc] " ++ entry ++ "{ bridge() }", "Forbidden effect alloc in main -> bridge -> leaf" },
        .{ leaf ++ "#[blaze::nonblocking] " ++ entry ++ "{ bridge() }", "Forbidden effect block in main -> bridge -> leaf" },
        .{ leaf ++ "#[blaze::nopanic] " ++ entry ++ "{ bridge() }", "Forbidden effect panic in main -> bridge -> leaf" },
        .{ leaf ++ "#[blaze::nopanic(trusted = \"checked\")] fn safe()->i32 { bridge() } #[blaze::nopanic] " ++ entry ++ "{ safe() }", null },
        .{ leaf ++ "#[blaze::nopanic(trusted = r#\"checked\"#,)] fn safe()->i32 { bridge() } #[blaze::noalloc] " ++ entry ++ "{ safe() }", "Forbidden effect alloc in main -> safe -> bridge -> leaf" },
        .{ leaf ++ "#[blaze::pure(trusted = \"unit enums\")] #[blaze::noalloc(trusted = \"inline\")] #[blaze::nopanic(trusted = \"checked\")] #[blaze::nonblocking(trusted = \"local\")] " ++ entry ++ "{ bridge() }", null },
        .{ leaf ++ "#[blaze::sans_io] " ++ entry ++ "{ bridge() }", "Forbidden effect io in main -> bridge -> leaf" },
        .{ leaf ++ entry ++ "/ { alloc } { bridge() }", "Forbidden effect block in main -> bridge -> leaf" },
        .{ "fn f()->i32 {g()} fn g()->i32 {f()} " ++ entry ++ "/ {} { f() }", "Forbidden effect diverge in main -> f" },
        .{ "unsafe extern \"C\" { fn leaf()->i32 / {io}; } " ++ entry ++ "/ {io} {unsafe(ffi) {leaf()}}", null },
        .{ "fn f()->i32 {loop{}} " ++ entry ++ "/ {diverge} { f() }", "Forbidden effect unbounded in main -> f" },
        .{ "fn f()->i32 {g()} fn g()->i32 {f()} " ++ entry ++ "/ {diverge,unbounded} { f() }", null },
        .{ "unsafe extern \"C\" { fn leaf()->i32 / {positions}; } " ++ entry ++ "/ {} {unsafe(ffi) {leaf()}}", "Forbidden effect positions in main -> leaf" },
        .{ "unsafe extern \"C\" { fn leaf()->i32 / {suspend}; } " ++ entry ++ "/ {} {unsafe(ffi) {leaf()}}", "Forbidden effect suspend in main -> leaf" },
        .{ "fn apply(f:pure fn()->i32)->i32 {f()} pure fn g()->i32 {3} #[blaze::nopanic] " ++ entry ++ "{ apply(g) }", null },
        .{ "pure fn g()->i32 { let f: pure fn()->i32 = g; f() } " ++ entry ++ "{ g() }", "Forbidden effect diverge in g" },
        .{ "unsafe extern \"C\" { fn leaf()->i32 / {io}; } pure fn g()->i32 { unsafe(ffi) {leaf()} } fn apply(f:pure fn()->i32)->i32 { f() } " ++ entry ++ "{ apply(g) }", "Forbidden effect io in g -> leaf" },
        .{ "fn apply(f:fn()->i32)->i32 {f()} fn g()->i32 {3} #[blaze::nopanic] " ++ entry ++ "{ apply(g) }", "Forbidden effect panic in main -> apply" },
    };
    for (cases) |case| {
        var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        var out: mono.Product = .{};
        const src = try std.mem.concat(a, u8, &.{ header, case[0] });
        const result = if (std.mem.indexOf(u8, src, "/ {") != null) rust.compile.singleEdition(a, src, null, &out, .blaze) else rust.compile.single(a, src, null, &out);
        errdefer std.debug.print("{s} {s}\n", .{ case[0], out.fault orelse "" });
        if (case[1]) |expected| {
            try std.testing.expectError(error.EffectViolation, result);
            try std.testing.expectEqualStrings(expected, out.fault.?);
        } else try result;
    }
}

test "rust.ext_effects trust requires one nonblank reason" {
    for ([_][]const u8{ "", "trusted = \"\"", "trusted = \"\\n\\u{2003}\"", "trusted = \"invalid\\q\"", "trusted = \"\\x80\"", "trusted = \"\\u{0000041}\"", "trusted = 1", "trusted = \"why\", other = \"no\"", "reason = \"why\"" }) |args| {
        var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        var out: mono.Product = .{};
        const src = try std.mem.concat(a, u8, &.{ "#![feature(no_core)] #![no_core] #[blaze::pure(", args, ")] fn f() {}" });
        var s = try @import("../session.zig").Session.init(a, &.{});
        const c = try rust.compile.add(&s, src, &out, .rust2024, &.{});
        var db = try s.queries(1);
        var q = db.worker(a, 0);
        try std.testing.expectError(error.InvalidEffectArguments, q.marks(c.children(c.rootModule().?)[0]));
    }
}

test "rust.ext_effects trust splits a recursive component for only the promised effect" {
    const row = @import("../effect.zig");
    const graph = @import("../mono/effects/graph.zig");
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const panic = row.bit(.panic);
    const alloc = row.bit(.alloc);
    // 0 -> 1 -> 2 -> 1, 0 -> 3 -> 4 -> 2. Only the second path carries panic.
    const starts = [_]usize{ 0, 2, 3, 4, 5, 6 };
    const edges = [_]u32{ 1, 3, 2, 1, 4, 2 };
    const trusted = [_]row.Row{ 0, panic, 0, 0, 0 };
    var local = [_]row.Row{ 0, 0, panic | alloc, 0, 0 };
    const rows = try graph.solve(row.Row, a, &starts, &edges, &local, row.cycle, &trusted);
    const both = panic | alloc | row.cycle;
    try std.testing.expectEqualSlices(row.Row, &.{ both, alloc | row.cycle, both, both, both }, rows);
    try std.testing.expectEqualSlices(u32, &.{ 0, 3, 4, 2 }, try graph.witness(a, &starts, &edges, &local, 0, panic, &trusted));
}

test "rust.ext_effects all three-function graphs agree with transitive closure" {
    const row = @import("../effect.zig");
    const graph = @import("../mono/effects/graph.zig");
    for (0..512) |pattern| {
        var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
        defer arena.deinit();
        var edges: [9]u32 = undefined;
        var starts: [4]usize = undefined;
        var reach: [3][3]bool = undefined;
        var n: usize = 0;
        for (0..3) |i| {
            starts[i] = n;
            for (0..3) |j| {
                reach[i][j] = pattern & (@as(usize, 1) << @intCast(3 * i + j)) != 0;
                if (!reach[i][j]) continue;
                edges[n] = @intCast(j);
                n += 1;
            }
        }
        starts[3] = n;
        for (0..3) |k| for (0..3) |i| for (0..3) |j| {
            reach[i][j] = reach[i][j] or (reach[i][k] and reach[k][j]);
        };
        const seeds = [_]row.Row{ row.bit(.io), row.bit(.alloc), row.bit(.panic) };
        var local = seeds;
        const actual = try graph.settle(@import("../effect.zig").Row, arena.allocator(), &starts, edges[0..n], &local, @import("../effect.zig").cycle);
        for (0..3) |i| {
            var expected = seeds[i];
            for (0..3) |j| if (reach[i][j]) {
                expected |= seeds[j];
                if (reach[j][j]) expected |= row.cycle;
            };
            try std.testing.expectEqual(expected, actual[i]);
        }
    }
}

test "rust.ext_effects bounds assertions include the panic handler's foreign calls" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var out: mono.Product = .{};
    const src = try std.mem.replaceOwned(u8, a, mono.bounds_fixture, "fn get(", "#[blaze::noalloc] fn get(");
    try std.testing.expectError(error.EffectViolation, rust.compile.single(a, src, null, &out));
    try std.testing.expectEqualStrings("Forbidden effect alloc in get -> <bounds> -> failed -> exit", out.fault.?);
}

test "rust.ext_effects the generated test runner can report results in a sans_io crate" {
    const fixture = struct {
        fn read(_: std.mem.Allocator, file: []const u8) ![]const u8 {
            return if (std.mem.eql(u8, file, "test")) @import("../names/builtin/harness.zig").test_library else "#![blaze::sans_io] fn user() {}";
        }
    };
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var s = try rust.session.Session.init(a, &.{});
    const lib = try s.add(.{ .id = @fromBackingInt(0), .symbols = s.symbols, .edition = .rust2024, .name = "test", .file = "test", .read = fixture.read });
    const c = try s.add(.{ .id = @fromBackingInt(1), .symbols = s.symbols, .edition = .blaze, .name = "client", .file = "client", .read = fixture.read, .libraries = &.{lib}, .harness = true });
    var db = try s.queries(1);
    var q = db.worker(a, 0);
    const effects = @import("../items/effects.zig");
    const row = @import("../effect.zig");
    try std.testing.expect(c.harness != rust.ids.Def.none);
    try std.testing.expectEqual(row.all, try effects.declared(&q, c.harness, false));
    const user = c.children(c.rootModule().?)[0];
    try std.testing.expectEqual(@as(row.Row, 0), (try effects.declared(&q, user, false)) & row.bit(.io));
}

test "rust.ext_effects virtual calls require the contract on every entry" {
    const head = mono.virtual_fixture[0..std.mem.indexOf(u8, mono.virtual_fixture, "trait Get").?];
    const tail = mono.virtual_fixture[std.mem.indexOf(u8, mono.virtual_fixture, "#[lang=\"legacy_receiver\"]").?..];
    for ([_][]const u8{ "37", "unsafe(ffi) { leaf() }" }, 0..) |body, i| {
        var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        const src = try std.mem.concat(a, u8, &.{
            head,                                                                                                        leaf,
            "trait Get: 'static { #[blaze::sans_io] fn get(&self) -> i32; } impl Get for i32 { fn get(&self) -> i32 { ", body,
            " } } #[blaze::sans_io] fn call(x:&dyn Get)->i32 { x.get() } ",                                              entry,
            "{ call(&3i32) } ",                                                                                          tail,
        });
        var out: mono.Product = .{};
        const result = rust.compile.single(a, src, null, &out);
        if (i == 0) try result else {
            try std.testing.expectError(error.EffectViolation, result);
            try std.testing.expectEqualStrings("Forbidden effect io in get -> leaf", out.fault.?);
        }
    }
}

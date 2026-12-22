const std = @import("std");
const rust = @import("../../mod.zig");
const mono = rust.mono;
const header = mono.fixture[0..std.mem.indexOf(u8, mono.fixture, "fn leaf").?];
const entry = "#[unsafe(no_mangle)] pub extern \"C\" fn main()->i32 ";
const leaf = "unsafe extern \"C\" { fn leaf()->i32; } fn bridge()->i32 { unsafe(ffi) {leaf()} } ";
test "rust.ext_effects instances and witnesses" {
    const cases = [_]struct { []const u8, ?[]const u8 }{
        .{ "#[blaze::pure] " ++ entry ++ "{ 3 }", null },
        .{ leaf ++ "#[blaze::noalloc] " ++ entry ++ "{ bridge() }", "Forbidden effect alloc in main -> bridge -> leaf" },
        .{ leaf ++ "#[blaze::nonblocking] " ++ entry ++ "{ bridge() }", "Forbidden effect block in main -> bridge -> leaf" },
        .{ leaf ++ "#[blaze::nopanic] " ++ entry ++ "{ bridge() }", "Forbidden effect panic in main -> bridge -> leaf" },
        .{ leaf ++ "#[blaze::sans_io] " ++ entry ++ "{ bridge() }", "Forbidden effect io in main -> bridge -> leaf" },
        .{ leaf ++ entry ++ "/ { alloc } { bridge() }", "Forbidden effect block in main -> bridge -> leaf" },
        .{ "fn f()->i32 {g()} fn g()->i32 {f()} " ++ entry ++ "/ {} { f() }", "Forbidden effect diverge in main -> f" },
        .{ "unsafe extern \"C\" { fn leaf()->i32 / {io}; } " ++ entry ++ "/ {io} {unsafe(ffi) {leaf()}}", null },
        .{ "fn f()->i32 {loop{}} " ++ entry ++ "/ {diverge} { f() }", "Forbidden effect unbounded in main -> f" },
        .{ "fn f()->i32 {g()} fn g()->i32 {f()} " ++ entry ++ "/ {diverge,unbounded} { f() }", null },
        .{ "unsafe extern \"C\" { fn leaf()->i32 / {positions}; } " ++ entry ++ "/ {} {unsafe(ffi) {leaf()}}", "Forbidden effect positions in main -> leaf" },
        .{ "unsafe extern \"C\" { fn leaf()->i32 / {suspend}; } " ++ entry ++ "/ {} {unsafe(ffi) {leaf()}}", "Forbidden effect suspend in main -> leaf" },
        .{ "fn apply(f:fn()->i32)->i32 {f()} fn g()->i32 {3} #[blaze::nopanic] " ++ entry ++ "{ apply(g) }", "Forbidden effect panic in main -> apply" },
    };
    for (cases) |case| {
        var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        var out: mono.Product = .{};
        const src = try std.mem.concat(a, u8, &.{ header, case[0] });
        const result = if (std.mem.indexOf(u8, src, "/ {") != null) mono.singleEdition(a, src, null, &out, .blaze) else mono.single(a, src, null, &out);
        errdefer std.debug.print("{s} {s}\n", .{ case[0], out.fault orelse "" });
        if (case[1]) |expected| {
            try std.testing.expectError(error.EffectViolation, result);
            try std.testing.expectEqualStrings(expected, out.fault.?);
        } else result catch |err| {
            // Effects are settled by then: only this host class can call a foreign function through a pointer.
            const builtin = @import("builtin");
            if (err != error.GapForeignTarget or (builtin.os.tag == .macos and builtin.cpu.arch == .aarch64)) return err;
        };
    }
}

test "rust.ext_effects all three-function graphs agree with transitive closure" {
    const row = @import("row.zig");
    const graph = @import("graph.zig");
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
        const actual = try graph.settle(arena.allocator(), &starts, edges[0..n], &local);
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
    try std.testing.expectError(error.EffectViolation, mono.single(a, src, null, &out));
    try std.testing.expectEqualStrings("Forbidden effect alloc in get -> <bounds> -> failed -> exit", out.fault.?);
}

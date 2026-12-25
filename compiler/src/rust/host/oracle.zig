const std = @import("std");
const c = @import("client.zig");
const b = @import("bridge.zig");
const Server = @import("server.zig").Server;

fn now() u64 {
    var t: std.c.timespec = undefined;
    if (std.c.clock_gettime(.MONOTONIC, &t) != 0) unreachable;
    return @as(u64, @intCast(t.sec)) * std.time.ns_per_s + @as(u64, @intCast(t.nsec));
}

export fn exercise(
    single: c.Client,
    pair: c.Client,
    generate: c.Client,
    pair_generate: c.Client,
    data: [*]const u8,
    len: usize,
) callconv(.c) c_int {
    run(single, pair, generate, pair_generate, data[0..len]) catch |err| {
        std.debug.print("oracle {s}\n", .{@errorName(err)});
        return 1;
    };
    return 0;
}

fn run(single: c.Client, pair: c.Client, generate: c.Client, pair_generate: c.Client, packet: []const u8) !void {
    const span: b.Span = @fromBackingInt(1);
    const n = 100000;
    for (0..6) |i| {
        var arena = std.heap.ArenaAllocator.init(std.heap.page_allocator);
        defer arena.deinit();
        const a = arena.allocator();
        var s = Server{
            .a = a,
            .lists = a,
            .spans = &.{.{
                .start = 0,
                .end = 1,
                .file = "input",
                .local = null,
                .parent = null,
                .source = span,
                .line = 1,
                .column = 1,
                .context = 0,
            }},
        };
        const scratch = try a.alloc(u8, 4 << 20);
        if (i == 5) {
            var statics: @import("statics.zig").Statics = try .of(a, @ptrCast(&exercise));
            const frame = try @import("batch.zig").serve(
                a,
                std.heap.c_allocator,
                &.{ .{ .entry = generate, .attribute = false }, .{ .entry = pair_generate, .attribute = true } },
                packet,
                null,
                &statics,
                quiet,
            );
            if (std.c.write(1, frame.ptr, frame.len) != frame.len) return error.WriteFailed;
            return;
        }
        const trees = try a.alloc(b.Tree, n);
        @memset(trees, .{ .punct = .{ .ch = '+', .joint = false, .span = span } });
        const input = try s.input(trees);
        const inputs = [_]b.Stream{ try s.input(&.{}), input };
        const start = now();
        const answer = try c.expand(
            &s,
            if (i % 2 == 0) single else pair,
            scratch,
            @splat(span),
            inputs[if (i % 2 == 0) @as(usize, 1) else 0..],
        );
        const elapsed = now() - start;
        const output = switch (answer) {
            .stream => |id| id orelse return error.EmptyExpansion,
            .panicked => return error.MacroPanicked,
            .failed => |err| return err,
        };
        const result = try s.finish(output);
        if (result.len != n + 2) return error.WrongTokenCount;
        if (s.diagnostics.items.len != 2 or
            s.diagnostics.items[1].parent != 0 or
            s.diagnostics.items[0].level != .warning)
        {
            return error.WrongDiagnostic;
        }
        if (result[n] != .ident or !std.mem.eql(u8, result[n].ident.symbol, "generated")) return error.WrongIdentifier;
        if (result[n + 1] != .literal or
            !std.mem.eql(u8, result[n + 1].literal.symbol, "42") or
            !std.mem.eql(u8, result[n + 1].literal.suffix orelse "", "u32"))
        {
            return error.WrongLiteral;
        }
        for (result[0..n]) |tree| {
            if (tree != .punct or !std.meta.eql(tree.punct, trees[0].punct)) return error.WrongToken;
        }
        std.debug.print("{d} tokens {d} ns\n", .{ n, elapsed });
    }
}

fn quiet() void {}

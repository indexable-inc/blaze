//! zig build test-live-host. The only calls into fixture code are in the sandbox.
const std = @import("std");
const Client = @import("project/live_client.zig").Client;
const expect = std.testing.expect;
const equal = std.testing.expectEqualStrings;

pub fn main(init: std.process.Init) !void {
    const a = init.arena.allocator();
    const args = try init.minimal.args.toSlice(a);
    const blaze = args[1];
    var paths: [15][]const u8 = undefined;
    for (&paths, args[2..]) |*path, arg| path.* = arg;
    for ([_]bool{ true, false }) |quit| {
        var client = try Client.start(a, init.io, .{ .package = null, .read = &paths }, blaze);
        const checked = exercise(&client, &paths, quit);
        const code = try client.close();
        try checked;
        try expect(code == 0);
    }
}

fn exercise(client: *Client, paths: []const []const u8, quit: bool) !void {
    const first = try client.run(paths[0], &.{.{ .id = 0, .size = 16, .alignment = 64 }}, .{});
    try expect(first.status == .ok);
    try equal("A", first.shown);
    try equal("log", first.output);
    if (quit) {
        try expect((try client.run(paths[1], &.{.{ .id = 1, .size = 8, .alignment = 8 }}, .{})).status == .panic_cell);
        try expect((try client.run(paths[2], &.{}, .{})).status == .crash);
        try expect((try client.run(paths[3], &.{}, .{ .cpu_ms = 100 })).status == .cpu);
        try expect((try client.run(paths[4], &.{}, .{ .output = 2 })).status == .output_limit);
        const state = try client.state();
        try expect(state.status == .ok and state.depth == 1 and state.slots.len == 1);
        try expect(state.slots[0].size == 16 and state.slots[0].alignment == 64);
    }
    for (paths[5..14], "BCDEFGHIJ") |path, value| {
        const next = try client.run(path, &.{}, .{});
        try expect(next.status == .ok);
        try equal(&.{value}, next.shown);
        try equal("log", next.output);
    }
    // EOF with a full history must also let close reap the host.
    if (!quit) return;
    try expect((try client.state()).depth == 8);
    for (0..2) |_| try expect((try client.undo()).status == .ok);
    const branch = try client.run(paths[14], &.{}, .{});
    try expect(branch.status == .ok);
    try equal("I", branch.shown);
    for (0..7) |_| try expect((try client.undo()).status == .ok);
    try expect((try client.undo()).status == .empty);
    try expect((try client.quit()).status == .ok);
}

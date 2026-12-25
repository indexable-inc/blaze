//! The compiler's side of procedural macros, as a library that a compiled
//! macro program opens inside its sandbox. See src/rust/host/README.md.
const std = @import("std");
const os = @import("fast/os_fast.zig");
const batch = @import("rust/host/batch.zig");
const text = @import("rust/host/bridge.zig").text;
const c = std.c;
const heap = std.heap;
/// `Store.bring` looks for it.
export const blaze_macro_bridge: [text.len]u8 = text.*;
const Entry = extern struct { client: @FieldType(batch.Registration, "entry"), attribute: u8 };

/// What macro_program.rs calls. No other thread runs yet.
export fn blaze_macro_run(entries: [*]const Entry, count: usize) callconv(.c) c_int {
    const packet = take() catch |err| {
        std.debug.print("macro packet: {t}\n", .{err});
        return 71;
    };
    serve(entries[0..count], packet) catch |err| {
        std.debug.print("macro {t}\n", .{err});
        return 1;
    };
    return 0;
}

fn take() ![]const u8 {
    const a = heap.c_allocator;
    const out = c.getenv("OUT_DIR") orelse return error.MissingOutput;
    const file = c.open(try std.fmt.allocPrintSentinel(a, "{s}/requests", .{out}, 0), .{ .CLOEXEC = true });
    if (file < 0) return error.PacketNotOpened;
    defer _ = c.close(file);
    var packet: std.ArrayList(u8) = .empty;
    while (true) {
        try packet.ensureUnusedCapacity(a, 1 << 16);
        const room = packet.unusedCapacitySlice();
        const n = c.read(file, room.ptr, room.len);
        if (n < 0) return error.PacketNotRead;
        if (n == 0) break;
        packet.items.len += @intCast(n);
    }
    // OUT_DIR held the packet. A macro shall see that of the crate that calls it, if any, and nothing of ours.
    const caller = c.getenv("BLAZE_MACRO_OUT");
    if ((if (caller) |dir| os.setenv("OUT_DIR", dir, 1) else os.unsetenv("OUT_DIR")) != 0) return error.Environment;
    for ([_][*:0]const u8{ "BLAZE_MACRO_OUT", "BLAZE_MACRO_HOST", "BLAZE_MACRO_AGAIN" }) |name| {
        if (os.unsetenv(name) != 0) return error.Environment;
    }
    return packet.items;
}

/// Copies the last refused path, if any, and forgets it. On Linux only the supervisor knows it.
const refused: ?batch.Refused = if (@import("builtin").os.tag == .macos)
    @extern(batch.Refused, .{ .name = "blaze_macro_refused" })
else
    null;

fn serve(entries: []const Entry, packet: []const u8) !void {
    // What a macro prints goes to the messages: the compiler reads only answers from descriptor 1.
    const answers = c.dup(1);
    if (answers < 0 or c.dup2(2, 1) < 0) return error.OutputUnavailable;
    var arena = heap.ArenaAllocator.init(heap.c_allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const registry = try a.alloc(batch.Registration, entries.len);
    for (registry, entries) |*r, e| r.* = .{ .entry = e.client, .attribute = e.attribute != 0 };
    var statics: @import("rust/host/statics.zig").Statics = try .of(a, entries.ptr);
    var rest: []const u8 = try batch.serve(a, heap.c_allocator, registry, packet, refused, &statics, quiet);
    while (rest.len != 0) {
        const n = c.write(answers, rest.ptr, rest.len);
        if (n <= 0) return error.WriteFailed;
        rest = rest[@intCast(n)..];
    }
}

/// Macros often panic on no tokens, which says nothing to anybody.
fn quiet() void {
    _ = c.close(1);
    _ = c.close(2);
}

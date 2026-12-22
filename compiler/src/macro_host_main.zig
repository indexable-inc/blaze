//! The compiler's side of procedural macros, as a library that a compiled
//! macro program opens inside its sandbox. See src/rust/host/README.md.
const std = @import("std");
const batch = @import("rust/host/batch.zig");
const text = @import("rust/host/bridge.zig").text;
/// `Store.bring` looks for it.
export const blaze_macro_bridge: [text.len]u8 = text.*;
const Entry = extern struct { client: @FieldType(batch.Registration, "entry"), attribute: u8 };

/// `blaze_macro_run` in macro_parents.c, which programs look up, calls it with the packet that it read.
export fn blaze_macro_answer(entries: [*]const Entry, count: usize, packet: [*]const u8, len: usize, refused: batch.Refused) callconv(.c) c_int {
    serve(entries[0..count], packet[0..len], refused) catch |err| {
        std.debug.print("macro {s}\n", .{@errorName(err)});
        return 1;
    };
    return 0;
}

fn serve(entries: []const Entry, packet: []const u8, refused: batch.Refused) !void {
    // What a macro prints goes to the messages: the compiler reads only answers from descriptor 1.
    const answers = std.c.dup(1);
    if (answers < 0 or std.c.dup2(2, 1) < 0) return error.OutputUnavailable;
    var arena = std.heap.ArenaAllocator.init(std.heap.c_allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const registry = try a.alloc(batch.Registration, entries.len);
    for (registry, entries) |*r, e| r.* = .{ .entry = e.client, .attribute = e.attribute != 0 };
    var statics: @import("rust/host/statics.zig").Statics = try .of(a, entries.ptr);
    var rest: []const u8 = try batch.serve(a, std.heap.c_allocator, registry, packet, refused, &statics, quiet);
    while (rest.len != 0) {
        const n = std.c.write(answers, rest.ptr, rest.len);
        if (n <= 0) return error.WriteFailed;
        rest = rest[@intCast(n)..];
    }
}

/// Macros often panic on no tokens, which says nothing to anybody.
fn quiet() void {
    _ = std.c.close(1);
    _ = std.c.close(2);
}

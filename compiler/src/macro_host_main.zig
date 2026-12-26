//! The compiler's side of procedural macros, as a library that a compiled
//! macro program opens inside its sandbox. See src/rust/host/README.md.
const std = @import("std");
const builtin = @import("builtin");
const os = @import("fast/os_fast.zig");
const batch = @import("rust/host/batch.zig");
const bridge = @import("rust/host/bridge.zig");
const text = bridge.text;
const c = std.c;
const heap = std.heap;
const unicode = std.unicode;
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
    if (builtin.os.tag == .windows) return takeWindows();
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

fn getEnvW(a: std.mem.Allocator, comptime name: []const u8) !?[:0]u16 {
    const key = comptime unicode.utf8ToUtf16LeStringLiteral(name);
    const needed = os.Win.GetEnvironmentVariableW(key, null, 0);
    if (needed == 0) return null;
    const buf = try a.allocSentinel(u16, needed - 1, 0);
    const got = os.Win.GetEnvironmentVariableW(key, buf.ptr, needed);
    if (got == 0 or got >= needed) return null;
    return buf;
}

fn takeWindows() ![]const u8 {
    const W = std.os.windows;
    const a = heap.c_allocator;
    const out_w = (try getEnvW(a, "OUT_DIR")) orelse return error.MissingOutput;
    const out = try unicode.wtf16LeToWtf8Alloc(a, out_w);
    const path = try std.fs.path.join(a, &.{ out, "requests" });
    const path_w = try unicode.wtf8ToWtf16LeAllocZ(a, path);
    // GENERIC_READ (0x80000000), FILE_SHARE_ALL (7), OPEN_EXISTING (3)
    const file = os.Win.CreateFileW(path_w, 0x80000000, 7, null, 3, 0, null) orelse return error.PacketNotOpened;
    if (file == W.INVALID_HANDLE_VALUE) return error.PacketNotOpened;
    defer _ = os.Win.CloseHandle(file);
    var packet: std.ArrayList(u8) = .empty;
    // Terminates: each read appends at least 1 byte and stops at EOF or `bridge.most_message`.
    while (packet.items.len < bridge.most_message) {
        try packet.ensureUnusedCapacity(a, 1 << 16);
        const room = packet.unusedCapacitySlice();
        const want: u32 = @intCast(@min(room.len, bridge.most_message - packet.items.len, std.math.maxInt(u32)));
        var n: u32 = 0;
        if (os.Win.ReadFile(file, room.ptr, want, &n, null) == .FALSE) return error.PacketNotRead;
        if (n == 0) break;
        packet.items.len += n;
    } else {
        var extra: [1]u8 = undefined;
        var n: u32 = 0;
        if (os.Win.ReadFile(file, &extra, 1, &n, null) == .FALSE) return error.PacketNotRead;
        if (n != 0) return error.PacketTooLarge;
    }
    const caller = try getEnvW(a, "BLAZE_MACRO_OUT");
    if (os.Win.SetEnvironmentVariableW(
        unicode.utf8ToUtf16LeStringLiteral("OUT_DIR"),
        if (caller) |dir| dir.ptr else null,
    ) == .FALSE) return error.Environment;
    for ([_][:0]const u16{
        unicode.utf8ToUtf16LeStringLiteral("BLAZE_MACRO_OUT"),
        unicode.utf8ToUtf16LeStringLiteral("BLAZE_MACRO_HOST"),
        unicode.utf8ToUtf16LeStringLiteral("BLAZE_MACRO_AGAIN"),
    }) |name| {
        if (os.Win.SetEnvironmentVariableW(name, null) == .FALSE) return error.Environment;
    }
    return packet.items;
}

/// Copies the last refused path, if any, and forgets it. On Linux only the supervisor knows it.
const refused: ?batch.Refused = if (builtin.os.tag == .macos)
    @extern(batch.Refused, .{ .name = "blaze_macro_refused" })
else
    null;

fn serve(entries: []const Entry, packet: []const u8) !void {
    if (builtin.os.tag == .windows) return serveWindows(entries, packet);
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

fn serveWindows(entries: []const Entry, packet: []const u8) !void {
    const W = std.os.windows;
    const std_out = os.Win.GetStdHandle(0xFFFFFFF5) orelse return error.OutputUnavailable; // STD_OUTPUT_HANDLE
    const std_err = os.Win.GetStdHandle(0xFFFFFFF4) orelse return error.OutputUnavailable; // STD_ERROR_HANDLE
    if (std_out == W.INVALID_HANDLE_VALUE or std_err == W.INVALID_HANDLE_VALUE) return error.OutputUnavailable;
    var answers: ?W.HANDLE = null;
    // DUPLICATE_SAME_ACCESS (2)
    if (os.Win.DuplicateHandle(
        os.Win.GetCurrentProcess(),
        std_out,
        os.Win.GetCurrentProcess(),
        &answers,
        0,
        .FALSE,
        2,
    ) == .FALSE) return error.OutputUnavailable;
    defer _ = os.Win.CloseHandle(answers.?);
    if (os.Win.SetStdHandle(0xFFFFFFF5, std_err) == .FALSE) return error.OutputUnavailable;
    var arena = heap.ArenaAllocator.init(heap.c_allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const registry = try a.alloc(batch.Registration, entries.len);
    for (registry, entries) |*r, e| r.* = .{ .entry = e.client, .attribute = e.attribute != 0 };
    var statics: @import("rust/host/statics.zig").Statics = try .of(a, entries.ptr);
    var rest: []const u8 = try batch.serve(a, heap.c_allocator, registry, packet, refused, &statics, quiet);
    while (rest.len != 0) {
        var n: u32 = 0;
        const chunk: u32 = @intCast(@min(rest.len, std.math.maxInt(u32)));
        if (os.Win.WriteFile(answers.?, rest.ptr, chunk, &n, null) == .FALSE or n == 0) return error.WriteFailed;
        rest = rest[n..];
    }
}

/// Macros often panic on no tokens, which says nothing to anybody.
/// `batch.serve` skips `quiet` and `statics.judge` on Windows until SEH unwinding lands.
fn quiet() void {
    if (builtin.os.tag == .windows) return;
    _ = c.close(1);
    _ = c.close(2);
}

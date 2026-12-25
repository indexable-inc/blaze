//! Decode the private report trailer written by the session report.
//! No byte of stdout or stderr is ever passed here.
const std = @import("std");
const events = @import("../project/events.zig");
const S = []const u8;

fn size(bytes: S) !usize {
    for (bytes) |b| if (!std.ascii.isHex(b)) return error.HostFrame;
    return std.fmt.parseInt(u32, bytes, 16) catch return error.HostFrame;
}

pub fn decode(a: std.mem.Allocator, shown: S, dest: *std.ArrayList(events.What)) !S {
    // A signal can kill the guest before it returns any report.
    if (shown.len == 0) return shown;
    if (shown.len < 8) return error.HostFrame;
    const end = shown.len - 8;
    const n = try size(shown[end..]);
    if (n > end) return error.HostFrame;
    var rest = shown[end - n .. end];
    const saved = dest.items.len;
    errdefer dest.shrinkRetainingCapacity(saved);
    while (rest.len != 0) {
        if (rest.len < 17) return error.HostFrame;
        const refused = std.ascii.isUpper(rest[0]);
        const act: events.Act = switch (std.ascii.toLower(rest[0])) {
            'r' => .Read,
            'w' => .Write,
            'c' => .Create,
            'd' => .Remove,
            'n' => .Connect,
            'l' => .Listen,
            'e' => .Env,
            's' => .Start,
            else => return error.HostFrame,
        };
        const target = try size(rest[1..9]);
        const grant = try size(rest[9..17]);
        if (!refused and grant != 0) return error.HostFrame;
        rest = rest[17..];
        if (target > rest.len or grant > rest.len - target) return error.HostFrame;
        if (!std.unicode.utf8ValidateSlice(rest[0..target]) or
            !std.unicode.utf8ValidateSlice(rest[target..][0..grant]))
        {
            return error.HostFrame;
        }
        const touch: events.Touch = .{ .act = act, .target = try a.dupe(u8, rest[0..target]) };
        try dest.append(
            a,
            if (!refused)
                .{ .Touched = touch }
            else
                .{ .Refused = .{ .touch = touch, .grant = try a.dupe(u8, rest[target..][0..grant]) } },
        );
        rest = rest[target + grant ..];
    }
    return shown[0 .. end - n];
}

test "live effects preserve computed targets and reject a torn trailer" {
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var events_out: std.ArrayList(events.What) = .empty;
    const read = "r0000000300000000a\nb";
    const denied = "E0000000400000008HOMEenv=HOME";
    const payload = "PermissionDenied";
    try t.expectEqualStrings(payload, try decode(a, payload ++ read ++ denied ++ "00000031", &events_out));
    try t.expectEqualStrings("a\nb", events_out.items[0].Touched.target);
    try t.expectEqualStrings("env=HOME", events_out.items[1].Refused.grant);
    try t.expectError(error.HostFrame, decode(a, read ++ "e00000015", &events_out));
    try t.expectEqual(2, events_out.items.len);
    _ = try decode(a, "S0000000200000000ls00000013", &events_out);
    try t.expectEqual(events.Act.Start, events_out.items[2].Refused.touch.act);
    try t.expectEqualStrings("", events_out.items[2].Refused.grant);
}

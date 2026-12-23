//! Session policy over fixes already tried by the project checker.
const std = @import("std");
const check = @import("../rust/check.zig");
const A = std.mem.Allocator;
const S = []const u8;
const Mode = enum { auto, ask, off, on };
const Spec = struct { name: S, default: Mode, help: S, producer: ?@FieldType(check.Fix, "producer") };
const table = [_]Spec{
    .{ .name = "imports", .default = .auto, .help = "Use the only item with the missing name", .producer = .imports },
    .{ .name = "question", .default = .auto, .help = "Add ? to use the value of a Result or Option", .producer = .question },
    .{ .name = "wrap", .default = .auto, .help = "Wrap the last value in Ok or Some", .producer = .wrap },
    .{ .name = "borrow", .default = .auto, .help = "Use the only argument mode that fits", .producer = .borrow },
    .{ .name = "clone", .default = .auto, .help = "Copy a moved or borrowed value and report its size", .producer = .clone },
    .{ .name = "fix", .default = .ask, .help = "Choose among items or other tried fixes", .producer = .other },
    .{ .name = "say", .default = .on, .help = "Print the did line", .producer = null },
};
pub const usage = blk: {
    var names: S = "behavior names:";
    for (table) |entry| names = names ++ " " ++ entry.name;
    break :blk names ++ ". Values: auto, ask, off (say: on, off)";
};
fn eq(x: S, y: S) bool {
    return std.mem.eql(u8, x, y);
}
fn index(name: S) ?usize {
    for (table, 0..) |entry, i| if (eq(entry.name, name)) return i;
    return null;
}
const Settings = [table.len]Mode;
const defaults = blk: {
    var modes: Settings = undefined;
    for (table, 0..) |entry, i| modes[i] = entry.default;
    break :blk modes;
};
pub const Did = struct { name: S, edit: S };
pub const Choice = struct { text: S, did: []const Did };
pub const Record = struct {
    declarations: S = "",
    modes: Settings = defaults,
    pending: []const Choice = &.{},
    last: ?Choice = null,

    pub fn load(a: A, bytes: S) !Record {
        if (!std.mem.startsWith(u8, bytes, "{")) return .{ .declarations = bytes };
        return std.json.parseFromSliceLeaky(Record, a, bytes, .{});
    }
    pub fn save(self: Record, a: A) !S {
        const bytes = try std.json.Stringify.valueAlloc(a, self, .{});
        if (bytes.len > 64 << 20) return error.SessionTooLarge;
        return bytes;
    }
    pub fn set(self: *Record, spec: S) bool {
        const pos = std.mem.indexOfScalar(u8, spec, '=') orelse return false;
        const i = index(std.mem.trim(u8, spec[0..pos], " \t")) orelse return false;
        const value = std.mem.trim(u8, spec[pos + 1 ..], " \t");
        for ([_]Mode{ .auto, .ask, .off, .on }) |mode| {
            if (!eq(value, @tagName(mode))) continue;
            if (mode != .off and (table[i].producer == null) != (mode == .on)) return false;
            self.modes[i] = mode;
            return true;
        }
        return false;
    }
    pub fn show(self: *Record, a: A, text: S) !?S {
        var only: ?usize = null;
        if (std.mem.cutPrefix(u8, text, "behavior.")) |spec| {
            const end = std.mem.indexOfScalar(u8, spec, '=') orelse spec.len;
            only = index(std.mem.trim(u8, spec[0..end], " \t")) orelse return error.InvalidBehavior;
            if (end != spec.len and !self.set(spec)) return error.InvalidBehavior;
        } else if (!eq(text, "behavior")) return null;
        var out = std.Io.Writer.Allocating.init(a);
        for (table, 0..) |entry, i| {
            if (only != null and i != only.?) continue;
            try out.writer.print("{s} = {s}  {s}\n", .{ entry.name, @tagName(self.modes[i]), entry.help });
        }
        return out.written();
    }
    pub fn say(self: Record) bool {
        return self.modes[index("say").?] == .on;
    }
    pub fn take(self: *Record, text: S) ?Choice {
        const pending = self.pending;
        self.pending = &.{};
        if (pending.len == 1 and eq(text, "yes")) return pending[0];
        if (text.len != 1 or text[0] < 'a' or text[0] - 'a' >= pending.len) return null;
        return pending[text[0] - 'a'];
    }
};
pub fn valid(spec: S) bool {
    var r: Record = .{};
    return r.set(spec);
}

test "behavior settings and pending edits survive a session" {
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var r = try Record.load(a, "old");
    for (table, 0..) |entry, i| {
        try t.expectEqual(entry.default, r.modes[i]);
        for ([_]S{ "auto", "ask", "off", "on" }) |mode| {
            const spec = try std.fmt.allocPrint(a, "{s} = {s}", .{ entry.name, mode });
            const allowed = eq(mode, "off") or (eq(mode, "on") == (entry.producer == null));
            try t.expectEqual(allowed, valid(spec));
            if (allowed) try t.expect(std.mem.startsWith(u8, (try r.show(a, try std.mem.concat(a, u8, &.{ "behavior.", spec }))).?, spec));
        }
    }
    try t.expect(!valid("other=off") and !valid("imports=foo"));
    r.pending = &.{.{ .text = "changed", .did = &.{.{ .name = "wrap", .edit = "Ok(x)" }} }};
    var restored = try Record.load(a, try r.save(a));
    try t.expectEqualStrings("old", restored.declarations);
    try t.expectEqualStrings("changed", restored.take("yes").?.text);
    try t.expect(restored.take("a") == null);
    try t.expect(r.take("new cell") == null and r.take("yes") == null);
}

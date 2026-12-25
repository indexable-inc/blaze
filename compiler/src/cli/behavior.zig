//! Session policy over fixes already tried by the project checker.
const std = @import("std");
const ev = @import("../project/events.zig");
const check = @import("../rust/check.zig");
const A = std.mem.Allocator;
const S = []const u8;
const ArrayList = std.ArrayList;
const mem = std.mem;
const Mode = enum { auto, ask, off, on };
const Spec = struct { name: S, default: Mode, help: S, producer: ?@FieldType(check.Fix, "producer") };
const table = [_]Spec{
    .{ .name = "imports", .default = .auto, .help = "Use the only item with the missing name", .producer = .imports },
    .{
        .name = "question",
        .default = .auto,
        .help = "Add ? to use the value of a Result or Option",
        .producer = .question,
    },
    .{ .name = "wrap", .default = .auto, .help = "Wrap the last value in Ok or Some", .producer = .wrap },
    .{ .name = "borrow", .default = .auto, .help = "Use the only argument mode that fits", .producer = .borrow },
    .{
        .name = "clone",
        .default = .auto,
        .help = "Copy a moved or borrowed value and report its size",
        .producer = .clone,
    },
    .{ .name = "fix", .default = .ask, .help = "Choose among items or other tried fixes", .producer = .other },
    .{ .name = "say", .default = .on, .help = "Print the did line", .producer = null },
};
pub const usage = blk: {
    var names: S = "behavior names:";
    for (table) |entry| names = names ++ " " ++ entry.name;
    break :blk names ++ ". Values: auto, ask, off (say: on, off)";
};

fn eq(x: S, y: S) bool {
    return mem.eql(u8, x, y);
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
pub const Change = struct { start: u32, end: u32, line: u32, new: S };
pub const Did = struct { name: S, edit: S, changes: []const Change = &.{} };
pub const Choice = struct { text: S, did: []const Did };
pub const Record = struct {
    imports: []@import("import.zig").Binding = &.{},
    declarations: S = "",
    replay: bool = false,
    modes: Settings = defaults,
    pending: []const Choice = &.{},
    // An audit of edits, never replayed as input.
    repaired: []const Choice = &.{},

    pub fn load(a: A, bytes: S) !Record {
        if (!mem.startsWith(u8, bytes, "{")) return .{ .declarations = bytes };
        return std.json.parseFromSliceLeaky(Record, a, bytes, .{});
    }

    pub fn save(self: Record, a: A) !S {
        const bytes = try std.json.Stringify.valueAlloc(a, self, .{});
        if (bytes.len > 64 << 20) return error.SessionTooLarge;
        return bytes;
    }

    pub fn set(self: *Record, spec: S) bool {
        const pos = mem.indexOfScalar(u8, spec, '=') orelse return false;
        const i = index(mem.trim(u8, spec[0..pos], " \t")) orelse return false;
        const value = mem.trim(u8, spec[pos + 1 ..], " \t");
        for ([_]Mode{ .auto, .ask, .off, .on }) |mode| {
            if (!eq(value, @tagName(mode))) continue;
            if (mode != .off and (table[i].producer == null) != (mode == .on)) return false;
            self.modes[i] = mode;
            return true;
        }
        return false;
    }

    fn select(self: *Record, text: S) !?[]const Spec {
        var only: ?usize = null;
        if (mem.cutPrefix(u8, text, "behavior.")) |spec| {
            const end = mem.indexOfScalar(u8, spec, '=') orelse spec.len;
            only = index(mem.trim(u8, spec[0..end], " \t")) orelse return error.InvalidBehavior;
            if (end != spec.len and !self.set(spec)) return error.InvalidBehavior;
        } else if (!eq(text, "behavior")) return null;
        return if (only) |i| table[i..][0..1] else &table;
    }

    pub fn show(self: *Record, a: A, text: S) !?S {
        const entries = try self.select(text) orelse return null;
        var out = std.Io.Writer.Allocating.init(a);
        for (entries) |entry| {
            const i = index(entry.name).?;
            try out.writer.print("{s} = {s}  {s}\n", .{ entry.name, @tagName(self.modes[i]), entry.help });
        }
        return out.written();
    }

    pub fn sample(self: *Record, a: A, text: S) !?ev.Sample {
        const entries = try self.select(text) orelse return null;
        const items = try a.alloc(ev.Sample, entries.len);
        for (entries, items) |entry, *item| {
            const fields = try a.alloc(ev.Field, 3);
            for ([_]S{ "name", "mode", "help" }, [_]S{
                entry.name,
                @tagName(self.modes[index(entry.name).?]),
                entry.help,
            }, fields) |name, value, *field|
                field.* = .{ .name = name, .value = .{ .Text = .{ .start = value, .len = value.len } } };
            item.* = .{ .Record = .{ .name = "Behavior", .fields = fields } };
        }
        return .{ .List = .{ .items = items, .len = items.len } };
    }

    pub fn enabled(self: Record) @import("../project/rows.zig").Enabled {
        var mask: @import("../project/rows.zig").Enabled = undefined;
        for (std.enums.values(@FieldType(check.Fix, "producer"))) |p| {
            for (std.enums.values(@FieldType(check.Fix, "kind"))) |k| {
                mask[@backingInt(p)][@backingInt(k)] = self.modes[policy(p, k, false)] != .off;
            }
        }
        return mask;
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
            if (allowed) {
                try t.expect(mem.startsWith(
                    u8,
                    (try r.show(a, try mem.concat(a, u8, &.{ "behavior.", spec }))).?,
                    spec,
                ));
            }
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

const Row = @import("../project/rows.zig").Row;
const apply = @import("../project/recheck.zig").apply;

fn eligible(f: check.Fix, all: []const check.Fix) bool {
    if (f.producer == .question) return f.outcome == .checks;
    if (f.producer != .borrow) return f.outcome == .checks or f.outcome == .then;
    if (f.outcome != .checks) return false;
    var success: usize = 0;
    var rejected: usize = 0;
    for (all) |fix| {
        if (fix.producer != .borrow) continue;
        switch (fix.outcome) {
            .checks => success += 1,
            .unchanged, .then => rejected += 1,
            .incomplete, .untried => return false,
        }
    }
    return success == 1 and rejected == 1;
}

fn policy(producer: @FieldType(check.Fix, "producer"), kind: @FieldType(check.Fix, "kind"), multiple: bool) usize {
    if (multiple or (producer == .imports and kind == .choice)) return index("fix").?;
    for (table, 0..) |entry, i| if (entry.producer == producer) return i;
    unreachable;
}

fn describe(a: A, name: S, fix: check.Fix) !Did {
    return .{ .name = name, .edit = switch (fix.producer) {
        .imports => try mem.concat(a, u8, &.{ "use ", fix.name }),
        .wrap => fix.edits[0].text,
        .borrow, .question, .clone, .other => fix.name,
    } };
}

fn quote(w: *std.Io.Writer, text: S) !void {
    try w.writeAll(" '");
    var parts = mem.splitScalar(u8, text, '\'');
    try w.writeAll(parts.next().?);
    while (parts.next()) |part| {
        try w.writeAll("'\\''");
        try w.writeAll(part);
    }
    try w.writeByte('\'');
}

pub const Plan = struct {
    a: A,
    body: S,
    start: usize,
    skip: usize = 0,
    did: ArrayList(Did) = .empty,
    live: bool = false,
    offered: []const check.Fix = &.{},
    tried: std.Io.Writer.Allocating,

    pub fn init(a: A, body: S, start: usize) Plan {
        return .{ .a = a, .body = body, .start = start, .tried = .init(a) };
    }

    pub fn local(self: Plan, fix: check.Fix) !?[]const check.Edit {
        if (fix.edits.len == 0) return null;
        const edits = try self.a.dupe(check.Edit, fix.edits);
        for (edits) |*e| {
            const stop = self.start + (self.body.len - self.skip);
            if (!eq(e.file, "src/main.bl") or
                stop > e.original.len or
                !eq(e.original[self.start..stop], self.body[self.skip..]))
            {
                return null;
            }
            // A trait import at the opening brace precedes the wrapper newline.
            if (self.skip == 0 and fix.producer == .imports and e.start == e.end and e.start + 1 == self.start) {
                e.start = self.start;
                e.end = self.start;
            }
            if (e.start < self.start or e.end > stop or e.end < e.start) return null;
            e.start = e.start - self.start + self.skip;
            e.end = e.end - self.start + self.skip;
            e.original = self.body;
        }
        return edits;
    }

    pub fn advance(self: *Plan, r: *Record, rows: []const Row, flags: ?[]const S) !bool {
        const a = self.a;
        var batch: ArrayList(check.Edit) = .empty;
        var asks: ArrayList(check.Fix) = .empty;
        var notes: ArrayList(Did) = .empty;
        const log = &self.tried.writer;
        for (rows) |row| {
            var candidates: usize = 0;
            for (row.fixes) |fix| {
                if (eligible(fix, row.fixes)) candidates += 1;
            }
            for (row.fixes) |fix| {
                if (fix.outcome == .untried) continue;
                const i = policy(fix.producer, fix.kind, candidates > 1);
                if (r.modes[i] == .off) continue;
                const edits = try self.local(fix) orelse continue;
                var note = try describe(a, table[i].name, fix);
                const changes = try a.alloc(Change, edits.len);
                for (edits, changes) |e, *change| {
                    change.* = .{
                        .start = @intCast(e.start),
                        .end = @intCast(e.end),
                        .line = @intCast(1 + mem.countScalar(u8, self.body[0..e.start], '\n')),
                        .new = e.text,
                    };
                }
                note.changes = changes;
                if (!eligible(fix, row.fixes)) {
                    if (!self.live) try log.print("tried: {s}  {t} {s}\n", .{ note.edit, fix.outcome, fix.first });
                    continue;
                }
                if (r.modes[i] == .ask or candidates > 1 or (fix.kind == .choice and fix.producer != .question)) {
                    var choice = fix;
                    choice.edits = edits;
                    try asks.append(a, choice);
                    try notes.append(a, note);
                    continue;
                }
                if (conflicts(batch.items, edits)) continue;
                if (!self.live) try log.print("tried: {s}  {t} {s}\n", .{ note.edit, fix.outcome, fix.first });
                try batch.appendSlice(a, edits);
                try self.did.append(a, note);
            }
        }
        if (batch.items.len != 0) {
            self.body = try apply(a, self.body, batch.items);
            return true;
        }
        self.offered = asks.items;
        var choices: ArrayList(Choice) = .empty;
        for (asks.items, notes.items, 0..) |fix, note, i| {
            const text = try apply(a, self.body, fix.edits);
            if (!self.live) {
                try log.print("  {c}  {s}  {t} {s}\n", .{
                    @as(u8, @intCast('a' + i)), note.edit, fix.outcome,
                    fix.first,
                });
            }
            if (flags) |args| {
                try log.writeAll("blaze eval");
                for (args) |arg| try quote(log, arg);
                try quote(log, text);
                try log.writeByte('\n');
            } else try choices.append(a, .{
                .text = text,
                .did = try mem.concat(a, Did, &.{ self.did.items, &.{note} }),
            });
        }
        if (choices.items.len != 0) {
            r.pending = choices.items;
            if (!self.live) {
                try log.writeAll(if (choices.items.len == 1) "accept: yes or a\n" else "accept: enter a letter\n");
            }
        }
        return false;
    }

    fn conflicts(old: []const check.Edit, edits: []const check.Edit) bool {
        for (old) |x| {
            for (edits) |y| {
                if (x.start == y.start or (x.start < y.end and y.start < x.end)) return true;
            }
        }
        return false;
    }
};

test "each behavior auto, ask and off uses only tried fixes" {
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const edit = check.Edit{ .file = "src/main.bl", .original = "x", .start = 0, .end = 1, .text = "changed" };
    for (table, 0..) |entry, i| {
        const producer = entry.producer orelse continue;
        const fix = check.Fix{
            .name = if (producer == .clone) "clone x (24 bytes inline)" else "change",
            .producer = producer,
            .kind = if (producer == .question) .choice else .sure,
            .edits = &.{edit},
            .outcome = .checks,
        };
        var other = fix;
        other.outcome = .unchanged;
        const fixes = [_]check.Fix{ fix, other };
        const rows = [_]Row{.{ .fixes = fixes[0..if (producer == .borrow) @as(usize, 2) else 1] }};
        for ([_]Mode{ .auto, .ask, .off }) |mode| {
            var record: Record = .{};
            record.modes[i] = mode;
            try t.expectEqual(mode != .off, record.enabled()[@backingInt(producer)][@backingInt(fix.kind)]);
            var plan = Plan.init(a, "x", 0);
            try t.expectEqual(mode == .auto, try plan.advance(&record, &rows, null));
            if (mode == .auto) {
                try t.expectEqualStrings("changed", plan.body);
                try t.expectEqualStrings(entry.name, plan.did.items[0].name);
                if (producer == .clone) try t.expect(mem.indexOf(u8, plan.did.items[0].edit, "24 bytes") != null);
            } else if (mode == .ask) {
                try t.expectEqualStrings("x", plan.body);
                try t.expectEqualStrings("changed", record.take("a").?.text);
            } else try t.expect(record.pending.len == 0 and plan.tried.written().len == 0);
        }
        if (producer == .clone) {
            var mutable = fix;
            mutable.kind = .choice;
            var record: Record = .{};
            var plan = Plan.init(a, "x", 0);
            try t.expect(!try plan.advance(&record, &.{.{ .fixes = &.{mutable} }}, null));
            try t.expectEqualStrings("changed", record.take("yes").?.text);
        }
        if (producer == .borrow) {
            try t.expect(!eligible(fix, &.{ fix, fix }));
            try t.expect(!eligible(fix, &.{fix}));
        }
    }
}

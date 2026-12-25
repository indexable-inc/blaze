//! Line offsets include the original terminator, including an absent final one.
const std = @import("std");
const A = std.mem.Allocator;
const Text = []const u8;
const heap = std.heap;
const mem = std.mem;

pub const Spans = struct {
    text: Text,
    offsets: []const usize,

    fn init(a: A, text: Text) !Spans {
        const extra: usize = if (text.len == 0 or text[text.len - 1] == '\n') 1 else 2;
        const offsets = try a.alloc(usize, @import("../accel/sme.zig").count(text, '\n') + extra);
        var n: usize = 1;
        offsets[0] = 0;
        for (text, 0..) |c, i| {
            if (c == '\n') {
                offsets[n] = i + 1;
                n += 1;
            }
        }
        offsets[offsets.len - 1] = text.len;
        return .{ .text = text, .offsets = offsets };
    }

    fn len(self: Spans) usize {
        return self.offsets.len - 1;
    }

    fn part(self: Spans, start: usize, end: usize) Text {
        return self.text[self.offsets[start]..self.offsets[end]];
    }
};

const Edit = struct { start: usize, end: usize, after: usize };

pub fn compare(a: A, path: Text, before: Text, after: Text) A.Error![]const @import("mod.zig").Row {
    const old = try Spans.init(a, before);
    const new = try Spans.init(a, after);
    const edits = try diff(a, old, new, 512);
    const rows = try a.alloc(@import("mod.zig").Row, edits.len);
    var i: usize = 0;
    var j: usize = 0;
    for (edits, rows) |edit, *row| {
        const start = j + (edit.start - i);
        row.* = .{
            .item = try std.fmt.allocPrint(a, "{s}:{d}", .{ path, edit.start + 1 }),
            .change = if (edit.start == edit.end) .added else if (start == edit.after) .removed else .body,
            .before = old.part(edit.start, edit.end),
            .after = new.part(start, edit.after),
        };
        i = edit.end;
        j = edit.after;
    }
    return rows;
}

const Step = struct {
    x: usize,
    y: usize,
    run: usize = 0,
    prev: ?*const Step = null,

    fn edits(last: *const Step, a: A) ![]const Edit {
        var result: std.ArrayList(Edit) = .empty;
        var step = last;
        while (step.prev) |prev| {
            const end = step.x - step.run;
            const after = step.y - step.run;
            step = prev;
            while (step.run == 0 and step.prev != null) step = step.prev.?;
            try result.append(a, .{ .start = step.x, .end = end, .after = after });
        }
        mem.reverse(Edit, result.items);
        return result.items;
    }
};

// Myers frontier indexed by number of deletions. Bound the trace and
// comparisons. On exhaustion treat the whole unmatched middle as one edit.
fn diff(a: A, base: Spans, side: Spans, limit: usize) ![]const Edit {
    var x = base.len();
    var y = side.len();
    while (x > 0 and y > 0 and mem.eql(u8, base.part(x - 1, x), side.part(y - 1, y))) {
        x -= 1;
        y -= 1;
    }
    var budget = (base.text.len +| side.text.len) *| 16;
    var prefix: usize = 0;
    var frontier: []const Step = &.{};
    search: for (0..limit + 1) |d| {
        const next = try a.alloc(Step, d + 1);
        for (next, 0..) |*step, i| {
            if (d == 0) {
                step.* = .{ .x = 0, .y = 0 };
            } else if (i == 0 or (i < d and frontier[i].x > frontier[i - 1].x)) {
                const prev = &frontier[i];
                step.* = .{ .prev = prev, .x = prev.x, .y = prev.y + 1 };
            } else {
                const prev = &frontier[i - 1];
                step.* = .{ .prev = prev, .x = prev.x + 1, .y = prev.y };
            }
            while (step.x < x and step.y < y) {
                const line = base.part(step.x, step.x + 1);
                if (line.len > budget) break :search;
                budget -= line.len;
                if (!mem.eql(u8, line, side.part(step.y, step.y + 1))) break;
                step.run += 1;
                step.x += 1;
                step.y += 1;
            }
            if (d == 0) prefix = step.run;
            if (step.x == x and step.y == y) return step.edits(a);
            if (prefix == x or prefix == y) break :search;
        }
        frontier = next;
    }
    const one = try a.alloc(Edit, 1);
    one[0] = .{ .start = prefix, .end = x, .after = y };
    return one;
}

const Cursor = struct {
    lines: Spans,
    edits: []const Edit,
    pos: usize = 0,

    fn first(self: Cursor) usize {
        return if (self.edits.len == 0) std.math.maxInt(usize) else self.edits[0].start;
    }

    // Include every edit touching the beginning or overlapping this span.
    fn extend(self: *Cursor, start: usize, end: *usize) void {
        while (self.first() == start or self.first() < end.*) {
            end.* = @max(end.*, self.edits[0].end);
            self.edits = self.edits[1..];
        }
    }

    fn take(self: *Cursor, before: Cursor, start: usize, end: usize) Text {
        const count = before.edits.len - self.edits.len;
        const from = self.pos;
        if (count == 0) {
            self.pos += end - start;
        } else {
            const last = before.edits[count - 1];
            self.pos = last.after + (end - last.end);
        }
        return self.lines.part(from, self.pos);
    }
};

pub fn merge(ctx: anytype, item: Text, base: Text, ours: Text, theirs: Text) A.Error!void {
    if (mem.eql(u8, ours, theirs) or mem.eql(u8, base, theirs)) return ctx.write(ours);
    if (mem.eql(u8, base, ours)) return ctx.write(theirs);
    const b = try Spans.init(ctx.a, base);
    const o = try Spans.init(ctx.a, ours);
    const t = try Spans.init(ctx.a, theirs);
    return mergeSpans(ctx, item, b, o, t);
}

pub fn mergeSpans(ctx: anytype, item: Text, b: Spans, o: Spans, t: Spans) A.Error!void {
    var left = Cursor{ .lines = o, .edits = try diff(ctx.a, b, o, 512) };
    var right = Cursor{ .lines = t, .edits = try diff(ctx.a, b, t, 512) };
    var pos: usize = 0;
    while (left.edits.len != 0 or right.edits.len != 0) {
        const start = @min(left.first(), right.first());
        try ctx.write(b.part(pos, start));
        left.pos += start - pos;
        right.pos += start - pos;
        const l = left;
        const r = right;
        var end = start;
        while (left.first() == start or right.first() == start or @min(left.first(), right.first()) < end) {
            left.extend(start, &end);
            right.extend(start, &end);
        }
        const old = b.part(start, end);
        const x = left.take(l, start, end);
        const y = right.take(r, start, end);
        if (mem.eql(u8, x, y) or mem.eql(u8, old, y)) {
            try ctx.write(x);
        } else if (mem.eql(u8, old, x)) {
            try ctx.write(y);
        } else {
            try ctx.conflict(item, old, x, y, "overlapping lines");
        }
        pos = end;
    }
    try ctx.write(b.part(pos, b.len()));
}

const testing = std.testing;
const mergeLines = @import("mod.zig").mergeLines;

test "line merge preserves bytes for equal and one-sided changes" {
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const old = "a\nb\n";
    const changed = "x\r\n\tb";
    for ([_][2]Text{ .{ changed, changed }, .{ old, changed }, .{ changed, old } }) |sides| {
        const result = try mergeLines(a, old, sides[0], sides[1]);
        try testing.expectEqualStrings(changed, result.text);
        try testing.expect(result.conflicts.len == 0);
    }
}

test "line merge tracks insertions and deletions before independent changes" {
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const result = try mergeLines(
        arena.allocator(),
        "a\nb\nc\nd\ne\nf\ng",
        "a\nc\nd\ne\nF\ng",
        "a\nb\nc\nD\nmore\ne\nf\ng",
    );
    try testing.expectEqualStrings("a\nc\nD\nmore\ne\nF\ng", result.text);
    try testing.expect(result.conflicts.len == 0);
}

test "line merge emits a shared insertion once between independent edits" {
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const result = try mergeLines(arena.allocator(), "a\nb\nc\nd", "A\nb\nx\nc\nd", "a\nb\nx\nc\nD");
    try testing.expectEqualStrings("A\nb\nx\nc\nD", result.text);
    try testing.expect(result.conflicts.len == 0);
}

test "line merge keeps separate conflicts for concurrent inserts and delete versus edit" {
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const result = try mergeLines(arena.allocator(), "a\nb\nc\nd\n", "x\na\nc\nD\n", "y\na\nB\nc\nd\n");
    try testing.expect(result.conflicts.len == 2);
    try testing.expectEqualStrings("", result.conflicts[0].base);
    try testing.expectEqualStrings("b\n", result.conflicts[1].base);
    try testing.expectEqualStrings("c\nD\n", result.text[result.text.len - 4 ..]);
}

test "line merge coalesces overlapping spans from both sides" {
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const result = try mergeLines(arena.allocator(), "a\nb\nc\nd\ne\n", "A\nb\nC\nd\nE\n", "all\n");
    try testing.expect(result.conflicts.len == 1);
    try testing.expectEqualStrings("A\nb\nC\nd\nE\n", result.conflicts[0].ours);
}

test "line diff keeps the unmatched span on exhaustion" {
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const edits = try diff(a, try Spans.init(a, "a\nb\nc\nd\n"), try Spans.init(a, "a\nB\nextra\nc\nd\n"), 1);
    try testing.expect(edits.len == 1);
    try testing.expect(edits[0].start == 1 and edits[0].end == 2 and edits[0].after == 3);
}

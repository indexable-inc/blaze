const std = @import("std");
const Text = []const u8;
const ArrayList = std.ArrayList;
const mem = std.mem;
pub const Piece = struct {
    text: Text,
    kind: Text = "",
    key: Text = "",
    // Exact name token within text for rename detection. Empty disables it.
    name: Text = "",
    // Optional signature and leading documentation for comparison.
    signature: Text = "",
    docs: Text = "",
    statements: []const usize = &.{},
    // Contiguous children covering text[begin..end], including separators.
    // null end means text.len. Empty container needs an explicit insertion point.
    children: []const Piece = &.{},
    begin: usize = 0,
    end: ?usize = null,
    ordered: bool = true,
    sorted: bool = false,
    terminator: Text = "",
    // If set, ensure this separator between adjacent children when missing.
    separator: Text = "",
};

const A = std.mem.Allocator;
const Error = A.Error;
const lines = @import("lines.zig");
const Index = std.StringHashMapUnmanaged(usize);
const absent = std.math.maxInt(usize);

fn eq(x: Text, y: Text) bool {
    return mem.eql(u8, x, y);
}

fn identity(a: A, p: Piece) Error!Text {
    return mem.concat(a, u8, &.{ p.kind, "\x00", p.key });
}

fn offset(p: Piece) ?usize {
    if (p.name.len == 0) return null;
    const pos = @intFromPtr(p.name.ptr) -% @intFromPtr(p.text.ptr);
    if (pos > p.text.len or p.name.len > p.text.len - pos) return null;
    return pos;
}

fn renamed(a: A, p: Piece, name: Text) Error!Text {
    const i = offset(p) orelse return p.text;
    return mem.concat(a, u8, &.{ p.text[0..i], name, p.text[i + p.name.len ..] });
}

fn shape(a: A, p: Piece) Error!Text {
    return mem.concat(a, u8, &.{ p.kind, "\x00", try renamed(a, p, "\x00") });
}

fn index(a: A, items: []const Piece) Error!?Index {
    var map: Index = .empty;
    for (items, 0..) |p, i| {
        const slot = try map.getOrPut(a, try identity(a, p));
        if (slot.found_existing) return null;
        slot.value_ptr.* = i;
    }
    return map;
}

fn path(a: A, parent: Text, p: Piece) Error!Text {
    if (p.key.len == 0) return parent;
    return if (parent.len == 0) p.key else mem.concat(a, u8, &.{ parent, ".", p.key });
}

fn tail(p: Piece) Text {
    return p.text[p.end orelse p.text.len ..];
}

fn container(p: Piece) bool {
    return p.children.len != 0 or p.end != null;
}

// Only a unique byte-identical shape can carry an edit across a rename.
const Alignment = struct {
    side: []const Piece,
    by_base: []usize,
    by_side: []usize,
    moved: bool = false,

    fn init(a: A, base: []const Piece, side: []const Piece, keys: Index) Error!Alignment {
        const b = try a.alloc(usize, base.len);
        const s = try a.alloc(usize, side.len);
        @memset(b, absent);
        @memset(s, absent);
        var shapes: Index = .empty;
        for (base, 0..) |p, i| {
            if (keys.get(try identity(a, p))) |j| {
                b[i] = j;
                s[j] = i;
            } else if (offset(p) != null) {
                const slot = try shapes.getOrPut(a, try shape(a, p));
                slot.value_ptr.* = if (slot.found_existing) absent else i;
            }
        }
        if (shapes.count() != 0) {
            for (side, 0..) |p, j| {
                if (s[j] != absent or offset(p) == null) continue;
                const i = shapes.get(try shape(a, p)) orelse continue;
                if (i == absent or eq(base[i].name, p.name)) continue;
                if (b[i] != absent) {
                    s[b[i]] = absent;
                    b[i] = absent;
                    try shapes.put(a, try shape(a, p), absent);
                } else {
                    b[i] = j;
                    s[j] = i;
                }
            }
        }
        var last: usize = 0;
        var moved = false;
        for (s) |i| {
            if (i == absent) continue;
            if (i < last) moved = true;
            last = i;
        }
        return .{ .side = side, .by_base = b, .by_side = s, .moved = moved };
    }

    fn at(self: Alignment, i: usize) ?Piece {
        const j = self.by_base[i];
        return if (j == absent) null else self.side[j];
    }

    // Anchor each insertion to the next surviving sibling, including EOF.
    fn additions(self: Alignment, i: usize) []const Piece {
        const end = if (i == self.by_base.len) self.side.len else self.by_base[i];
        if (end == absent) return self.side[0..0];
        var start = end;
        while (start > 0 and self.by_side[start - 1] == absent) start -= 1;
        return self.side[start..end];
    }

    fn order(self: Alignment, a: A) Error![]usize {
        const ids = try a.alloc(usize, self.by_base.len + 1);
        var n: usize = 0;
        for (self.by_side) |i| {
            if (i == absent) continue;
            ids[n] = i;
            n += 1;
        }
        for (self.by_base, 0..) |j, i| {
            if (j != absent) continue;
            ids[n] = i;
            n += 1;
        }
        ids[n] = n;
        return ids;
    }
};
pub const Change = enum { added, removed, renamed, moved, signature, body, docs };
pub const Row = struct { item: Text, change: Change, before: Text, after: Text, callers: ?[]const Text = null };

fn compare(a: A, rows: *ArrayList(Row), item: Text, b: Piece, o: Piece, depth: usize) Error!void {
    if (eq(b.text, o.text)) return;
    const start = rows.items.len;
    if (depth < 128 and container(b) and container(o) and (try index(a, b.children)) != null) {
        if (try index(a, o.children)) |keys| {
            const m = try Alignment.init(a, b.children, o.children, keys);
            var next: usize = 0;
            for (b.children, 0..) |p, i| {
                const name = try path(a, item, p);
                if (m.at(i)) |q| {
                    const j = m.by_base[i];
                    if (!eq(p.key, q.key) or j < next) {
                        try rows.append(a, .{
                            .item = name,
                            .before = p.text,
                            .after = q.text,
                            .change = if (eq(p.key, q.key)) .moved else .renamed,
                        });
                    } else try compare(a, rows, name, p, q, depth + 1);
                    next = @max(next, j);
                } else try rows.append(a, .{ .item = name, .before = p.text, .after = "", .change = .removed });
            }
            for (o.children, m.by_side) |p, i| {
                if (i == absent) {
                    try rows.append(a, .{
                        .item = try path(a, item, p),
                        .before = "",
                        .after = p.text,
                        .change = .added,
                    });
                }
            }
            if (rows.items.len != start and eq(b.text[0..b.begin], o.text[0..o.begin]) and eq(tail(b), tail(o))) return;
        }
    }
    const change: Change = if (!eq(b.signature, o.signature))
        .signature
    else if (!eq(b.docs, o.docs) and eq(b.text[b.docs.len..], o.text[o.docs.len..]))
        .docs
    else
        .body;
    try rows.append(a, .{ .item = item, .before = b.text, .after = o.text, .change = change });
}

pub fn diff(a: A, base: Piece, other: Piece) Error![]const Row {
    var rows: ArrayList(Row) = .empty;
    try compare(a, &rows, base.key, base, other, 0);
    return rows.items;
}

pub const Conflict = struct { item: Text, base: Text, ours: Text, theirs: Text, why: Text };
pub const Result = struct { text: Text, conflicts: []const Conflict = &.{}, used_lines: bool = false };
const Context = struct {
    a: A,
    out: ArrayList(u8) = .empty,
    problems: ArrayList(Conflict) = .empty,

    pub fn write(c: *Context, text: Text) Error!void {
        try c.out.appendSlice(c.a, text);
    }

    fn newline(c: *Context) Error!void {
        if (c.out.items.len != 0 and c.out.items[c.out.items.len - 1] != '\n') try c.write("\n");
    }

    pub fn conflict(c: *Context, item: Text, b: Text, o: Text, t: Text, why: Text) Error!void {
        try c.problems.append(c.a, .{ .item = item, .base = b, .ours = o, .theirs = t, .why = why });
        try c.newline();
        try c.marker("<<<<<<< ours", item);
        try c.write(o);
        try c.newline();
        try c.write("||||||| base\n");
        try c.write(b);
        try c.newline();
        try c.write("=======\n");
        try c.write(t);
        try c.newline();
        try c.marker(">>>>>>> theirs", item);
    }

    fn marker(c: *Context, label: Text, item: Text) Error!void {
        try c.write(label);
        if (item.len != 0) {
            try c.write(" ");
            try c.write(item[0 .. mem.findAny(u8, item, "\r\n") orelse item.len]);
        }
        try c.write("\n");
    }

    fn leaf(c: *Context, item: Text, b: Piece, o: Piece, t: Piece) Error!void {
        const start = c.out.items.len;
        const count = c.problems.items.len;
        if (b.statements.len != 0 and o.statements.len != 0 and t.statements.len != 0) {
            try lines.mergeSpans(
                c,
                item,
                .{ .text = b.text, .offsets = b.statements },
                .{ .text = o.text, .offsets = o.statements },
                .{ .text = t.text, .offsets = t.statements },
            );
            if (count == c.problems.items.len) return;
            c.out.shrinkRetainingCapacity(start);
            c.problems.shrinkRetainingCapacity(count);
        }
        try c.raw(item, b.text, o.text, t.text);
        if (count == c.problems.items.len or item.len == 0) return;
        c.out.shrinkRetainingCapacity(start);
        c.problems.shrinkRetainingCapacity(count);
        try c.conflict(item, b.text, o.text, t.text, "overlapping edits");
    }

    fn raw(c: *Context, item: Text, b: Text, o: Text, t: Text) Error!void {
        if (simple(b, o, t)) |x| return c.write(x);
        return lines.merge(c, item, b, o, t);
    }

    fn node(c: *Context, item: Text, b: Piece, o: Piece, t: Piece, depth: usize) Error!void {
        if (simple(b.text, o.text, t.text)) |x| return c.write(x);
        const left = !eq(b.key, o.key);
        const right = !eq(b.key, t.key);
        if (left or right) {
            const edit = if (left) t else o;
            if ((left and right) or offset(edit) == null) {
                return c.conflict(item, b.text, o.text, t.text, "incompatible rename");
            }
            return c.write(try renamed(c.a, edit, if (left) o.name else t.name));
        }
        if (depth >= 128 or !container(b) or !container(o) or !container(t)) return c.leaf(item, b, o, t);
        const base = try index(c.a, b.children);
        const ours = try index(c.a, o.children);
        const theirs = try index(c.a, t.children);
        if (base == null or ours == null or theirs == null) return c.raw(item, b.text, o.text, t.text);
        const l = try Alignment.init(c.a, b.children, o.children, ours.?);
        const r = try Alignment.init(c.a, b.children, t.children, theirs.?);
        const order = try (if (l.moved) l else r).order(c.a);
        if (l.moved and r.moved and !mem.eql(usize, order, try r.order(c.a))) {
            return c.conflict(item, b.text, o.text, t.text, "concurrent reorder");
        }
        var events: ArrayList(Event) = .empty;
        const ordered = b.ordered or o.ordered or t.ordered;
        for (order, 0..) |id, pos| {
            const k = if (l.moved or r.moved) id else pos;
            const xs = l.additions(k);
            const ys = r.additions(k);
            if (xs.len != 0 and ys.len != 0 and ordered) {
                const x = try join(c.a, xs);
                const y = try join(c.a, ys);
                if (!eq(x, y)) return c.conflict(item, b.text, o.text, t.text, "order matters");
                for (xs) |p| try events.append(c.a, .{ .o = p });
            } else {
                for (xs) |x| {
                    const other = theirs.?.get(try identity(c.a, x));
                    if (other) |n| {
                        if (r.by_side[n] != absent or ordered) {
                            return c.conflict(item, b.text, o.text, t.text, "incompatible insertion positions");
                        }
                    }
                    try events.append(c.a, .{ .o = x, .t = if (other) |n| t.children[n] else null });
                }
                for (ys) |y| {
                    const other = ours.?.get(try identity(c.a, y));
                    if (other) |n| {
                        if (l.by_side[n] != absent or ordered) {
                            return c.conflict(item, b.text, o.text, t.text, "incompatible insertion positions");
                        }
                    } else try events.append(c.a, .{ .t = y });
                }
            }
            if (k == b.children.len) break;
            const p = b.children[k];
            const x = l.at(k);
            const y = r.at(k);
            if (x == null and y == null) continue;
            if (x == null and eq(p.text, y.?.text)) continue;
            if (y == null and eq(p.text, x.?.text)) continue;
            try events.append(c.a, .{ .b = p, .o = x, .t = y });
        }
        if (b.sorted and o.sorted and t.sorted) mem.sort(Event, events.items, {}, Event.less);
        try c.raw(item, b.text[0..b.begin], o.text[0..o.begin], t.text[0..t.begin]);
        var prev: ?Piece = null;
        for (events.items) |e| {
            const p = e.source();
            if (prev) |q| {
                if (p.text.len != 0 and q.text.len != 0) {
                    const sep = if (q.terminator.len != 0) q.terminator else b.separator;
                    if (eq(sep, "\n")) {
                        try c.newline();
                    } else if (sep.len != 0 and !mem.endsWith(u8, mem.trimEnd(u8, c.out.items, " \t\r\n"), sep)) {
                        try c.write(sep);
                    }
                }
            }
            try e.emit(c, try path(c.a, item, p), depth + 1);
            prev = p;
        }
        try c.raw(item, tail(b), tail(o), tail(t));
    }
};

fn simple(b: Text, o: Text, t: Text) ?Text {
    if (eq(o, t) or eq(b, t)) return o;
    if (eq(b, o)) return t;
    return null;
}

fn join(a: A, items: []const Piece) Error!Text {
    var out: ArrayList(u8) = .empty;
    for (items) |p| try out.appendSlice(a, p.text);
    return out.items;
}

const Event = struct {
    b: ?Piece = null,
    o: ?Piece = null,
    t: ?Piece = null,
    reason: Text = "same key added differently",

    fn source(e: Event) Piece {
        if (e.b) |b| {
            if (e.o) |o| if (eq(o.text, b.text)) return e.t orelse o;
        }
        return e.o orelse e.t.?;
    }

    fn less(_: void, x: Event, y: Event) bool {
        return mem.lessThan(u8, x.source().key, y.source().key);
    }

    fn emit(e: Event, c: *Context, item: Text, depth: usize) Error!void {
        if (e.b) |b| {
            if (e.o != null and e.t != null) return c.node(item, b, e.o.?, e.t.?, depth);
            return c.conflict(
                item,
                b.text,
                if (e.o) |p| p.text else "",
                if (e.t) |p| p.text else "",
                "deletion against edit",
            );
        }
        if (e.o != null and e.t != null and !eq(e.o.?.text, e.t.?.text)) {
            return c.conflict(item, "", e.o.?.text, e.t.?.text, e.reason);
        }
        try c.write(e.source().text);
    }
};

pub fn mergeLines(a: A, b: Text, o: Text, t: Text) Error!Result {
    var c: Context = .{ .a = a };
    try c.raw("", b, o, t);
    return .{ .text = c.out.items, .conflicts = c.problems.items, .used_lines = true };
}

pub fn merge(a: A, b: Piece, o: Piece, t: Piece) Error!Result {
    var c: Context = .{ .a = a };
    try c.node(b.key, b, o, t, 0);
    return .{ .text = c.out.items, .conflicts = c.problems.items };
}

fn preserved(expected: Piece, actual: Piece) bool {
    if (!mem.startsWith(u8, actual.text, expected.text)) return false;
    const extra = actual.text[expected.text.len..];
    return extra.len == 0 or eq(extra, expected.terminator);
}

/// Check the independently parsed output at each changed scope. A missing
/// name is legal only for a deletion or a rename. Never infer a deletion
/// from an unrecognised or ambiguous list.
pub fn covers(a: A, b: Piece, o: Piece, t: Piece, result: Piece, depth: usize) Error!bool {
    if (simple(b.text, o.text, t.text) != null) return preserved(if (eq(b.text, o.text)) t else o, result);
    if (depth >= 128) return false;
    if (!container(b) and !container(o) and !container(t)) return true;
    const base = try index(a, b.children) orelse return false;
    const ours = try index(a, o.children) orelse return false;
    const theirs = try index(a, t.children) orelse return false;
    const out = try index(a, result.children) orelse return false;
    const left = try Alignment.init(a, b.children, o.children, ours);
    const right = try Alignment.init(a, b.children, t.children, theirs);
    for (b.children, 0..) |old, i| {
        const x = left.at(i);
        const y = right.at(i);
        if (x == null or y == null) {
            if (x) |p| if (!eq(p.text, old.text)) return false;
            if (y) |p| if (!eq(p.text, old.text)) return false;
            continue;
        }
        const renamed_left = !eq(old.key, x.?.key);
        if (!renamed_left and eq(old.key, y.?.key)) continue;
        const label = if (renamed_left) x.? else y.?;
        var edit = if (renamed_left) y.? else x.?;
        edit.text = try renamed(a, edit, label.name);
        if (!preserved(edit, result.children[out.get(try identity(a, label)) orelse return false])) return false;
    }
    for (o.children) |x| {
        const key = try identity(a, x);
        const old = base.get(key);
        const other = theirs.get(key);
        if (old != null and other == null) continue;
        const z = result.children[out.get(key) orelse return false];
        if (old) |i| {
            if (!try covers(a, b.children[i], x, t.children[other.?], z, depth + 1)) return false;
        }
    }
    for (t.children) |y| {
        const key = try identity(a, y);
        if (!base.contains(key) and !out.contains(key)) return false;
    }
    for (result.children) |z| {
        const key = try identity(a, z);
        if (!ours.contains(key) and !theirs.contains(key)) return false;
        if (ours.get(key)) |i| {
            if (left.by_side[i] == absent and !preserved(o.children[i], z)) return false;
        }
        if (theirs.get(key)) |i| {
            if (right.by_side[i] == absent and !preserved(t.children[i], z)) return false;
        }
    }
    return true;
}

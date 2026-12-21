//! Tagged unions. Retain original spans for all payload expressions, including
//! nested calls, so propagation and return coercions can compose.
const std = @import("std");
const lang = @import("mod.zig");
const Error = lang.Error;
const Str = []const u8;
const Alloc = std.mem.Allocator;
const Tag = struct {
    name: Str,
    members: []Str,
    fn index(self: Tag, name: Str) ?usize {
        for (self.members, 0..) |m, i| if (eq(m, name)) return i;
        return null;
    }
};
fn eq(a: Str, b: Str) bool {
    return std.mem.eql(u8, a, b);
}
const Edit = struct {
    start: usize,
    end: usize,
    value: Str,
    fn before(_: void, a: Edit, b: Edit) bool {
        return a.start < b.start or (a.start == b.start and a.end < b.end);
    }
};
const Function = struct { params: usize, body: usize, end: usize, tag: ?Tag };
const Context = struct {
    a: Alloc,
    t: []const lang.Token,
    src: Str,
    edits: std.ArrayList(Edit) = .empty,
    funcs: std.StringHashMapUnmanaged(Tag) = .empty,
    types: std.StringHashMapUnmanaged(Str) = .empty,
    vars: std.StringHashMapUnmanaged(Tag) = .empty,

    fn at(c: *Context, i: usize) Str {
        return if (i < c.t.len) c.t[i].text else "";
    }
    fn is(c: *Context, i: usize, s: Str) bool {
        return eq(c.at(i), s);
    }
    fn pos(c: *Context, i: usize) usize {
        return if (i < c.t.len) c.t[i].start else c.src.len;
    }
    fn edit(c: *Context, i: usize, end: usize, comptime fmt: Str, args: anytype) Error!void {
        try c.edits.append(c.a, .{ .start = c.pos(i), .end = if (end == i) c.pos(i) else c.t[end - 1].end, .value = try std.fmt.allocPrint(c.a, fmt, args) });
    }
    fn step(c: *Context, i: usize) Error!usize {
        if (c.is(i, "(") or c.is(i, "{") or c.is(i, "[")) return try lang.match(c.t, i) + 1;
        return i + 1;
    }
    fn value(c: *Context, i: usize) ?Tag {
        return if (c.is(i + 1, "(")) c.funcs.get(c.at(i)) else c.vars.get(c.at(i));
    }
    fn valueEnd(c: *Context, i: usize) Error!usize {
        return if (c.is(i + 1, "(")) try c.step(i + 1) else i + 1;
    }

    // Emit a single evaluation of the source. For '?', only failures
    // cross the function boundary and the primary payload stays local.
    fn convert(c: *Context, i: usize, end: usize, from: Tag, to: Tag, propagate: bool) Error!void {
        if (!propagate and eq(from.name, to.name)) return;
        var suffix: std.ArrayList(u8) = .empty;
        try suffix.appendSlice(c.a, " { ");
        for (from.members, 0..) |m, n| {
            try suffix.print(c.a, "{s}::V_{s}(__payload) => ", .{ from.name, m });
            if (propagate and n == 0) {
                try suffix.appendSlice(c.a, "__payload, ");
            } else {
                if (to.index(m) == null) return error.UnionTypeMismatch;
                try suffix.print(c.a, "{s}{s}::V_{s}(__payload), ", .{ if (propagate) "return " else "", to.name, m });
            }
        }
        try suffix.appendSlice(c.a, "} }");
        try c.edit(i, i, "{{ match ", .{});
        try c.edit(end, end + @as(usize, @intFromBool(propagate)), "{s}", .{suffix.items});
    }

    fn wrap(c: *Context, start: usize, end: usize, to: Tag, depth: usize) Error!void {
        if (depth > 128) return error.InvalidBlazeSyntax;
        var i = start;
        if (i >= end or c.is(i, "return")) return;
        if (c.is(i, "match")) {
            while (i < end and !c.is(i, "{")) i = try c.step(i);
            if (i == end) return error.InvalidBlazeSyntax;
            const close = try lang.match(c.t, i);
            i += 1;
            while (i < close) {
                while (i < close and !c.is(i, "=>")) i = try c.step(i);
                if (i == close) return error.InvalidBlazeSyntax;
                const arm = i + 1;
                i = arm;
                if (c.is(i, "{")) i = try c.step(i) else {
                    while (i < close and !c.is(i, ",")) i = try c.step(i);
                }
                try c.wrap(arm, i, to, depth + 1);
                if (c.is(i, ",")) i += 1;
            }
            return;
        }
        if (c.is(i, "if")) {
            while (i < end and !c.is(i, "{")) i = try c.step(i);
            if (i == end) return error.InvalidBlazeSyntax;
            const next = try c.step(i);
            try c.tail(i + 1, next - 1, to, depth + 1);
            if (c.is(next, "else")) try c.wrap(next + 1, end, to, depth + 1);
            return;
        }
        if (c.is(i, "{") and try c.step(i) == end) return c.tail(i + 1, end - 1, to, depth + 1);
        if (c.is(i, "(") and try c.step(i) == end) return c.wrap(i + 1, end - 1, to, depth + 1);
        if (c.value(i)) |from| {
            if (try c.valueEnd(i) == end) return c.convert(i, end, from, to, false);
        }
        const first = c.at(i);
        const typed = c.types.get(first) orelse first;
        const idx = if (i + 1 == end or c.is(i + 1, "(") or c.is(i + 1, "{")) to.index(typed) orelse 0 else 0;
        try c.edit(i, i, "{s}::V_{s}(", .{ to.name, to.members[idx] });
        const finish = c.t[end - 1].end;
        try c.edits.append(c.a, .{ .start = finish, .end = finish, .value = ")" });
    }
    fn tail(c: *Context, start: usize, end: usize, to: Tag, depth: usize) Error!void {
        var i = start;
        var expr = start;
        while (i < end) {
            const next = try c.step(i);
            if (c.is(i, ";") or (c.is(i, "{") and next < end and !c.is(next, "else") and (c.is(expr, "if") or c.is(expr, "match") or c.is(expr, "while") or c.is(expr, "{")))) expr = next;
            i = next;
        }
        try c.wrap(expr, end, to, depth);
    }
    fn arms(c: *Context, open: usize, tag: Tag) Error!void {
        const end = try lang.match(c.t, open);
        const covered = try c.a.alloc(bool, tag.members.len);
        @memset(covered, false);
        var i = open + 1;
        while (i < end) {
            var arrow = i;
            while (arrow < end and !c.is(arrow, "=>")) arrow = try c.step(arrow);
            if (arrow >= end or arrow == i) return error.InvalidBlazeSyntax;
            if (c.is(i, "_")) {
                @memset(covered, true);
            } else {
                const typed = c.is(i + 1, ":");
                const name = if (typed) c.at(i + 2) else c.at(i);
                const n = tag.index(name) orelse if (eq(name, "Ok")) @as(usize, 0) else return error.UnionTypeMismatch;
                const member = tag.members[n];
                covered[n] = true;
                if (typed) {
                    if (arrow != i + 3) return error.InvalidBlazeSyntax;
                    try c.edit(i, arrow, "{s}::V_{s}({s})", .{ tag.name, member, c.at(i) });
                } else if (c.is(i + 1, "(")) {
                    try c.edit(i, i + 1, "{s}::V_{s}", .{ tag.name, member });
                } else {
                    try c.edit(i, i, "{s}::V_{s}(", .{ tag.name, member });
                    try c.edit(arrow, arrow, ") ", .{});
                }
            }
            i = arrow + 1;
            if (c.is(i, "{")) i = try c.step(i) else {
                while (i < end and !c.is(i, ",")) i = try c.step(i);
            }
            if (c.is(i, ",")) i += 1;
        }
        for (covered) |hit| if (!hit) return error.UnionMatchNotExhaustive;
    }

    fn process(c: *Context, f: Function) Error!void {
        c.types.clearRetainingCapacity();
        c.vars.clearRetainingCapacity();
        var i = f.params + 1;
        while (i < f.end) : (i += 1) {
            if (i < f.body and c.is(i + 1, ":")) try c.types.put(c.a, c.at(i), c.at(i + 2));
            if (c.is(i, "let")) {
                const id = i + 1 + @as(usize, @intFromBool(c.is(i + 1, "mut")));
                const name = c.at(id);
                var j = id + 1;
                if (c.is(j, ":")) {
                    try c.types.put(c.a, name, c.at(j + 1));
                    j += 2;
                } else if (c.is(j, "=")) {
                    try c.types.put(c.a, name, c.at(j + 1));
                }
                if (c.is(j, "=")) if (c.value(j + 1)) |tag| {
                    if (c.is(try c.valueEnd(j + 1), ";")) try c.vars.put(c.a, name, tag);
                };
            }
            if (c.is(i, "match")) if (c.value(i + 1)) |tag| {
                const open = try c.valueEnd(i + 1);
                if (c.is(open, "{")) try c.arms(open, tag);
            };
            if (c.is(i, "return")) if (f.tag) |tag| {
                var j = i + 1;
                while (j < f.end and !c.is(j, ";") and !c.is(j, ",") and !c.is(j, "}")) j = try c.step(j);
                try c.wrap(i + 1, j, tag, 0);
            };
        }
        if (f.tag) |tag| try c.tail(f.body + 1, f.end, tag, 0);
        i = f.body + 1;
        while (i < f.end) : (i += 1) {
            if (!c.is(i + 1, "(")) continue;
            const from = c.funcs.get(c.at(i)) orelse continue;
            const end = try c.valueEnd(i);
            if (c.is(end, "?")) try c.convert(i, end, from, f.tag orelse return error.UnionTypeMismatch, true);
        }
    }
};

pub fn transform(gpa: Alloc, src: Str) Error!?[]u8 {
    if (std.mem.indexOfScalar(u8, src, '|') == null) return null;
    var arena = std.heap.ArenaAllocator.init(gpa);
    defer arena.deinit();
    const a = arena.allocator();
    const t = try lang.codeTokens(a, src);
    var c: Context = .{ .a = a, .t = t, .src = src };
    var functions: std.ArrayList(Function) = .empty;
    var defs: std.ArrayList(u8) = .empty;
    var seen: std.StringHashMapUnmanaged(void) = .empty;
    var i: usize = 0;
    while (i < t.len) : (i += 1) {
        if (!c.is(i, "fn")) continue;
        var params = i + 2;
        if (c.is(params, "<")) params = try lang.match(t, params) + 1;
        if (!c.is(params, "(")) continue;
        var j = try c.step(params);
        var tag: ?Tag = null;
        if (c.is(j, "->") and c.is(j + 2, "|")) {
            const start = j + 1;
            j = start;
            var name: std.ArrayList(u8) = .empty;
            try name.appendSlice(a, "__BlazeUnion");
            var members: std.ArrayList(Str) = .empty;
            while (true) {
                const m = c.at(j);
                if (m.len == 0 or !lang.isIdentStart(m[0])) return error.InvalidBlazeSyntax;
                for (members.items) |prev| if (eq(prev, m)) return error.UnionTypeMismatch;
                try members.append(a, m);
                try name.print(a, "_{s}", .{m});
                j += 1;
                if (!c.is(j, "|")) break;
                j += 1;
            }
            tag = .{ .name = name.items, .members = members.items };
            try c.funcs.put(a, c.at(i + 1), tag.?);
            try c.edit(start, j, "{s}", .{name.items});
            if (!(try seen.getOrPut(a, name.items)).found_existing) {
                try defs.print(a, "enum {s} {{ ", .{name.items});
                for (members.items) |m| try defs.print(a, "V_{s}({s}), ", .{ m, m });
                try defs.appendSlice(a, "}\n");
            }
        }
        while (j < t.len and !c.is(j, "{") and !c.is(j, ";")) j = try c.step(j);
        if (!c.is(j, "{")) continue;
        const end = try lang.match(t, j);
        try functions.append(a, .{ .params = params, .body = j, .end = end, .tag = tag });
        i = end;
    }
    if (defs.items.len == 0) return null;
    for (functions.items) |f| try c.process(f);
    const at = lang.findInsertAfterInnerAttrs(src);
    try c.edits.append(a, .{ .start = at, .end = at, .value = defs.items });
    std.mem.sort(Edit, c.edits.items, {}, Edit.before);
    var out: std.ArrayList(u8) = .empty;
    errdefer out.deinit(gpa);
    var cursor: usize = 0;
    for (c.edits.items) |e| {
        if (e.start < cursor) return error.InvalidBlazeSyntax;
        try out.appendSlice(gpa, src[cursor..e.start]);
        try out.appendSlice(gpa, e.value);
        cursor = e.end;
    }
    try out.appendSlice(gpa, src[cursor..]);
    return try out.toOwnedSlice(gpa);
}

test "tuple and typed local returns preserve error payload" {
    const a = std.testing.allocator;
    const src =
        \\struct E(i64);
        \\fn f(x:i64) -> i64 | E {
        \\    let e: E = E(x);
        \\    if x == 0 { return e; }
        \\    if x > 10 { E(1) } else { x }
        \\}
    ;
    const out = (try transform(a, src)) orelse return error.InvalidBlazeSyntax;
    defer a.free(out);
    for ([_]Str{ "V_E(e)", "V_E(E(1))", "V_i64(x)" }) |part|
        try std.testing.expect(std.mem.indexOf(u8, out, part) != null);
}

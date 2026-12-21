const std = @import("std");
const lang = @import("mod.zig");
const T = lang.Token;
const E = lang.Error;
const S = []const u8;
const A = std.mem.Allocator;
const Buf = std.ArrayList(u8);
const bad = error.InvalidBlazeSyntax;
const overflow = error.ComptimeEvalError;

pub const Field = struct {
    name: S,
    ty: S,
    col: S = "",
    tag: ?i64 = null,
    arity: usize = 0,
};
pub const Record = struct { fields: []const Field, enumeration: bool = false };
pub const Records = std.StringHashMapUnmanaged(Record);

pub fn enumeration(a: A, src: S, t: []const T) E!Record {
    var fields: std.ArrayList(Field) = .empty;
    var i: usize = 0;
    var next: ?i64 = 0;
    while (i < t.len) {
        const name = t[i].text;
        if (!lang.isIdentStart(name[0])) return bad;
        i += 1;
        var payload: S = "()";
        var count: usize = 0;
        if (i < t.len and (t[i].is("(") or t[i].is("{"))) {
            const end = try lang.match(t, i);
            payload = src[t[i].start..t[end].end];
            i += 1;
            var angles: usize = 0;
            while (i < end) : (i += 1) {
                if (t[i].is("(") or t[i].is("[") or t[i].is("{")) i = try lang.match(t, i) else if (t[i].is("<")) angles += 1 else if (t[i].is(">") or t[i].is(">>")) angles -|= t[i].text.len;
                if (angles == 0 and t[i].is(",")) count += 1;
            }
            if (!t[end - 1].is(",") and !t[end - 1].is("(") and !t[end - 1].is("{")) count += 1;
            i += 1;
        }
        if (i < t.len and t[i].is("=")) {
            i += 1;
            const neg = i < t.len and t[i].is("-");
            if (neg) i += 1;
            if (i >= t.len) return bad;
            const digits = if (neg) try std.mem.concat(a, u8, &.{ "-", t[i].text }) else t[i].text;
            next = std.fmt.parseInt(i64, digits, 0) catch return overflow;
            i += 1;
        }
        const tag = next orelse return overflow;
        try fields.append(a, .{ .name = name, .ty = payload, .tag = tag, .arity = count });
        next = std.math.add(i64, tag, 1) catch null;
        if (i < t.len and !t[i].is(",")) return bad;
        i += 1;
    }
    return .{ .fields = fields.items, .enumeration = true };
}

const Layout = struct { size: usize, alignment: usize };
fn aligned(n: usize, b: usize) E!usize {
    return (std.math.add(usize, n, b - 1) catch return overflow) & ~(b - 1);
}
const primitive = std.StaticStringMap(usize).initComptime(.{
    .{ "bool", 1 }, .{ "u8", 1 }, .{ "i8", 1 }, .{ "u16", 2 }, .{ "i16", 2 }, .{ "char", 4 }, .{ "u32", 4 }, .{ "i32", 4 }, .{ "f32", 4 }, .{ "u64", 8 }, .{ "i64", 8 }, .{ "f64", 8 }, .{ "usize", 8 }, .{ "isize", 8 }, .{ "u128", 16 }, .{ "i128", 16 },
});
const Sequence = struct { element: S, n: ?usize };
fn sequence(a: A, ty: S) E!?Sequence {
    if (ty.len == 0 or (ty[0] != '[' and ty[0] != '&')) return null;
    const t = try lang.tokenize(a, ty);
    const b: usize = @intFromBool(t[0].is("&"));
    if (t.len < b + 3 or !t[b].is("[") or try lang.match(t, b) != t.len - 1) return null;
    const array = t.len >= b + 5 and t[t.len - 3].is(";");
    const last = if (array) t.len - 4 else t.len - 2;
    return .{ .element = ty[t[b + 1].start..t[last].end], .n = if (array) std.fmt.parseInt(usize, t[t.len - 2].text, 0) catch return overflow else null };
}

// Declaration-order layout for the 64-bit Blaze targets. Unknown layout
// never prevents name-only reflection and never produces a guessed offset.
const Context = struct {
    a: A,
    records: Records,
    fuel: usize = 65536,
    fn layout(c: *Context, ty: S, depth: usize) E!Layout {
        if (depth > 64 or c.fuel == 0) return overflow;
        c.fuel -= 1;
        if (primitive.get(ty)) |n| return .{ .size = n, .alignment = n };
        if (try sequence(c.a, ty)) |seq| {
            if (ty[0] == '&') return .{ .size = if (seq.n == null) 16 else 8, .alignment = 8 };
            const el = try c.layout(seq.element, depth + 1);
            return .{ .size = std.math.mul(usize, el.size, seq.n orelse return bad) catch return overflow, .alignment = el.alignment };
        }
        const rec = c.records.get(ty) orelse return error.ReflectUnknownStruct;
        if (rec.enumeration) return bad;
        return c.prefix(rec.fields, depth);
    }
    fn prefix(c: *Context, fields: []const Field, depth: usize) E!Layout {
        var n: usize = 0;
        var alignment: usize = 1;
        for (fields) |f| {
            const l = try c.layout(f.ty, depth + 1);
            n = std.math.add(usize, try aligned(n, l.alignment), l.size) catch return overflow;
            alignment = @max(alignment, l.alignment);
        }
        return .{ .size = if (depth == 0) n else try aligned(n, alignment), .alignment = alignment };
    }
};
const Property = enum { name, index, ty, type_name, offset, alignment, size, discriminant, payload, payload_count, kind, bits, signed, element, len };
const keys = std.StaticStringMap(Property).initComptime(.{
    .{ "name", .name }, .{ "index", .index }, .{ "ty", .ty }, .{ "type", .ty }, .{ "type_name", .type_name }, .{ "offset", .offset }, .{ "align", .alignment }, .{ "alignment", .alignment }, .{ "size", .size }, .{ "discriminant", .discriminant }, .{ "payload", .payload }, .{ "payload_count", .payload_count }, .{ "kind", .kind }, .{ "bits", .bits }, .{ "signed", .signed }, .{ "element", .element }, .{ "len", .len },
});
pub fn member(a: A, records: Records, out: *Buf, fs: []const Field, i: usize, key: S) E!void {
    const f = fs[i];
    var c = Context{ .a = a, .records = records };
    const k = keys.get(key) orelse return bad;
    switch (k) {
        .name => try out.print(a, "\"{s}\"", .{f.name}),
        .index => try out.print(a, "{d}", .{i}),
        .discriminant => try out.print(a, "{d}", .{f.tag orelse return bad}),
        .payload, .payload_count => {
            if (f.tag == null) return bad;
            if (k == .payload) try quoted(a, out, f.ty) else try out.print(a, "{d}", .{f.arity});
        },
        .ty, .type_name, .offset, .alignment, .size => {
            if (f.tag != null) return bad;
            if (k == .ty) return out.appendSlice(a, f.ty);
            if (k == .type_name) return quoted(a, out, f.ty);
            const l = try c.layout(f.ty, 1);
            const n = if (k == .offset) try aligned((try c.prefix(fs[0..i], 0)).size, l.alignment) else if (k == .size) l.size else l.alignment;
            try out.print(a, "{d}", .{n});
        },
        else => return bad,
    }
}
fn quoted(a: A, out: *Buf, s: S) E!void {
    try out.append(a, '"');
    for (s) |b| {
        if (b == '"' or b == '\\') try out.append(a, '\\');
        try out.append(a, b);
    }
    try out.append(a, '"');
}

pub const Query = struct {
    ty: S,
    key: usize,
    pub fn collection(q: Query, records: Records, p: []const T) E![]const Field {
        const rec = records.get(q.ty) orelse return error.ReflectUnknownStruct;
        if (!p[q.key].is(if (rec.enumeration) "variants" else "fields")) return bad;
        return rec.fields;
    }
    pub fn emit(q: Query, a: A, records: Records, p: []const T, out: *Buf) E!usize {
        const i = q.key;
        const prop = p[i];
        if (prop.is("fields") or prop.is("variants")) {
            const fs = try q.collection(records, p);
            if (i + 4 < p.len and p[i + 1].is(".") and p[i + 2].is("len") and p[i + 3].is("(") and p[i + 4].is(")")) {
                try out.print(a, "{d}", .{fs.len});
                return i + 4;
            }
            if (i + 5 >= p.len or !p[i + 1].is("[") or !p[i + 3].is("]") or !p[i + 4].is(".")) return bad;
            const idx = std.fmt.parseInt(usize, p[i + 2].text, 0) catch return overflow;
            if (idx >= fs.len) return overflow;
            try member(a, records, out, fs, idx, p[i + 5].text);
            return i + 5;
        }
        var c = Context{ .a = a, .records = records };
        const seq = try sequence(a, q.ty);
        const rec = records.get(q.ty);
        const integer = primitive.has(q.ty) and (q.ty[0] == 'i' or q.ty[0] == 'u');
        if (seq == null and rec == null and !primitive.has(q.ty)) return error.ReflectUnknownStruct;
        const k = keys.get(prop.text) orelse return bad;
        switch (k) {
            .kind => try quoted(a, out, if (rec) |r| if (r.enumeration) "enum" else "struct" else if (seq) |s| if (s.n == null) "slice" else "array" else if (integer) "integer" else return bad),
            .name => try quoted(a, out, q.ty),
            .bits, .signed => {
                if (!integer) return bad;
                if (k == .bits) try out.print(a, "{d}", .{primitive.get(q.ty).? * 8}) else try out.appendSlice(a, if (q.ty[0] == 'i') "true" else "false");
            },
            .size, .alignment => {
                const l = try c.layout(q.ty, 1);
                try out.print(a, "{d}", .{if (k == .size) l.size else l.alignment});
            },
            .element => try quoted(a, out, (seq orelse return bad).element),
            .len => try out.print(a, "{d}", .{(seq orelse return bad).n orelse return bad}),
            else => return bad,
        }
        return i;
    }
};
pub fn query(src: S, p: []const T) E!?Query {
    const b: usize = if (p.len >= 5 and p[0].is("bstd") and p[1].is("::") and p[2].is("reflect") and p[3].is("::")) 4 else 0;
    if (p.len < b + 3 or !p[b].is("type_info") or !p[b + 1].is("::") or !p[b + 2].is("<")) return null;
    const e = try lang.match(p, b + 2);
    if (e == b + 3 or e + 4 >= p.len or !p[e + 1].is("(") or !p[e + 2].is(")") or !p[e + 3].is(".")) return bad;
    return .{ .ty = src[p[b + 3].start..p[e - 1].end], .key = e + 4 };
}

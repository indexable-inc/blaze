//! Manifest projection. A.b.c, [A.b] c and [A] b = { c = ... }
//! share one table. Arrays of tables retain separate occurrences.
const std = @import("std");
const Cursor = @import("manifest_toml.zig").TomlCursor;
const A = std.mem.Allocator;
const S = []const u8;
const ArrayList = std.ArrayList;
const mem = std.mem;

pub const Field = struct {
    key: S,
    value: S = "",
    quoted: bool = false,
    array: ?[]const S = null,
};

pub const Table = struct {
    path: []const S,
    fields: []const Field = &.{},
    multiple: bool = false,

    pub fn is(t: Table, key: S) bool {
        return t.path.len == 1 and eq(t.path[0], key);
    }

    /// The rest of its path after `header`, or null if it does not begin with that.
    pub fn below(t: Table, header: []const S) ?[]const S {
        if (t.path.len < header.len) return null;
        for (header, t.path[0..header.len]) |x, y| if (!eq(x, y)) return null;
        return t.path[header.len..];
    }

    pub fn field(t: Table, key: S) ?Field {
        for (t.fields) |f| if (eq(f.key, key)) return f;
        return null;
    }

    pub fn unique(t: Table, key: S) error{DuplicateField}!?Field {
        var found: ?Field = null;
        for (t.fields) |f| {
            if (!eq(f.key, key)) continue;
            if (found != null) return error.DuplicateField;
            found = f;
        }
        return found;
    }

    pub fn get(t: Table, key: S) ?S {
        const f = t.field(key) orelse return null;
        return if (f.array == null) f.value else null;
    }

    pub fn list(t: Table, key: S) ?[]const S {
        return (t.field(key) orelse return null).array;
    }
};

fn eq(x: S, y: S) bool {
    return mem.eql(u8, x, y);
}

const Builder = struct {
    path: []const S,
    fields: ArrayList(Field) = .empty,
    multiple: bool,
};
const Parser = struct {
    a: A,
    c: Cursor,
    rows: ArrayList(Builder) = .empty,
    names: std.StringHashMapUnmanaged(usize) = .empty,

    fn table(p: *Parser, path: []const S, multiple: bool) !usize {
        const encoded = try mem.join(p.a, "\x00", path);
        const entry = try p.names.getOrPut(p.a, encoded);
        if (entry.found_existing and !multiple) return entry.value_ptr.*;
        entry.value_ptr.* = p.rows.items.len;
        try p.rows.append(p.a, .{ .path = try p.a.dupe(S, path), .multiple = multiple });
        return entry.value_ptr.*;
    }

    fn eat(p: *Parser, ch: u8) bool {
        if (p.c.peek() != ch) return false;
        p.c.pos += 1;
        return true;
    }

    fn string(p: *Parser) !S {
        const quote = p.c.peek();
        const start = p.c.pos;
        const s = try p.c.readStringValue(p.a);
        if (p.c.pos - start < 2 or p.c.src[p.c.pos - 1] != quote) return error.ManifestUnclosedString;
        // TOML permits one or two literal quotes immediately before the closing triple.
        const delimiter = [_]u8{ quote, quote, quote };
        if (mem.startsWith(u8, p.c.src[start..], &delimiter)) {
            if (p.c.pos - start < 6 or !mem.endsWith(u8, p.c.src[start..p.c.pos], &delimiter)) {
                return error.ManifestUnclosedString;
            }
            const end = p.c.pos;
            while (p.c.pos - end < 2 and p.eat(quote)) {}
            if (p.c.pos > end) return mem.concat(p.a, u8, &.{ s, p.c.src[end..p.c.pos] });
        }
        return s;
    }

    fn pathParts(p: *Parser, base: []const S, buf: *[48]S) ![]const S {
        var n = base.len;
        @memcpy(buf[0..n], base);
        while (true) {
            if (n >= buf.len) return error.ManifestNesting;
            p.c.skipHorizWs();
            const key = if (p.c.peek() == '"' or p.c.peek() == '\'') try p.string() else blk: {
                const start = p.c.pos;
                while (std.ascii.isAlphanumeric(p.c.peek()) or p.c.peek() == '_' or p.c.peek() == '-') p.c.pos += 1;
                if (start == p.c.pos) return error.ManifestKey;
                break :blk p.c.src[start..p.c.pos];
            };
            if (mem.indexOfScalar(u8, key, 0) != null) return error.ManifestKey;
            buf[n] = key;
            n += 1;
            p.c.skipHorizWs();
            if (!p.eat('.')) return buf[0..n];
        }
    }

    fn array(p: *Parser) ![]const S {
        var items: ArrayList(S) = .empty;
        while (true) {
            p.c.skipWsAndComments();
            if (p.eat(']')) return items.items;
            if (p.c.peek() == '"' or p.c.peek() == '\'') {
                try items.append(p.a, try p.string());
            } else {
                // Metadata may contain arbitrarily nested arrays and objects.
                if (p.c.peek() == '[' or p.c.peek() == '{') {
                    p.c.skipValue();
                } else {
                    const start = p.c.pos;
                    while (!p.c.eof() and p.c.peek() != ',' and p.c.peek() != ']' and p.c.peek() != '#') p.c.pos += 1;
                    if (start == p.c.pos) return error.ManifestArray;
                }
                return error.ManifestNonStringArray;
            }
            p.c.skipWsAndComments();
            if (p.eat(']')) return items.items;
            if (!p.eat(',')) return error.ManifestArray;
        }
    }

    fn assign(p: *Parser, idx: usize, key: ?*Key) anyerror!void {
        const base = p.rows.items[idx].path;
        const start_key = p.c.pos;
        var buf: [48]S = undefined;
        const parts = try p.pathParts(base, &buf);
        if (key) |k| k.* = .{
            .raw = mem.trimEnd(u8, p.c.src[start_key..p.c.pos], " \t"),
            .parts = try p.a.dupe(S, parts[base.len..]),
        };
        if (!p.eat('=')) return error.ManifestAssignment;
        p.c.skipHorizWs();
        if (p.eat('{')) {
            const row = try p.table(parts, false);
            while (true) {
                p.c.skipWsAndComments();
                if (p.eat('}')) break;
                try p.assign(row, null);
                p.c.skipWsAndComments();
                if (p.eat('}')) break;
                if (!p.eat(',')) return error.ManifestInlineTable;
            }
            return;
        }
        const row = if (parts.len == base.len + 1) idx else try p.table(parts[0 .. parts.len - 1], false);
        var f: Field = .{ .key = parts[parts.len - 1] };
        if (p.eat('[')) {
            const start = p.c.pos - 1;
            f.array = p.array() catch |err| blk: {
                if (err != error.ManifestNonStringArray) return err;
                for (parts) |part| {
                    if (eq(part, "metadata")) {
                        p.c.pos = start;
                        p.c.skipValue();
                        break :blk null;
                    }
                }
                return err;
            };
        } else if (p.c.peek() == '"' or p.c.peek() == '\'') {
            f.quoted = true;
            f.value = try p.string();
        } else {
            f.value = try p.c.readStringValue(p.a);
            if (f.value.len == 0) return error.ManifestEmptyValue;
        }
        try p.rows.items[row].fields.append(p.a, f);
    }
};

/// All storage belongs to the caller's arena. Strings borrow the source.
pub fn parse(a: A, src: S) ![]const Table {
    return parseWithSpans(a, src, null);
}

const Key = struct { raw: S, parts: []const S };

/// Top-level statements in source order, before projecting dotted keys.
pub const Span = struct {
    start: usize,
    end: usize,
    key: Key,
    table: ?usize,
    multiple: bool,
};

pub fn parseWithSpans(a: A, src: S, spans: ?*ArrayList(Span)) ![]const Table {
    var decoded: std.heap.ArenaAllocator.State = .init;
    var p: Parser = .{
        .a = a,
        .c = .{ .decoded = &decoded, .src = src, .pos = if (mem.startsWith(u8, src, "\xef\xbb\xbf")) 3 else 0 },
    };
    var current = try p.table(&.{}, false);
    while (true) {
        p.c.skipWsAndComments();
        if (p.c.eof()) break;
        const start = p.c.pos;
        var key: Key = undefined;
        const header = p.eat('[');
        const multiple = header and p.eat('[');
        if (header) {
            const key_start = p.c.pos;
            var buf: [48]S = undefined;
            current = try p.table(try p.pathParts(&.{}, &buf), multiple);
            key = .{
                .raw = mem.trim(u8, src[key_start..p.c.pos], " \t"),
                .parts = p.rows.items[current].path,
            };
            if (!p.eat(']') or (multiple and !p.eat(']'))) return error.ManifestHeader;
        } else try p.assign(current, if (spans != null) &key else null);
        p.c.skipHorizWs();
        if (!p.c.eof() and p.c.peek() != '#' and p.c.peek() != '\r' and p.c.peek() != '\n') {
            return error.ManifestTrailingInput;
        }
        if (spans) |out| {
            var line = p.c;
            line.skipLine();
            try out.append(a, .{
                .start = start,
                .end = line.pos,
                .key = key,
                .table = if (header) current else null,
                .multiple = multiple,
            });
        }
    }
    const out = try a.alloc(Table, p.rows.items.len);
    for (out, p.rows.items) |*t, row| t.* = .{ .path = row.path, .fields = row.fields.items, .multiple = row.multiple };
    return out;
}

test "rust.package multiline values ending in quotes" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const tables = try parse(arena.allocator(),
        \\description = """
        \\a "word""""
    );
    try std.testing.expectEqualStrings("a \"word\"", tables[0].get("description").?);
}

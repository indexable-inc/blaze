//! Arena-backed structural view shared by native derives. No source edit
//! escapes until the complete item and all its derives have been accepted.
const std = @import("std");
const lang = @import("../mod.zig");
const S = []const u8;
const A = std.mem.Allocator;
const T = lang.Token;
const E = error{ OutOfMemory, Decline };

pub const Kind = enum { named, tuple, unit, enumeration };
pub const Field = struct { name: S, ty: S, attrs: S = "" };
pub const Variant = struct { name: S, attrs: S = "", kind: Kind, fields: []const Field = &.{}, value: S = "" };
pub const Item = struct {
    name: S,
    attrs: S = "",
    kind: Kind,
    fields: []const Field = &.{},
    variants: []const Variant = &.{},
    end: usize,
    derives: []const S,
    clean: S,
};

const Attr = enum { preserve, derive, helper, repr };
const attributes = std.StaticStringMap(Attr).initComptime(.{
    .{ "allow", .preserve }, .{ "doc", .preserve },  .{ "deny", .preserve },  .{ "warn", .preserve },
    .{ "repr", .repr },      .{ "derive", .derive }, .{ "default", .helper }, .{ "serde", .helper },
    .{ "error", .helper },   .{ "from", .helper },   .{ "source", .helper },  .{ "arg", .helper },
});

const Parser = struct {
    a: A,
    src: S,
    ts: []const T,
    i: usize,
    cursor: usize,
    clean: std.ArrayList(u8) = .empty,
    opts: lang.TransformOptions,
    derives: std.ArrayList(S) = .empty,
    helpers: std.ArrayList(S) = .empty,

    fn at(p: *Parser, s: S) bool {
        return p.i < p.ts.len and p.ts[p.i].is(s);
    }
    fn take(p: *Parser, s: S) bool {
        if (!p.at(s)) return false;
        p.i += 1;
        return true;
    }
    fn ident(p: *Parser) E!S {
        if (p.i >= p.ts.len or !lang.isIdentStart(p.ts[p.i].text[0])) return error.Decline;
        p.i += 1;
        return p.ts[p.i - 1].text;
    }
    fn attrs(p: *Parser, context: enum { item, field, variant }) E!S {
        const outer = context == .item;
        var raw: std.ArrayList(u8) = .empty;
        while (p.take("#")) {
            const begin = p.ts[p.i - 1].start;
            if (!p.at("[")) return error.Decline;
            const close = lang.match(p.ts, p.i) catch return error.Decline;
            p.i += 1;
            if (p.i == close) return error.Decline;
            const name = try p.ident();
            const kind = attributes.get(name) orelse return error.Decline;
            for (p.ts[p.i..close]) |t| if (t.is("$") or t.is("!") or t.is("packed")) return error.Decline;
            switch (kind) {
                .derive => {
                    if (!outer or !p.take("(") or p.at(")")) return error.Decline;
                    while (!p.take(")")) {
                        const d = try p.ident();
                        if (p.derives.items.len >= 64) return error.Decline;
                        for (p.derives.items) |old| if (std.mem.eql(u8, old, d)) return error.Decline;
                        try p.derives.append(p.a, d);
                        if (!p.take(",") and !p.at(")")) return error.Decline;
                    }
                    if (p.i != close) return error.Decline;
                },
                .repr => if (!outer) return error.Decline,
                .helper => {
                    if (std.mem.eql(u8, name, "default") and (context != .variant or p.i != close)) return error.Decline;
                    if (std.mem.eql(u8, name, "arg") and context != .field) return error.Decline;
                    try p.helpers.append(p.a, name);
                },
                .preserve => {},
            }
            const end = p.ts[close].end;
            if (kind != .derive) try raw.appendSlice(p.a, p.src[begin..end]);
            if (kind == .derive or (kind == .helper and p.stripHelper(name))) {
                try p.clean.appendSlice(p.a, p.src[p.cursor..begin]);
                p.cursor = end;
            }
            p.i = close + 1;
        }
        return raw.items;
    }
    fn stripHelper(p: *Parser, name: S) bool {
        const crate: S = if (std.mem.eql(u8, name, "serde")) "serde_derive" else if (std.mem.eql(u8, name, "arg")) "clap_derive" else if (std.mem.eql(u8, name, "default")) blk: {
            if (p.opts.native_markers) return false;
            break :blk "std";
        } else "thiserror-impl";
        return @import("registry.zig").enabled(p.opts.patches, crate);
    }
    fn visibility(p: *Parser) E!void {
        if (p.take("pub") and p.at("(")) p.i = 1 + (lang.match(p.ts, p.i) catch return error.Decline);
    }
    fn fieldType(p: *Parser, close: S) E!S {
        const start = p.i;
        var depth: usize = 0;
        while (p.i < p.ts.len) : (p.i += 1) {
            if (depth == 0 and (p.at(",") or p.at(close))) break;
            if (p.at("!") or p.at("$") or p.at("#") or p.at(";") or p.at("{") or p.at("}")) return error.Decline;
            if (p.at("(") or p.at("[")) {
                const end = lang.match(p.ts, p.i) catch return error.Decline;
                for (p.ts[p.i..end]) |t| if (t.is("#") or t.is("$") or t.is("!")) return error.Decline;
                p.i = end;
            } else if (p.at("<")) depth += 1 else if (p.at(">") or p.at(">>")) {
                const n = p.ts[p.i].text.len;
                if (depth < n) return error.Decline;
                depth -= n;
            }
        }
        if (start == p.i or depth != 0) return error.Decline;
        return p.src[p.ts[start].start..p.ts[p.i - 1].end];
    }
    fn shape(p: *Parser, name: S, metadata: S, variant: bool) E!Variant {
        const kind: Kind = if (p.take("{")) .named else if (p.take("(")) .tuple else .unit;
        var result: Variant = .{ .name = name, .attrs = metadata, .kind = kind };
        if (kind == .unit) {
            if (variant and p.take("=")) {
                const start = p.i;
                _ = p.take("-");
                if (p.i >= p.ts.len or !std.ascii.isDigit(p.ts[p.i].text[0])) return error.Decline;
                result.value = p.src[p.ts[start].start..p.ts[p.i].end];
                p.i += 1;
            }
            return result;
        }
        const close: S = if (kind == .named) "}" else ")";
        var fields: std.ArrayList(Field) = .empty;
        while (!p.take(close)) {
            const raw = try p.attrs(.field);
            if (!variant) try p.visibility();
            const key = if (kind == .named) try p.ident() else try std.fmt.allocPrint(p.a, "{d}", .{fields.items.len});
            if (kind == .named and !p.take(":")) return error.Decline;
            try fields.append(p.a, .{ .name = key, .attrs = raw, .ty = try p.fieldType(close) });
            if (!p.take(",") and !p.at(close)) return error.Decline;
        }
        result.fields = fields.items;
        return result;
    }
    fn item(p: *Parser) E!Item {
        const start = p.i;
        const raw = try p.attrs(.item);
        if (p.derives.items.len == 0) return error.Decline;
        try p.visibility();
        const enumeration = p.take("enum");
        if (!enumeration and !p.take("struct")) return error.Decline;
        const name = try p.ident();
        var variants: std.ArrayList(Variant) = .empty;
        var base: Variant = .{ .name = name, .kind = .enumeration };
        if (enumeration) {
            if (!p.take("{")) return error.Decline;
            while (!p.take("}")) {
                const metadata = try p.attrs(.variant);
                const v = try p.ident();
                try variants.append(p.a, try p.shape(v, metadata, true));
                if (!p.take(",") and !p.at("}")) return error.Decline;
            }
        } else {
            base = try p.shape(name, raw, false);
            if (base.kind != .named and !p.take(";")) return error.Decline;
        }
        for (p.ts[start..p.i], start..) |t, index| {
            if (t.is("$") or (t.is("crate") and index + 1 < p.i and p.ts[index + 1].is("::"))) return error.Decline;
        }
        for (p.helpers.items) |h| {
            for (p.derives.items) |d| {
                if (std.mem.eql(u8, h, "serde")) {
                    if (std.mem.eql(u8, d, "Serialize") or std.mem.eql(u8, d, "Deserialize")) break;
                } else if (std.mem.eql(u8, h, "arg")) {
                    if (std.mem.eql(u8, d, "Parser") or std.mem.eql(u8, d, "Args")) break;
                } else if (std.mem.eql(u8, h, "default")) {
                    if (enumeration and std.mem.eql(u8, d, "Default")) break;
                } else if (std.mem.eql(u8, d, "Error")) break;
            } else return error.Decline;
        }
        const tail = p.src[p.cursor..p.ts[p.i - 1].end];
        try p.clean.appendSlice(p.a, tail);
        return .{ .name = name, .kind = base.kind, .attrs = raw, .fields = base.fields, .variants = variants.items, .clean = p.clean.items, .end = p.i, .derives = p.derives.items };
    }
};

pub fn parse(a: A, s: S, ts: []const T, start: usize, opts: lang.TransformOptions) error{OutOfMemory}!?Item {
    if (start >= ts.len) return null;
    var p: Parser = .{ .opts = opts, .a = a, .src = s, .ts = ts, .i = start, .cursor = ts[start].start };
    return p.item() catch |err| switch (err) {
        error.Decline => null,
        error.OutOfMemory => error.OutOfMemory,
    };
}

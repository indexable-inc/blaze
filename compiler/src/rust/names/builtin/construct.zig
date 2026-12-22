//! Structural derive bodies. Matching both variants tests the discriminants
//! even with explicit repr values and leaves uninhabited variants unreachable.
const std = @import("std");
const Crate = @import("../crate.zig").Crate;
const Place = @import("../defs.zig").Place;
const tree = @import("../../syntax/tree.zig");
const tt = @import("../tt.zig");
const Str = []const u8;
const Kind = enum { clone, default, equal };

pub fn write(c: *const Crate, p: Place, out: *std.ArrayList(u8), kind: Kind, packed_: bool, method: Str) !void {
    const w: Writer = .{
        .c = c,
        .t = c.ast(p.buffer),
        .v = c.view(p.buffer),
        .out = out,
        .kind = kind,
        .method = method,
        .is_packed = packed_,
    };
    switch (w.t.get(p.node)) {
        .item_struct => |x| try w.body(null, try w.shape(x.data)),
        .item_enum => |x| try w.enumeration(w.t.list(x.variants)),
        .item_union => return error.UnionDerive,
        else => return error.InvalidDeriveTarget,
    }
}

const Shape = struct {
    open: Str,
    close: Str,
    fields: []const tree.Index,
};

const Writer = struct {
    c: *const Crate,
    t: *const tree.Tree,
    v: tt.View,
    out: *std.ArrayList(u8),
    kind: Kind,
    method: Str,
    is_packed: bool,

    fn put(w: Writer, s: Str) !void {
        try w.out.appendSlice(w.c.a, s);
    }

    fn ident(w: Writer, tok: tree.Token) !void {
        const i = @backingInt(tok);
        if (w.v.tokens.tags[i] == .raw_ident) try w.put("r#");
        try w.put(w.v.word(i));
    }

    fn place(w: Writer, n: tree.Index) Place {
        return .{ .buffer = w.v.buffer, .node = n };
    }

    fn shape(w: Writer, data: tree.Index) !Shape {
        if (data == .none) return error.MissingDeriveData;
        return switch (w.t.get(data)) {
            .data_unit => .{ .open = "", .close = "", .fields = &.{} },
            .data_record => |x| .{ .open = "{", .close = "}", .fields = w.t.list(x.fields) },
            .data_tuple => |x| .{ .open = "(", .close = ")", .fields = w.t.list(x.fields) },
            else => error.InvalidDeriveData,
        };
    }

    fn constructor(w: Writer, name: ?tree.Token) !void {
        try w.put("Self");
        if (name) |tok| {
            try w.put("::");
            try w.ident(tok);
        }
    }

    fn label(w: Writer, field: ?tree.Token) !void {
        if (field) |tok| {
            try w.ident(tok);
            try w.put(": ");
        }
    }

    fn binding(w: Writer, side: Str, index: usize) !void {
        try w.out.print(w.c.a, "__{s}_{d}", .{ side, index });
    }

    fn pattern(w: Writer, name: tree.Token, data: Shape, side: Str) !void {
        try w.constructor(name);
        try w.put(data.open);
        var i: usize = 0;
        for (data.fields) |n| {
            if (!w.c.active(w.place(n))) continue;
            try w.label(w.t.as(.field, n).name.unwrap());
            try w.binding(side, i);
            try w.put(",");
            i += 1;
        }
        try w.put(data.close);
    }

    fn access(w: Writer, field: ?tree.Token, side: Str, i: usize) !void {
        if (w.is_packed) try w.put("({");
        try w.put(side);
        try w.put(".");
        if (field) |tok| try w.ident(tok) else try w.out.print(w.c.a, "{d}", .{i});
        if (w.is_packed) try w.put("})");
    }

    fn body(w: Writer, name: ?tree.Token, data: Shape) !void {
        if (w.kind != .equal) {
            try w.constructor(name);
            try w.put(data.open);
        }
        var i: usize = 0;
        for (data.fields) |n| {
            if (!w.c.active(w.place(n))) continue;
            const f = w.t.as(.field, n);
            const field = f.name.unwrap();
            switch (w.kind) {
                .equal => {
                    if (i != 0) try w.put(" && ");
                    if (name != null) try w.binding("a", i) else try w.access(field, "self", i);
                    try w.put(" == ");
                    if (name != null) try w.binding("b", i) else try w.access(field, "other", i);
                },
                .clone, .default => {
                    if (w.kind == .default and f.default != .none) return error.DefaultFieldInitializer;
                    try w.label(field);
                    try w.put("__Trait::");
                    try w.put(w.method);
                    try w.put("(");
                    if (w.kind == .clone) {
                        if (name != null) {
                            try w.binding("a", i);
                        } else {
                            try w.put("&");
                            try w.access(field, "self", i);
                        }
                    }
                    try w.put("),");
                },
            }
            i += 1;
        }
        if (w.kind != .equal) try w.put(data.close) else if (i == 0) try w.put("true");
    }

    fn defaultVariant(w: Writer, variants: []const tree.Index) !void {
        var chosen: ?tree.Token = null;
        for (variants) |n| {
            const at = w.place(n);
            if (!w.c.active(at)) continue;
            const owner = w.c.owners.get(at) orelse return error.MissingVariantOwner;
            const row = w.c.row(owner);
            const d = if (row.kind == .constructor) row.parent else owner;
            const variant = w.t.as(.variant, n);
            var non_exhaustive = false;
            var marked = false;
            for (w.c.attrs(d)) |attr| {
                if (w.t.tag(attr.node) != .attr) continue;
                const a = w.t.as(.attr, attr.node);
                const path = w.t.as(.path, a.path);
                if (path.global == .yes or path.segments.len != 1) continue;
                const key = w.v.word(@backingInt(w.t.token(w.t.list(path.segments)[0])));
                if (std.mem.eql(u8, key, "non_exhaustive")) non_exhaustive = true;
                if (!std.mem.eql(u8, key, "default")) continue;
                if (marked or chosen != null) return error.DuplicateDefaultVariant;
                if (a.args.start != a.args.end) return error.InvalidDefaultAttribute;
                marked = true;
            }
            if (!marked) continue;
            if (non_exhaustive or variant.data == .none or w.t.tag(variant.data) != .data_unit)
                return error.InvalidDefaultVariant;
            chosen = variant.name;
        }
        try w.constructor(chosen orelse return error.MissingDefaultVariant);
    }

    fn enumeration(w: Writer, variants: []const tree.Index) !void {
        if (w.kind == .default) return w.defaultVariant(variants);
        var count: usize = 0;
        for (variants) |n| {
            if (!w.c.active(w.place(n))) continue;
            if (count == 0) try w.put(if (w.kind == .equal) "match (self,other) {" else "match self {");
            count += 1;
            const variant = w.t.as(.variant, n);
            const data = try w.shape(variant.data);
            if (w.kind == .equal) try w.put("(");
            try w.pattern(variant.name, data, "a");
            if (w.kind == .equal) {
                try w.put(",");
                try w.pattern(variant.name, data, "b");
                try w.put(")");
            }
            try w.put("=>");
            try w.body(variant.name, data);
            try w.put(",");
        }
        if (count == 0) return w.put("match *self {}");
        if (count > 1 and w.kind == .equal) try w.put("_ => false,");
        try w.put("}");
    }
};

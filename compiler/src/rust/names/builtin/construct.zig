//! Structural derive bodies. Only variants carrying data require field comparisons.
const std = @import("std");
const Crate = @import("../crate.zig").Crate;
const Place = @import("../defs.zig").Place;
const tree = @import("../../syntax/tree.zig");
const tt = @import("../tt.zig");
const Str = []const u8;
const ArrayList = std.ArrayList;
const mem = std.mem;

const self_word = "self";
const Kind = enum { clone, default, equal, hash, order, check, debug };

pub const SourceMap = ArrayList(struct { offset: usize, token: tree.Token });

pub fn write(
    c: *Crate,
    p: Place,
    out: *ArrayList(u8),
    spans: *SourceMap,
    kind: Kind,
    packed_: bool,
    method: Str,
) !void {
    return writeBody(c, p, out, spans, kind, packed_, method, "");
}

pub fn writeDebug(
    c: *Crate,
    p: Place,
    out: *ArrayList(u8),
    spans: *SourceMap,
    packed_: bool,
    record: Str,
    tuple: Str,
) !void {
    return writeBody(c, p, out, spans, .debug, packed_, record, tuple);
}

fn writeBody(
    c: *Crate,
    p: Place,
    out: *ArrayList(u8),
    spans: *SourceMap,
    kind: Kind,
    packed_: bool,
    method: Str,
    tuple: Str,
) !void {
    const w: Writer = .{
        .c = c,
        .t = c.ast(p.buffer),
        .v = c.view(p.buffer),
        .out = out,
        .spans = spans,
        .kind = kind,
        .method = method,
        .tuple = tuple,
        .item = p,
        .is_packed = packed_,
    };
    switch (w.t.get(p.node)) {
        .item_struct => |x| try w.body(null, try w.shape(x.data)),
        .item_enum => |x| try w.enumeration(w.t.list(x.variants)),
        .item_union => |x| switch (kind) {
            .clone => try w.put("*self"),
            // Never run: the fields' types are checked.
            .check => {
                if (packed_) return error.UnionDerive;
                for ((try w.shape(x.data)).fields) |n| {
                    if (!c.active(w.place(n))) continue;
                    try w.put("__is(unsafe{&self.");
                    try w.ident(w.t.as(.field, n).name.unwrap() orelse return error.InvalidDeriveData);
                    try w.put("});");
                }
            },
            else => return error.UnionDerive,
        },
        else => return error.InvalidDeriveTarget,
    }
}

const Shape = struct {
    open: Str,
    close: Str,
    fields: []const tree.Index,
};

const Writer = struct {
    c: *Crate,
    t: *const tree.Tree,
    v: tt.View,
    out: *ArrayList(u8),
    spans: *SourceMap,
    kind: Kind,
    method: Str,
    tuple: Str,
    item: Place,
    is_packed: bool,

    fn put(w: Writer, s: Str) !void {
        try w.out.appendSlice(w.c.work, s);
    }

    fn mark(w: Writer, tok: tree.Token) !void {
        try w.spans.append(w.c.work, .{ .offset = w.out.items.len, .token = tok });
    }

    fn ident(w: Writer, tok: tree.Token) !void {
        try w.mark(tok);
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
        try w.out.print(w.c.work, "__{s}_{d}", .{ side, index });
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
        if (field) |tok| try w.ident(tok) else try w.out.print(w.c.work, "{d}", .{i});
        if (w.is_packed) try w.put("})");
    }

    fn body(w: Writer, name: ?tree.Token, data: Shape) !void {
        if (w.kind == .debug) return w.debug(name, data);
        if (w.kind == .hash or w.kind == .order or w.kind == .check) return w.visitFields(name, data);
        if (w.kind != .equal) {
            try w.constructor(name);
            try w.put(data.open);
        }
        var i: usize = 0;
        var rest = false;
        for (data.fields) |n| {
            if (!w.c.active(w.place(n))) continue;
            const f = w.t.as(.field, n);
            const field = f.name.unwrap();
            switch (w.kind) {
                .hash, .order, .check, .debug => unreachable,
                .equal => {
                    if (i != 0) try w.put(" && ");
                    if (name != null) try w.binding("a", i) else try w.access(field, self_word, i);
                    try w.put(" == ");
                    if (name != null) try w.binding("b", i) else try w.access(field, "other", i);
                },
                .clone, .default => {
                    if (w.kind == .default and f.default != .none) {
                        if (field == null) return error.TupleFieldInitializer;
                        // Keep the constant in the field's own generic scope.
                        rest = true;
                        continue;
                    }
                    try w.label(field);
                    try w.put("__Trait::");
                    try w.put(w.method);
                    try w.put("(");
                    if (w.kind == .clone) {
                        if (name != null) {
                            try w.binding("a", i);
                        } else {
                            try w.put("&");
                            try w.access(field, self_word, i);
                        }
                    }
                    try w.put("),");
                },
            }
            i += 1;
        }
        if (rest) try w.put("..");
        if (w.kind != .equal) try w.put(data.close) else if (i == 0) try w.put("true");
    }

    fn debug(w: Writer, name: ?tree.Token, data: Shape) !void {
        const record = mem.eql(u8, data.open, "{");
        const tok = name orelse w.t.as(.item_struct, w.item.node).name;
        // The receiver supplies the lifetime of the inherent impl.
        try w.put("__fmt.");
        try w.put(if (record) w.method else w.tuple);
        try w.put("(");
        try w.mark(tok);
        try w.out.print(w.c.work, "\"{s}\",", .{w.v.word(@backingInt(tok))});
        if (record) {
            try w.put("&[");
            for (data.fields) |n| {
                if (!w.c.active(w.place(n))) continue;
                const field = w.t.as(.field, n).name.unwrap() orelse return error.MissingFieldName;
                try w.mark(field);
                try w.out.print(w.c.work, "\"{s}\",", .{w.v.word(@backingInt(field))});
            }
            try w.put("],");
        }
        try w.put("&[");
        var i: usize = 0;
        for (data.fields) |n| {
            if (!w.c.active(w.place(n))) continue;
            try w.put("&");
            try w.reference(name, w.t.as(.field, n).name.unwrap(), self_word, i);
            try w.put(",");
            i += 1;
        }
        try w.put("])");
    }

    fn reference(w: Writer, name: ?tree.Token, field: ?tree.Token, side: Str, i: usize) !void {
        if (name != null) return w.binding(if (mem.eql(u8, side, self_word)) "a" else "b", i);
        try w.put("&");
        try w.access(field, side, i);
    }

    fn visitFields(w: Writer, name: ?tree.Token, data: Shape) !void {
        try w.put("{");
        var i: usize = 0;
        for (data.fields) |n| {
            if (!w.c.active(w.place(n))) continue;
            const field = w.t.as(.field, n).name.unwrap();
            if (w.kind == .order) try w.put("let __r=");
            if (w.kind == .check) try w.put("__is(") else try w.out.print(w.c.work, "__Trait::{s}(", .{w.method});
            try w.reference(name, field, self_word, i);
            if (w.kind == .hash) try w.put(",__state");
            if (w.kind == .order) {
                try w.put(",");
                try w.reference(name, field, "other", i);
            }
            try w.put(");");
            if (w.kind == .order) {
                try w.out.print(w.c.work, "if __r!=__Trait::{s}(&(),&()){{return __r;}}", .{w.method});
            }
            i += 1;
        }
        if (w.kind == .order) try w.out.print(w.c.work, "__Trait::{s}(&(),&())", .{w.method});
        try w.put("}");
    }

    fn defaultVariant(w: Writer, variants: []const tree.Index) !void {
        var chosen: ?tree.Index = null;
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
                if (mem.eql(u8, key, "non_exhaustive")) non_exhaustive = true;
                if (!mem.eql(u8, key, "default")) continue;
                if (marked or chosen != null) return error.DuplicateDefaultVariant;
                if (a.args.start != a.args.end) return error.InvalidDefaultAttribute;
                _ = w.c.builtins.attributes.defaults.remove(attr);
                marked = true;
            }
            if (!marked) continue;
            if (non_exhaustive or variant.data == .none or w.t.tag(variant.data) == .data_tuple)
                return error.InvalidDefaultVariant;
            for ((try w.shape(variant.data)).fields) |field| {
                if (w.c.active(w.place(field)) and w.t.as(.field, field).default == .none) {
                    return error.InvalidDefaultVariant;
                }
            }
            chosen = n;
        }
        const selected = w.t.as(.variant, chosen orelse return error.MissingDefaultVariant);
        try w.body(selected.name, try w.shape(selected.data));
    }

    fn bare(w: Writer, n: tree.Index) !bool {
        for ((try w.shape(w.t.as(.variant, n).data)).fields) |field| if (w.c.active(w.place(field))) return false;
        return true;
    }

    /// One call writes the name of every variant without fields, so that a long list of them is a table and not as many
    /// calls.
    fn debugVariants(w: Writer, variants: []const tree.Index) !void {
        try w.put("let __name=match self {");
        for (variants) |n| {
            if (!w.c.active(w.place(n))) continue;
            const variant = w.t.as(.variant, n);
            const data = try w.shape(variant.data);
            try w.pattern(variant.name, data, "a");
            try w.put("=>");
            if (try w.bare(n)) {
                try w.mark(variant.name);
                try w.out.print(w.c.work, "\"{s}\"", .{w.v.word(@backingInt(variant.name))});
            } else {
                try w.put("return ");
                try w.debug(variant.name, data);
            }
            try w.put(",");
        }
        try w.put("};__fmt.");
        try w.put(w.tuple);
        try w.put("(__name,&[])");
    }

    fn enumeration(w: Writer, variants: []const tree.Index) !void {
        if (w.kind == .default) return w.defaultVariant(variants);
        if (w.kind == .debug) {
            for (variants) |n| {
                if (w.c.active(w.place(n)) and try w.bare(n)) return w.debugVariants(variants);
            }
        }
        const compare = w.kind == .equal or w.kind == .order;
        if (compare or w.kind == .hash or w.kind == .check) {
            var active: usize = 0;
            var payload = false;
            for (variants) |n| {
                if (!w.c.active(w.place(n))) continue;
                active += 1;
                const data = try w.shape(w.t.as(.variant, n).data);
                for (data.fields) |field| {
                    if (w.c.active(w.place(field))) {
                        payload = true;
                        break;
                    }
                }
            }
            if (active > 1 and w.kind == .hash) {
                try w.out.print(w.c.work, "__Trait::{s}(&__Disc(self),__state);", .{w.method});
            }
            // Matching pairs of fieldless variants forces exhaustiveness
            // checking to enumerate their Cartesian product.
            if (active != 0 and !payload) switch (w.kind) {
                .equal => return w.put(if (active == 1) "true" else "__Disc(self)==__Disc(other)"),
                .order => {
                    if (active == 1) return w.out.print(w.c.work, "__Trait::{s}(&(),&())", .{w.method});
                    return w.out.print(w.c.work, "__Trait::{s}(&__Disc(self),&__Disc(other))", .{w.method});
                },
                .hash, .check => return,
                .clone, .debug, .default => unreachable,
            };
        }
        var count: usize = 0;
        for (variants) |n| {
            if (!w.c.active(w.place(n))) continue;
            if (count == 0) try w.put(if (compare) "match (self,other) {" else "match self {");
            count += 1;
            const variant = w.t.as(.variant, n);
            const data = try w.shape(variant.data);
            if (compare) try w.put("(");
            try w.pattern(variant.name, data, "a");
            if (compare) {
                try w.put(",");
                try w.pattern(variant.name, data, "b");
                try w.put(")");
            }
            try w.put("=>");
            try w.body(variant.name, data);
            try w.put(",");
        }
        if (count == 0) return w.put("match *self {}");
        if (count > 1 and w.kind == .order) {
            try w.out.print(w.c.work, "_=>__Trait::{s}(&__Disc(self),&__Disc(other)),", .{w.method});
        }
        if (count > 1 and w.kind == .equal) try w.put("_ => false,");
        try w.put("}");
    }
};

test "rust.builtin packed copies and enum dispatch match expansion oracle" {
    const fixture = struct {
        fn read(_: mem.Allocator, _: Str) anyerror!Str {
            return
            \\#[repr(packed)] pub struct S<T>(T,u8);
            \\pub struct Config { a:u8, b:u32=5 }
            \\#[repr(i16)] pub enum Code { A=12,B=-1,C,#[cfg(any())] Disabled(u32) }
            \\pub enum One { Only, #[cfg(any())] Hidden }
            \\#[repr(i16)] pub enum E { A=5,B(u32)=1 }
            \\pub union U { a:u8, #[cfg(any())] h:u8, b:u32 }
            ;
        }
    };
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const symbols = try a.create(tt.Symbols);
    try symbols.init(a);
    defer symbols.deinit();
    var c = try @import("../crate.zig").build(a, .{
        .symbols = symbols,
        .id = @fromBackingInt(0),
        .name = "sample",
        .file = "src/lib.rs",
        .read = fixture.read,
        .edition = .rust2024,
    });
    try t.expectEqual(0, c.faults().len);
    // A finished crate has no memory for work, and these run before that.
    c.work = a;
    for ([_]struct { Str, Kind, bool, Str }{
        .{ "S", .clone, true, "Self(__Trait::call(&({self.0})),__Trait::call(&({self.1})),)" },
        .{ "Config", .default, false, "Self{a: __Trait::call(),..}" },
        .{ "S", .default, true, "Self(__Trait::call(),__Trait::call(),)" },
        .{ "S", .hash, true, "{__Trait::call(&({self.0}),__state);__Trait::call(&({self.1}),__state);}" },
        .{ "S", .debug, true, "__fmt.positional(\"S\",&[&&({self.0}),&&({self.1}),])" },
        .{ "Config", .debug, false, "__fmt.named(\"Config\",&[\"a\",\"b\",],&[&&self.a,&&self.b,])" },
        .{
            "Code",
            .debug,
            false,
            "let __name=match self {Self::A=>\"A\",Self::B=>\"B\",Self::C=>\"C\",};__fmt.positional(__name,&[])",
        },
        .{
            "E",
            .debug,
            false,
            "let __name=match self {Self::A=>\"A\",Self::B(__a_0,)=>return __fmt.positional(\"B\",&[&__a_0,]),};__fmt.positional(__name,&[])",
        },
        .{ "Code", .equal, false, "__Disc(self)==__Disc(other)" },
        .{ "Code", .order, false, "__Trait::call(&__Disc(self),&__Disc(other))" },
        .{ "Code", .hash, false, "__Trait::call(&__Disc(self),__state);" },
        .{ "One", .hash, false, "" },
        .{ "One", .equal, false, "true" },
        .{
            "E",
            .equal,
            false,
            "match (self,other) {(Self::A,Self::A)=>true,(Self::B(__a_0,),Self::B(__b_0,))=>__a_0 == __b_0,_ => false,}",
        },
        .{ "U", .clone, false, "*self" },
        .{ "U", .check, false, "__is(unsafe{&self.a});__is(unsafe{&self.b});" },
        .{ "E", .clone, false, "match self {Self::A=>Self::A,Self::B(__a_0,)=>Self::B(__Trait::call(__a_0),),}" },
    }) |case| {
        const r = c.lookup(c.table.root, .types, try c.intern(case[0])) orelse return error.MissingTarget;
        var out: ArrayList(u8) = .empty;
        var spans: SourceMap = .empty;
        if (case[1] == .debug) {
            try writeDebug(&c, c.column(r.def, .place), &out, &spans, case[2], "named", "positional");
        } else {
            try write(&c, c.column(r.def, .place), &out, &spans, case[1], case[2], "call");
        }
        try t.expectEqualStrings(case[3], out.items);
    }
}

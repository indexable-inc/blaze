//! Externally tagged serde derives. Validate helper attributes before emitting.
const std = @import("std");
const sh = @import("shape.zig");
const lang = @import("../mod.zig");
const A = std.mem.Allocator;
const S = []const u8;
const Rule = enum { none, lower, upper, snake, loud, kebab, loud_kebab, camel, pascal };
const rules = std.StaticStringMap(Rule).initComptime(.{
    .{ "lowercase", .lower }, .{ "UPPERCASE", .upper }, .{ "snake_case", .snake }, .{ "SCREAMING_SNAKE_CASE", .loud }, .{ "kebab-case", .kebab }, .{ "SCREAMING-KEBAB-CASE", .loud_kebab }, .{ "camelCase", .camel }, .{ "PascalCase", .pascal },
});
const Meta = struct { key: S, rule: Rule = .none, skip: bool = false, default: bool = false, aliases: std.ArrayList(S) = .empty };
fn renamed(a: A, s: S, r: Rule, variant: bool) !S {
    var out: std.ArrayList(u8) = .empty;
    var cap = r == .pascal;
    for (s, 0..) |c, i| {
        switch (r) {
            .none => try out.append(a, c),
            .lower => try out.append(a, if (variant) std.ascii.toLower(c) else c),
            .upper => try out.append(a, std.ascii.toUpper(c)),
            .camel, .pascal => {
                if (!variant and c == '_') {
                    cap = true;
                    continue;
                }
                try out.append(a, if (i == 0 and r == .camel) std.ascii.toLower(c) else if (cap) std.ascii.toUpper(c) else c);
                cap = false;
            },
            .snake, .loud, .kebab, .loud_kebab => {
                const sep: u8 = if (r == .kebab or r == .loud_kebab) '-' else '_';
                if (variant and std.ascii.isUpper(c) and i > 0) try out.append(a, sep);
                try out.append(a, if (!variant and c == '_') sep else if (r == .loud or r == .loud_kebab) std.ascii.toUpper(c) else if (variant) std.ascii.toLower(c) else c);
            },
        }
    }
    return out.items;
}
const Scope = enum { container, variant, field };
fn meta(a: A, raw: S, name: S, r: Rule, scope: Scope) !?Meta {
    if (r != .none) for (name) |c| {
        if (c >= 128) return null;
    };
    var m: Meta = .{ .key = try renamed(a, name, r, scope == .variant) };
    var seen = false;
    const ts = lang.tokenize(a, raw) catch |err| switch (err) {
        error.OutOfMemory => return error.OutOfMemory,
        else => return null,
    };
    var i: usize = 0;
    while (i < ts.len) : (i += 1) {
        if (!ts[i].is("serde")) continue;
        i += 1;
        if (i >= ts.len or !ts[i].is("(")) return null;
        i += 1;
        while (i < ts.len and !ts[i].is(")")) {
            const opt = ts[i];
            i += 1;
            if (opt.is("skip") and scope != .container and !m.skip) m.skip = true else if (opt.is("default") and scope != .variant and !m.default) m.default = true else {
                if (i + 1 >= ts.len or !ts[i].is("=")) return null;
                const lit = ts[i + 1].text;
                i += 2;
                if (lit.len < 2 or lit[0] != '"' or lit[lit.len - 1] != '"' or std.mem.findScalar(u8, lit, '\\') != null) return null;
                const val = lit[1 .. lit.len - 1];
                if (opt.is("rename") and !seen) {
                    m.key = val;
                    seen = true;
                } else if (opt.is("alias") and scope != .container) try m.aliases.append(a, val) else if (opt.is("rename_all") and scope != .field and m.rule == .none) m.rule = rules.get(val) orelse return null else return null;
            }
            if (i < ts.len and ts[i].is(",")) i += 1 else break;
        }
        if (i >= ts.len or !ts[i].is(")")) return null;
    }
    return m;
}
const Part = struct {
    ctor: S,
    kind: sh.Kind,
    m: Meta,
    fields: []const sh.Field,
    opts: []Meta,
    count: usize = 0,
    fn init(a: A, ctor: S, kind: sh.Kind, m: Meta, fields: []const sh.Field) !?Part {
        var p = Part{ .ctor = ctor, .kind = kind, .m = m, .fields = fields, .opts = try a.alloc(Meta, fields.len) };
        for (fields, 0..) |f, i| {
            const o = try meta(a, f.attrs, f.name, m.rule, .field) orelse return null;
            if (!o.skip) p.count += 1;
            p.opts[i] = o;
        }
        return p;
    }
    fn new(p: Part) bool {
        return p.kind == .tuple and p.fields.len == 1 and p.count == 1;
    }
};
const Writer = struct {
    a: A,
    buf: std.ArrayList(u8) = .empty,
    fn put(w: *Writer, s: S) !void {
        try w.buf.appendSlice(w.a, s);
    }
    fn fmt(w: *Writer, comptime s: S, args: anytype) !void {
        try w.buf.print(w.a, s, args);
    }
    fn serialize(w: *Writer, item: sh.Item, key: S, parts: []Part) !void {
        try w.fmt("impl ::serde::Serialize for {s} {{ fn serialize<__S: ::serde::Serializer>(&self, __s: __S) -> ::core::result::Result<__S::Ok, __S::Error> {{ match self {{", .{item.name});
        const en = item.kind == .enumeration;
        for (parts, 0..) |p, index| {
            try w.put(p.ctor);
            if (p.kind != .unit) {
                try w.put(" { ");
                for (p.fields, 0..) |f, i| try w.fmt("{s}: __f{d},", .{ f.name, i });
                try w.put(" }");
            }
            try w.put(" => { ");
            if (p.m.skip) {
                try w.put("::core::result::Result::Err(::serde::ser::Error::custom(\"skipped variant\")) },");
                continue;
            }
            const shape: S = if (p.kind == .unit) "unit" else if (p.new()) "newtype" else if (p.kind == .tuple) "tuple" else "struct";
            const suffix: S = if (en) "_variant" else if (p.kind == .named) "" else "_struct";
            if (!p.new() and p.kind != .unit) try w.put("let mut __state = ");
            try w.fmt("__s.serialize_{s}{s}(\"{s}\"", .{ shape, suffix, key });
            if (en) try w.fmt(", {d}, \"{s}\"", .{ index, p.m.key });
            if (p.new()) try w.put(", __f0)") else if (p.kind == .unit) try w.put(")") else {
                try w.fmt(", {d})?; ", .{p.count});
                const tr: S = if (p.kind == .tuple) (if (en) "TupleVariant" else "TupleStruct") else if (en) "StructVariant" else "Struct";
                for (p.opts, 0..) |o, i| if (!o.skip) {
                    try w.fmt("::serde::ser::Serialize{s}::serialize_field(&mut __state, ", .{tr});
                    if (p.kind == .named) try w.fmt("\"{s}\", ", .{o.key});
                    try w.fmt("__f{d})?; ", .{i});
                };
                try w.fmt("::serde::ser::Serialize{s}::end(__state)", .{tr});
            }
            try w.put(" },");
        }
        try w.put("} } }");
    }
    fn keys(w: *Writer, opts: []const Meta) !void {
        try w.put("&[");
        for (opts) |o| if (!o.skip) {
            try w.fmt("\"{s}\",", .{o.key});
            for (o.aliases.items) |v| try w.fmt("\"{s}\",", .{v});
        };
        try w.put("]");
    }
    fn visitor(w: *Writer, ty: S, id: usize) !void {
        try w.fmt("struct __Visitor{d}; impl<'de> ::serde::de::Visitor<'de> for __Visitor{d} {{ type Value = {s}; fn expecting(&self, f: &mut ::core::fmt::Formatter<'_>) -> ::core::fmt::Result {{ f.write_str(\"{s}\") }} ", .{ id, id, ty, ty });
    }
    fn pattern(w: *Writer, o: Meta) !void {
        try w.fmt("\"{s}\"", .{o.key});
        for (o.aliases.items) |v| try w.fmt(" | \"{s}\"", .{v});
    }
    // A local identifier visitor handles borrowed text and binary ordinals
    // without requiring an allocator or std in the target crate.
    fn identifier(w: *Writer, opts: []const Meta, variant: bool) !void {
        try w.put(
            \\struct __Key(u64);
            \\impl<'de> ::serde::Deserialize<'de> for __Key {
            \\ fn deserialize<__I: ::serde::Deserializer<'de>>(__i: __I) -> ::core::result::Result<Self, __I::Error> {
            \\  struct __Id;
            \\  impl<'de> ::serde::de::Visitor<'de> for __Id {
            \\   type Value = __Key;
            \\   fn expecting(&self,f:&mut ::core::fmt::Formatter<'_>) -> ::core::fmt::Result { f.write_str("identifier") }
            \\   fn visit_u64<__E: ::serde::de::Error>(self,n:u64) -> ::core::result::Result<__Key,__E> { ::core::result::Result::Ok(__Key(n)) }
            \\   fn visit_bytes<__E: ::serde::de::Error>(self,b:&[u8]) -> ::core::result::Result<__Key,__E> { self.visit_str(::core::str::from_utf8(b).map_err(__E::custom)?) }
            \\   fn visit_str<__E: ::serde::de::Error>(self,s:&str) -> ::core::result::Result<__Key,__E> { match s {
        );
        for (opts, 0..) |o, i| if (!o.skip) {
            try w.pattern(o);
            try w.fmt(" => ::core::result::Result::Ok(__Key({d})), ", .{i});
        };
        if (variant) {
            try w.put("_ => ::core::result::Result::Err(__E::unknown_variant(s, ");
            try w.keys(opts);
            try w.put("))");
        } else try w.put("_ => ::core::result::Result::Ok(__Key(::core::primitive::u64::MAX))");
        try w.put(" } } } __i.deserialize_identifier(__Id) } } ");
    }
    fn construct(w: *Writer, p: Part, map: bool) !void {
        if (p.m.default) try w.fmt("let __default: {s} = ::core::default::Default::default(); ", .{p.ctor});
        try w.fmt("::core::result::Result::Ok({s} {{ ", .{p.ctor});
        var index: usize = 0;
        for (p.fields, p.opts, 0..) |f, o, i| {
            try w.fmt("{s}: ", .{f.name});
            if (!o.skip) {
                if (map) try w.fmt("match __f{d}", .{i}) else try w.put("match __a.next_element()?");
                try w.put(" { ::core::option::Option::Some(v) => v, ::core::option::Option::None => ");
            }
            if (o.default or (o.skip and !p.m.default)) try w.put("::core::default::Default::default()") else if (p.m.default) try w.fmt("__default.{s}", .{f.name}) else if (map and std.mem.startsWith(u8, f.ty, "Option<")) try w.put("::core::option::Option::None") else if (map) try w.fmt("return ::core::result::Result::Err(::serde::de::Error::missing_field(\"{s}\"))", .{o.key}) else try w.fmt("return ::core::result::Result::Err(::serde::de::Error::invalid_length({d}, &self))", .{index});
            if (!o.skip) {
                try w.put(" }");
                index += 1;
            }
            try w.put(", ");
        }
        try w.put("})");
    }
    fn payload(w: *Writer, ty: S, id: usize, p: Part) !void {
        try w.visitor(ty, id);
        if (p.kind == .unit) {
            try w.fmt("fn visit_unit<__E: ::serde::de::Error>(self) -> ::core::result::Result<Self::Value, __E> {{ ::core::result::Result::Ok({s}) }} }} ", .{ty});
            return;
        }
        if (p.new()) try w.fmt("fn visit_newtype_struct<__N: ::serde::Deserializer<'de>>(self, n: __N) -> ::core::result::Result<Self::Value, __N::Error> {{ ::serde::Deserialize::deserialize(n).map({s}) }} ", .{p.ctor});
        try w.put("fn visit_seq<__A: ::serde::de::SeqAccess<'de>>(self, mut __a: __A) -> ::core::result::Result<Self::Value, __A::Error> { ");
        try w.construct(p, false);
        try w.put(" } ");
        if (p.kind == .named) {
            try w.put("fn visit_map<__A: ::serde::de::MapAccess<'de>>(self, mut __a: __A) -> ::core::result::Result<Self::Value, __A::Error> { ");
            for (p.opts, 0..) |o, i| if (!o.skip) {
                try w.fmt("let mut __f{d} = ::core::option::Option::None; ", .{i});
            };
            try w.identifier(p.opts, false);
            try w.put("while let ::core::option::Option::Some(__key) = __a.next_key::<__Key>()? { match __key.0 { ");
            for (p.opts, 0..) |o, i| if (!o.skip) {
                try w.fmt("{d}", .{i});
                try w.fmt(" => {{ if __f{d}.is_some() {{ return ::core::result::Result::Err(::serde::de::Error::duplicate_field(\"{s}\")); }} __f{d} = ::core::option::Option::Some(__a.next_value()?); }}, ", .{ i, o.key, i });
            };
            try w.put("_ => { __a.next_value::<::serde::de::IgnoredAny>()?; } } } ");
            try w.construct(p, true);
            try w.put(" } ");
        }
        try w.put("} ");
    }
    fn deserialize(w: *Writer, item: sh.Item, key: S, parts: []Part) !void {
        try w.fmt("impl<'de> ::serde::Deserialize<'de> for {s} {{ fn deserialize<__D: ::serde::Deserializer<'de>>(__d: __D) -> ::core::result::Result<Self, __D::Error> {{ ", .{item.name});
        if (item.kind != .enumeration) {
            const p = parts[0];
            try w.payload(item.name, 0, p);
            if (p.kind == .named) {
                try w.fmt("__d.deserialize_struct(\"{s}\", ", .{key});
                try w.keys(p.opts);
                try w.put(", __Visitor0)");
            } else if (p.kind == .unit or p.new()) try w.fmt("__d.deserialize_{s}_struct(\"{s}\", __Visitor0)", .{ if (p.new()) @as(S, "newtype") else "unit", key }) else try w.fmt("__d.deserialize_tuple_struct(\"{s}\", {d}, __Visitor0)", .{ key, p.count });
        } else {
            const variants = try w.a.alloc(Meta, parts.len);
            for (parts, 0..) |p, i| {
                variants[i] = p.m;
                if (!p.m.skip and !p.new() and p.kind != .unit) try w.payload(item.name, i + 1, p);
            }
            try w.visitor(item.name, 0);
            try w.put("fn visit_enum<__A: ::serde::de::EnumAccess<'de>>(self, __a: __A) -> ::core::result::Result<Self::Value, __A::Error> { use ::serde::de::VariantAccess as _; ");
            try w.identifier(variants, true);
            try w.put("let (__tag, __v) = __a.variant::<__Key>()?; match __tag.0 { ");
            for (parts, 0..) |p, i| if (!p.m.skip) {
                try w.fmt("{d}", .{i});
                try w.put(" => ");
                if (p.kind == .unit) try w.fmt("__v.unit_variant().map(|_| {s})", .{p.ctor}) else if (p.new()) try w.fmt("__v.newtype_variant().map({s})", .{p.ctor}) else if (p.kind == .tuple) try w.fmt("__v.tuple_variant({d}, __Visitor{d})", .{ p.count, i + 1 }) else {
                    try w.put("__v.struct_variant(");
                    try w.keys(p.opts);
                    try w.fmt(", __Visitor{d})", .{i + 1});
                }
                try w.put(", ");
            };
            try w.put("_ => ::core::result::Result::Err(::serde::de::Error::custom(\"invalid variant index\"");
            try w.fmt(")) }} }} }} __d.deserialize_enum(\"{s}\", ", .{key});
            try w.keys(variants);
            try w.put(", __Visitor0)");
        }
        try w.put(" } }");
    }
};
pub fn expand(a: A, item: sh.Item, name: S) error{OutOfMemory}!?S {
    const m = try meta(a, item.attrs, item.name, .none, .container) orelse return null;
    const en = item.kind == .enumeration;
    if (en and (m.default or item.variants.len == 0)) return null;
    const parts = try a.alloc(Part, if (en) item.variants.len else 1);
    if (en) {
        for (item.variants, 0..) |v, i| {
            const vm = try meta(a, v.attrs, v.name, m.rule, .variant) orelse return null;
            const ctor = try std.fmt.allocPrint(a, "{s}::{s}", .{ item.name, v.name });
            parts[i] = try Part.init(a, ctor, v.kind, vm, v.fields) orelse return null;
        }
    } else parts[0] = try Part.init(a, item.name, item.kind, m, item.fields) orelse return null;
    var w = Writer{ .a = a };
    if (std.mem.eql(u8, name, "Serialize")) try w.serialize(item, m.key, parts) else if (std.mem.eql(u8, name, "Deserialize")) try w.deserialize(item, m.key, parts) else return null;
    return w.buf.items;
}

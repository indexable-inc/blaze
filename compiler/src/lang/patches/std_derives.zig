//! Structural derives share a traversal of the parsed cases. Only enum arms
//! need bindings. Struct accesses borrow their field in place.
const std = @import("std");
const shape = @import("shape.zig");
const lang = @import("../mod.zig");
const S = []const u8;
const Trait = enum {
    Debug,
    Clone,
    Copy,
    PartialEq,
    Eq,
    Hash,
    Default,
    PartialOrd,
    Ord,

    fn path(t: Trait) S {
        return switch (t) {
            .Debug => "fmt::Debug",
            .Clone => "clone::Clone",
            .Copy => "marker::Copy",
            .Eq => "cmp::Eq",
            .PartialEq => "cmp::PartialEq",
            .Hash => "hash::Hash",
            .Default => "default::Default",
            .Ord => "cmp::Ord",
            .PartialOrd => "cmp::PartialOrd",
        };
    }

    fn signature(t: Trait) S {
        return switch (t) {
            .Debug => "fn fmt(&self, __f: &mut ::core::fmt::Formatter<'_>) -> ::core::fmt::Result",
            .Clone => "fn clone(&self) -> Self",
            .Copy, .Eq => unreachable,
            .PartialEq => "fn eq(&self, __other: &Self) -> bool",
            .Hash => "fn hash<__H: ::core::hash::Hasher>(&self, __state: &mut __H)",
            .Default => "fn default() -> Self",
            .Ord => "fn cmp(&self, __other: &Self) -> ::core::cmp::Ordering",
            .PartialOrd => "fn partial_cmp(&self, __other: &Self) -> ::core::option::Option<::core::cmp::Ordering>",
        };
    }
};

const Writer = struct {
    a: std.mem.Allocator,
    bytes: std.ArrayList(u8) = .empty,

    fn put(w: *Writer, s: S) !void {
        try w.bytes.appendSlice(w.a, s);
    }
    fn print(w: *Writer, comptime fmt: S, args: anytype) !void {
        try w.bytes.print(w.a, fmt, args);
    }

    fn pattern(w: *Writer, v: shape.Variant, side: S) !void {
        try w.print("Self::{s}", .{v.name});
        if (v.kind == .unit) return;
        try w.put(if (v.kind == .named) "{" else "(");
        for (v.fields, 0..) |f, i| {
            if (v.kind == .named) try w.print("{s}: ", .{f.name});
            try w.print("__{s}{d},", .{ side, i });
        }
        try w.put(if (v.kind == .named) "}" else ")");
    }

    // For implicit discriminants declaration order is numeric order.
    fn tag(w: *Writer, item: shape.Item, side: S) !void {
        try w.print("match {s} {{", .{side});
        for (item.variants, 0..) |v, i| {
            const suffix: S = switch (v.kind) {
                .unit => "",
                .tuple => "(..)",
                .named => "{..}",
                .enumeration => unreachable,
            };
            try w.print("Self::{s}{s} => {d}usize,", .{ v.name, suffix, i });
        }
        try w.put("}");
    }

    fn body(w: *Writer, t: Trait, is_variant: bool, case: anytype) !void {
        const named = case.kind == .named;
        switch (t) {
            .Clone, .Default => {
                try w.put("Self");
                if (is_variant) try w.print("::{s}", .{case.name});
                if (case.kind == .unit) return;
                try w.put(if (named) " { " else "(");
            },
            .Debug => {
                if (case.kind == .unit) return w.print("__f.write_str(\"{s}\")", .{case.name});
                try w.print("__f.debug_{s}(\"{s}\")", .{ if (named) @as(S, "struct") else "tuple", case.name });
            },
            .Eq, .Copy => unreachable,
            .Hash, .PartialEq, .Ord, .PartialOrd => {},
        }
        for (case.fields, 0..) |f, i| {
            if (t == .Default or t == .Clone) {
                if (named) try w.print("{s}: ", .{f.name});
                if (t == .Default) {
                    try w.put("::core::default::Default::default(), ");
                    continue;
                }
            }
            const x = if (is_variant) try std.fmt.allocPrint(w.a, "__x{d}", .{i}) else try std.fmt.allocPrint(w.a, "&self.{s}", .{f.name});
            switch (t) {
                .Default, .Eq, .Copy => unreachable,
                .Clone => try w.print("::core::clone::Clone::clone({s}), ", .{x}),
                .Debug => {
                    try w.put(".field(");
                    if (named) try w.print("\"{s}\", ", .{f.name});
                    try w.print("&{s})", .{x});
                },
                .Hash => try w.print("({s}).hash(__state);", .{x}),
                .PartialEq, .Ord, .PartialOrd => {
                    const y = if (is_variant) try std.fmt.allocPrint(w.a, "__y{d}", .{i}) else try std.fmt.allocPrint(w.a, "&__other.{s}", .{f.name});
                    if (t == .PartialEq) {
                        if (i != 0) try w.put(" && ");
                        try w.print("::core::cmp::PartialEq::eq({s}, {s})", .{ x, y });
                    } else {
                        try w.put(if (t == .Ord) "match ::core::cmp::Ord::cmp(" else "match ::core::cmp::PartialOrd::partial_cmp(");
                        try w.print("{s}, {s}) {{ ", .{ x, y });
                        try w.put(if (t == .Ord) "::core::cmp::Ordering::Equal" else "::core::option::Option::Some(::core::cmp::Ordering::Equal)");
                        try w.put(" => {}, __ord => return __ord } ");
                    }
                },
            }
        }
        switch (t) {
            .Default, .Clone => try w.put(if (named) "}" else ")"),
            .Debug => try w.put(".finish()"),
            .PartialEq => if (case.fields.len == 0) try w.put("true"),
            .Ord => try w.put("::core::cmp::Ordering::Equal"),
            .PartialOrd => try w.put("::core::option::Option::Some(::core::cmp::Ordering::Equal)"),
            .Hash => {},
            .Eq, .Copy => unreachable,
        }
    }

    fn enumeration(w: *Writer, t: Trait, item: shape.Item) !bool {
        if (t == .Default) {
            var chosen: ?shape.Variant = null;
            for (item.variants) |v| {
                const tokens = lang.tokenize(w.a, v.attrs) catch |err| switch (err) {
                    error.OutOfMemory => return error.OutOfMemory,
                    else => return false,
                };
                var i: usize = 0;
                while (i < tokens.len) {
                    if (tokens.len - i < 4 or !tokens[i].is("#") or !tokens[i + 1].is("[")) return false;
                    const end = lang.match(tokens, i + 1) catch return false;
                    if (tokens[i + 2].is("default")) {
                        if (chosen != null or v.kind != .unit or end != i + 3) return false;
                        chosen = v;
                    }
                    i = end + 1;
                }
            }
            try w.body(t, true, chosen orelse return false);
            return true;
        }
        if (item.variants.len == 0) return false;
        const order = t == .Ord or t == .PartialOrd;
        if (order) for (item.variants) |v| {
            if (v.value.len != 0) return false;
        };
        const pair = order or t == .PartialEq;
        if (t == .Hash and item.variants.len > 1) try w.put("::core::hash::Hash::hash(&::core::mem::discriminant(self), __state); ");
        try w.put(if (pair) "match (self, __other) {" else "match self {");
        for (item.variants) |v| {
            if (pair) try w.put("(");
            try w.pattern(v, "x");
            if (pair) {
                try w.put(", ");
                try w.pattern(v, "y");
                try w.put(")");
            }
            try w.put(" => { ");
            try w.body(t, true, v);
            try w.put(" }, ");
        }
        if (pair and item.variants.len > 1) {
            try w.put("_ => ");
            if (order) {
                try w.put(if (t == .Ord) "::core::cmp::Ord::cmp(&" else "::core::cmp::PartialOrd::partial_cmp(&");
                try w.tag(item, "self");
                try w.put(", &");
                try w.tag(item, "__other");
                try w.put(")");
            } else try w.put("false");
        }
        try w.put("}");
        return true;
    }
};

/// The caller owns the expansion arena, including intermediate field paths.
pub fn expand(a: std.mem.Allocator, item: shape.Item, name: S) error{OutOfMemory}!?S {
    const t = std.meta.stringToEnum(Trait, name) orelse return null;
    if (std.mem.find(u8, item.attrs, "packed") != null) return null;
    var w = Writer{ .a = a };
    try w.print("impl ::core::{s} for {s}", .{ t.path(), item.name });
    // Empty marker impls have no field expressions to check the bounds.
    if (t == .Eq or t == .Copy) {
        var separator: S = " where ";
        for (item.fields) |f| {
            try w.print("{s}{s}: ::core::{s}", .{ separator, f.ty, t.path() });
            separator = ", ";
        }
        for (item.variants) |v| for (v.fields) |f| {
            try w.print("{s}{s}: ::core::{s}", .{ separator, f.ty, t.path() });
            separator = ", ";
        };
    }
    try w.put(" {");
    if (t != .Copy and t != .Eq) {
        try w.print(" {s} {{ ", .{t.signature()});
        if (t == .Hash) try w.put("use ::core::hash::Hash as _; ");
        if (item.kind == .enumeration) {
            if (!try w.enumeration(t, item)) return null;
        } else try w.body(t, false, item);
        try w.put(" } ");
    }
    try w.put("}\n");
    return w.bytes.items;
}

const std = @import("std");
const lang = @import("../mod.zig");
const shape = @import("shape.zig");
const S = []const u8;
const A = std.mem.Allocator;
const E = error{OutOfMemory};
const Buf = std.ArrayList(u8);
fn eq(x: S, y: S) bool {
    return std.mem.eql(u8, x, y);
}
fn one(x: S, list: []const S) bool {
    for (list) |s| if (eq(x, s)) return true;
    return false;
}

// Parse whole attributes so documentation cannot serve as a repr proof.
fn attr(a: A, src: S, key: S) E!?S {
    const ts = lang.tokenize(a, src) catch |e| switch (e) {
        error.OutOfMemory => return error.OutOfMemory,
        else => return null,
    };
    var i: usize = 0;
    var found: ?S = null;
    while (i < ts.len) {
        if (i + 2 >= ts.len or !ts[i].is("#") or !ts[i + 1].is("[")) return null;
        const j = lang.match(ts, i + 1) catch return null;
        if (ts[i + 2].is(key)) {
            if (found != null) return null;
            if (j == i + 3) found = "" else if (j == i + 6 and ts[i + 3].is("(") and ts[i + 5].is(")")) found = ts[i + 4].text else return null;
        }
        i = j + 1;
    }
    return found;
}

fn marker(a: A, t: shape.Item, n: S) E!?S {
    if (t.kind == .enumeration) return null;
    const repr = try attr(a, t.attrs, "repr") orelse "";
    const transparent = eq(repr, "transparent") and t.fields.len == 1;
    if (eq(n, "TransparentWrapper")) {
        if (!transparent) return null;
        return try std.fmt.allocPrint(a, "unsafe impl ::bytemuck::TransparentWrapper<{s}> for {s} {{}}", .{ t.fields[0].ty, t.name });
    }
    const zero = one(n, &.{ "Immutable", "IntoBytes", "Unaligned" });
    const padding = one(n, &.{ "Pod", "NoUninit", "IntoBytes" });
    if ((padding or eq(n, "Unaligned")) and !transparent and !eq(repr, "C")) return null;
    const lib: S = if (zero) "zerocopy" else "bytemuck";
    var b: Buf = .empty;
    // Field bounds establish validity, size equality excludes tail and interior padding.
    if (padding) {
        try b.print(a, "const _: () = ::core::assert!(::core::mem::size_of::<{s}>() == 0", .{t.name});
        for (t.fields) |f| try b.print(a, " + ::core::mem::size_of::<{s}>()", .{f.ty});
        try b.appendSlice(a, "); ");
    }
    if (eq(n, "Unaligned")) try b.print(a, "const _: () = ::core::assert!(::core::mem::align_of::<{s}>() == 1); ", .{t.name});
    try b.print(a, "unsafe impl ::{s}::{s} for {s}", .{ lib, n, t.name });
    for (t.fields, 0..) |f, i| try b.print(a, "{s}{s}: ::{s}::{s}", .{ if (i == 0) " where " else ", ", f.ty, lib, n });
    try b.appendSlice(a, if (zero) " { fn only_derive_is_allowed_to_implement_this_trait() {} }" else " {}");
    return b.items;
}

fn from(a: A, b: *Buf, t: S, v: S, f: shape.Field) E!void {
    try b.print(a, "impl ::core::convert::From<{s}> for {s} {{ fn from(__v: {s}) -> Self {{ Self{s}", .{ f.ty, t, f.ty, v });
    if (eq(f.name, "0")) try b.appendSlice(a, "(__v)") else try b.print(a, " {{ {s}: __v }}", .{f.name});
    try b.appendSlice(a, " } } ");
}
fn more(a: A, t: shape.Item, n: S) E!?S {
    const id = t.name;
    var b: Buf = .empty;
    if (t.kind == .enumeration) {
        if (!eq(n, "From")) return null;
        for (t.variants) |v| {
            if (v.fields.len != 1 or v.attrs.len != 0) return null;
            try from(a, &b, id, try std.fmt.allocPrint(a, "::{s}", .{v.name}), v.fields[0]);
        }
        return b.items;
    }
    if (eq(n, "Constructor")) {
        try b.print(a, "impl {s} {{ pub const fn new(", .{id});
        for (t.fields, 0..) |f, i| try b.print(a, "__v{d}: {s},", .{ i, f.ty });
        try b.appendSlice(a, ") -> Self { Self");
        if (t.kind != .unit) {
            try b.appendSlice(a, " { ");
            for (t.fields, 0..) |f, i| try b.print(a, "{s}: __v{d},", .{ f.name, i });
            try b.appendSlice(a, "}");
        }
        try b.appendSlice(a, " } }");
        return b.items;
    }
    if (t.fields.len != 1) return null;
    const f = t.fields[0];
    if (eq(n, "From")) {
        try from(a, &b, id, "", f);
        return b.items;
    }
    if (eq(n, "Into")) return try std.fmt.allocPrint(a, "impl ::core::convert::From<{s}> for {s} {{ fn from(__v: {s}) -> Self {{ __v.{s} }} }}", .{ id, f.ty, id, f.name });
    if (eq(n, "Deref")) return try std.fmt.allocPrint(a, "impl ::core::ops::Deref for {s} {{ type Target = {s}; fn deref(&self) -> &Self::Target {{ &self.{s} }} }}", .{ id, f.ty, f.name });
    if (eq(n, "DerefMut")) return try std.fmt.allocPrint(a, "impl ::core::ops::DerefMut for {s} {{ fn deref_mut(&mut self) -> &mut Self::Target {{ &mut self.{s} }} }}", .{ id, f.name });
    if (one(n, &.{ "AsRef", "AsMut" })) {
        const mut = eq(n, "AsMut");
        const m: S = if (mut) "mut " else "";
        return try std.fmt.allocPrint(a, "impl ::core::convert::{s}<{s}> for {s} {{ fn {s}(&{s}self) -> &{s}{s} {{ &{s}self.{s} }} }}", .{ n, f.ty, id, if (mut) "as_mut" else "as_ref", m, m, f.ty, m, f.name });
    }
    return null;
}
fn enumeration(a: A, t: shape.Item, n: S) E!?S {
    if (t.kind != .enumeration or t.variants.len == 0) return null;
    const id = t.name;
    for (t.variants) |v| if (v.attrs.len != 0) return null;
    if (eq(n, "EnumCount")) return try std.fmt.allocPrint(a, "impl ::strum::EnumCount for {s} {{ const COUNT: usize = {d}; }}", .{ id, t.variants.len });
    var b: Buf = .empty;
    if (eq(n, "VariantNames")) {
        try b.print(a, "impl ::strum::VariantNames for {s} {{ const VARIANTS: &'static [&'static str] = &[", .{id});
        for (t.variants) |v| try b.print(a, "\"{s}\",", .{v.name});
        try b.appendSlice(a, "]; }");
        return b.items;
    }
    if (one(n, &.{ "AsRefStr", "IntoStaticStr" })) {
        if (eq(n, "AsRefStr")) try b.print(a, "impl ::core::convert::AsRef<str> for {s} {{ fn as_ref(&self) -> &str {{ match self {{", .{id}) else try b.print(a, "impl ::core::convert::From<{s}> for &'static str {{ fn from(__v: {s}) -> Self {{ match __v {{", .{ id, id });
        const arms_start = b.items.len;
        for (t.variants) |v| try b.print(a, "{s}::{s}{s} => \"{s}\",", .{ id, v.name, switch (v.kind) {
            .unit => "",
            .named => " { .. }",
            .tuple => "(..)",
            .enumeration => return null,
        }, v.name });
        try b.appendSlice(a, "} } }");
        if (eq(n, "IntoStaticStr")) {
            const arms = try a.dupe(u8, b.items[arms_start..]);
            try b.print(a, " impl ::core::convert::From<&{s}> for &'static str {{ fn from(__v: &{s}) -> Self {{ match __v {{ {s}", .{ id, id, arms });
        }
        return b.items;
    }
    for (t.variants) |v| if (v.kind != .unit) return null;
    const option = eq(n, "FromRepr");
    const p = try attr(a, t.attrs, "repr") orelse if (option) @as(S, "usize") else return null;
    if (!one(p, &.{ "u8", "u16", "u32", "u64", "u128", "usize", "i8", "i16", "i32", "i64", "i128", "isize" })) return null;
    if (eq(n, "IntoPrimitive")) return try std.fmt.allocPrint(a, "impl ::core::convert::From<{s}> for {s} {{ fn from(__v: {s}) -> Self {{ __v as {s} }} }}", .{ id, p, id, p });
    if (option) {
        try b.print(a, "impl {s} {{ pub const fn from_repr(number: {s}) -> ::core::option::Option<Self> {{", .{ id, p });
    } else if (eq(n, "TryFromPrimitive")) {
        try b.print(a, "impl ::num_enum::TryFromPrimitive for {s} {{ type Primitive = {s}; type Error = ::num_enum::TryFromPrimitiveError<Self>; const NAME: &'static str = \"{s}\"; fn try_from_primitive(number: {s}) -> ::core::result::Result<Self, ::num_enum::TryFromPrimitiveError<Self>> {{", .{ id, p, id, p });
    } else return null;
    for (t.variants) |v| try b.print(a, "if number == Self::{s} as {s} {{ return ::core::{s}(Self::{s}); }} ", .{ v.name, p, if (option) "option::Option::Some" else "result::Result::Ok", v.name });
    if (option) try b.appendSlice(a, "::core::option::Option::None } }") else {
        try b.appendSlice(a, "::core::result::Result::Err(::num_enum::TryFromPrimitiveError::<Self>::new(number)) } } ");
        try b.print(a, "impl ::core::convert::TryFrom<{s}> for {s} {{ type Error = ::num_enum::TryFromPrimitiveError<Self>; fn try_from(number: {s}) -> ::core::result::Result<Self, ::num_enum::TryFromPrimitiveError<Self>> {{ <Self as ::num_enum::TryFromPrimitive>::try_from_primitive(number) }} }} impl ::num_enum::CannotDeriveBothFromPrimitiveAndTryFromPrimitive for {s} {{}}", .{ p, id, p, id });
    }
    return b.items;
}

// Reject captures outside the variant. Rewrite numeric slots to named ones
// so sparse indexes and repeated slots do not require dummy arguments.
fn message(a: A, b: *Buf, v: shape.Variant, msg: S) E!bool {
    if (msg.len < 2 or msg[0] != '"') return false;
    try b.appendSlice(a, "::core::write!(__f, ");
    var i: usize = 0;
    while (i < msg.len) {
        const c = msg[i];
        i += 1;
        try b.append(a, c);
        if (c != '{') continue;
        if (i < msg.len and msg[i] == '{') {
            try b.append(a, '{');
            i += 1;
            continue;
        }
        const end = lang.readIdent(msg, i);
        for (v.fields) |f| {
            if (eq(f.name, msg[i..end])) break;
        } else return false;
        if (v.kind == .tuple) try b.appendSlice(a, "__v");
        try b.appendSlice(a, msg[i..end]);
        i = end;
    }
    try b.appendSlice(a, "), ");
    return true;
}

fn display(a: A, t: shape.Item, is_error: bool) E!?S {
    var b: Buf = .empty;
    var sources: Buf = .empty;
    var conv: Buf = .empty;
    try b.print(a, "impl ::core::fmt::Display for {s} {{ fn fmt(&self, __f: &mut ::core::fmt::Formatter<'_>) -> ::core::fmt::Result {{ match self {{ ", .{t.name});
    const single = [_]shape.Variant{.{ .name = "", .kind = t.kind, .fields = t.fields, .attrs = t.attrs }};
    const vs: []const shape.Variant = if (t.kind == .enumeration) t.variants else &single;
    if (vs.len == 0) return null;
    for (vs) |v| {
        const path = if (v.name.len == 0) @as(S, "") else try std.fmt.allocPrint(a, "::{s}", .{v.name});
        const msg = if (is_error) try attr(a, v.attrs, "error") orelse return null else "";
        const transparent = eq(msg, "transparent");
        if (transparent and v.fields.len != 1) return null;
        const start = b.items.len;
        try b.print(a, "Self{s}", .{path});
        var source: ?S = null;
        if (v.kind != .unit) {
            try b.appendSlice(a, " { ");
            for (v.fields, 0..) |f, i| {
                if (eq(f.name, "__f")) return null;
                const binding = if (v.kind == .tuple) try std.fmt.allocPrint(a, "__v{d}", .{i}) else f.name;
                try b.print(a, "{s}: {s},", .{ f.name, binding });
                if (is_error) {
                    const convert = try attr(a, f.attrs, "from") != null;
                    if (convert) {
                        if (v.fields.len != 1) return null;
                        try from(a, &conv, t.name, path, f);
                    }
                    if (transparent or convert or eq(f.name, "source") or try attr(a, f.attrs, "source") != null) {
                        if (source != null or std.mem.find(u8, f.ty, "Option") != null) return null;
                        source = binding;
                    }
                }
            }
            try b.appendSlice(a, " }");
        }
        try b.appendSlice(a, " => ");
        if (is_error) {
            try sources.appendSlice(a, b.items[start..]);
            if (source) |s| {
                if (transparent) try sources.print(a, "::core::error::Error::source({s}), ", .{s}) else try sources.print(a, "::core::option::Option::Some({s}), ", .{s});
            } else try sources.appendSlice(a, "::core::option::Option::None, ");
        }
        if (transparent or (!is_error and v.fields.len == 1)) {
            try b.print(a, "::core::fmt::Display::fmt({s}, __f), ", .{if (v.kind == .tuple) "__v0" else v.fields[0].name});
        } else if (!is_error) {
            if (v.kind != .unit) return null;
            try b.print(a, "__f.write_str(\"{s}\"), ", .{if (v.name.len == 0) t.name else v.name});
        } else if (!try message(a, &b, v, msg)) return null;
    }
    try b.appendSlice(a, "} } } ");
    if (is_error) {
        try b.print(a, "impl ::core::error::Error for {s} {{ fn source(&self) -> ::core::option::Option<&(dyn ::core::error::Error + 'static)> {{ match self {{ {s} }} }} }} ", .{ t.name, sources.items });
        try b.appendSlice(a, conv.items);
    }
    return b.items;
}

pub fn expand(a: A, t: shape.Item, n: S) E!?S {
    if (one(n, &.{ "Zeroable", "Pod", "TransparentWrapper", "AnyBitPattern", "NoUninit", "Immutable", "IntoBytes", "Unaligned" })) return marker(a, t, n);
    if (one(n, &.{ "EnumCount", "VariantNames", "AsRefStr", "IntoStaticStr", "FromRepr", "IntoPrimitive", "TryFromPrimitive" })) return enumeration(a, t, n);
    if (one(n, &.{ "Display", "Error" })) return display(a, t, eq(n, "Error"));
    return more(a, t, n);
}

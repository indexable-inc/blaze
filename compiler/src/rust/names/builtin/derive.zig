const std = @import("std");
const ids = @import("../../ids.zig");
const tree = @import("../../syntax/tree.zig");
const tt = @import("../tt.zig");
const Tokens = @import("../../syntax/tokens.zig").Tokens;
const Crate = @import("../crate.zig").Crate;
const Place = @import("../defs.zig").Place;
const generics = @import("generics.zig");
const construct = @import("construct.zig");
const lang = @import("input.zig").lang;
const Str = []const u8;
const Bytes = std.ArrayList(u8);
const Def = ids.Def;
const Key = enum { Clone, Copy, PartialEq, Default, Eq, Debug, Hash, Ord, PartialOrd, CoercePointee, ConstParamTy, From, Reborrow, CoerceShared };

fn eq(a: Str, b: Str) bool {
    return std.mem.eql(u8, a, b);
}
pub fn deferred(name: Str) bool {
    return eq(name, "derive") or eq(name, "derive_const");
}

pub fn attributes(c: *Crate, walk: anytype) !void {
    // Generated impls cannot add derives to the original list.
    for (0..c.rows.len) |index| {
        const d = try Def.init(c.options.id, @intCast(index));
        const row = c.row(d);
        if (row.kind == .constructor) continue;
        for (c.attrs(d)) |at| {
            const t = c.ast(at.buffer);
            if (t.tag(at.node) != .attr or c.proc(at) != null) continue;
            const attr = t.as(.attr, at.node);
            const path = t.as(.path, attr.path);
            if (path.segments.len != 1 or path.global == .yes) continue;
            const name = c.view(at.buffer).word(@backingInt(t.token(t.list(path.segments)[0])));
            if (!deferred(name)) continue;
            if (eq(name, "derive_const")) {
                try c.fault(at, .gap, name);
                continue;
            }
            try list(c, walk, d, at, attr.args);
        }
    }
}

fn list(c: *Crate, walk: anytype, d: Def, at: Place, args: tree.Range) !void {
    const v = c.view(at.buffer);
    const tags = v.tokens.tags;
    var i = @backingInt(args.start);
    const end = @backingInt(args.end);
    if (i >= end or end - i < 2 or tags[i] != .l_paren or v.mate[i] != end - 1) return c.fault(at, .invalid_attribute, "derive");
    i += 1;
    const scope = c.scope(d);
    var segments: std.ArrayList(ids.Symbol) = .empty;
    while (i < end - 1) {
        segments.clearRetainingCapacity();
        const global = tags[i] == .colon_colon;
        if (global) i += 1;
        while (true) {
            if (i >= end - 1 or !tt.ident(tags[i])) return c.fault(at, .invalid_attribute, "derive path");
            try segments.append(c.a, try c.intern(v.word(i)));
            i += 1;
            if (i >= end - 1 or tags[i] != .colon_colon) break;
            i += 1;
        }
        const tok = i - 1;
        if (i < end - 1 and tags[i] != .comma) return c.fault(at, .invalid_attribute, "derive separator");
        i += 1;
        const r = c.table.resolve(scope, .macros, segments.items, global);
        if (r == null or r.?.res != .def or r.?.unresolved != 0) {
            try c.fault(at, .gap, v.word(tok));
            continue;
        }
        const m = r.?.res.def;
        const h = c.home(m);
        const key = h.metadata.items[m.index].builtin orelse {
            try c.fault(at, .gap, v.word(tok));
            continue;
        };
        const name = c.text(if (key == .empty) c.row(m).name else key);
        const result = derive(c, h, d, name, v.origin(tok)) catch |err| {
            if (err == error.OutOfMemory) return error.OutOfMemory;
            try c.fault(at, .gap, try std.fmt.allocPrint(c.a, "{s}: {s}", .{ name, @errorName(err) }));
            continue;
        };
        try walk.derived(scope, at, result);
    }
}

fn diagnostic(h: *const Crate, name: Str) ?Def {
    for (h.diagnosticItems()) |item| if (eq(h.text(item.name), name) and h.row(item.def).kind == .trait) return item.def;
    return null;
}
fn required(h: *const Crate, d: Def) !Def {
    const p = h.row(d).place;
    const t = h.ast(p.buffer);
    const tr = t.as(.item_trait, p.node);
    for (t.list(tr.items)) |n| {
        if (t.tag(n) != .item_fn) continue;
        const f = t.as(.item_fn, n);
        if (f.body == .none) return h.owners.get(.{ .buffer = p.buffer, .node = n }) orelse error.MissingDeriveMethod;
    }
    return error.MissingDeriveMethod;
}
fn packedRepr(c: *const Crate, d: Def) bool {
    for (c.attrs(d)) |at| {
        const t = c.ast(at.buffer);
        if (t.tag(at.node) != .attr) continue;
        const a = t.as(.attr, at.node);
        const v = c.view(at.buffer);
        if (!eq(v.word(@backingInt(t.token(a.path))), "repr")) continue;
        var i = @backingInt(a.args.start);
        while (i < @backingInt(a.args.end)) : (i += 1) if (eq(v.word(i), "packed")) return true;
    }
    return false;
}

fn derive(c: *Crate, h: *const Crate, d: Def, name: Str, origin: Tokens.Origin) !Tokens {
    const key = std.meta.stringToEnum(Key, name) orelse return error.UnsupportedDerive;
    const p = c.row(d).place;
    const t = c.ast(p.buffer);
    const g = switch (t.get(p.node)) {
        inline .item_struct, .item_enum, .item_union => |x| x.generics,
        else => return error.InvalidDeriveTarget,
    };
    const trait = diagnostic(h, name) orelse return error.MissingDeriveTrait;
    const is_packed = packedRepr(c, d) and key != .Default and key != .Copy;
    const copy = if (is_packed) lang(c, h, "copy") orelse return error.MissingPackedCopy else Def.none;
    const marker = if (key == .PartialEq) lang(c, h, "structural_peq") orelse return error.MissingStructuralMarker else Def.none;
    var out: Bytes = .empty;
    const a = c.a;
    const ty = c.text(c.row(d).name);
    for (0..@as(usize, if (marker == Def.none) 1 else 2)) |i| {
        const structural = marker != Def.none and i == 0;
        try out.appendSlice(a, "#[automatically_derived] impl");
        try generics.write(c, p, g, &out, "__Trait", if (!structural and is_packed) "__Packed" else null);
        try out.appendSlice(a, if (structural) " __Structural for " else " __Trait for ");
        try out.appendSlice(a, "r#");
        try out.appendSlice(a, ty);
        try generics.args(c, p, g, &out);
        try generics.predicates(c, p, g, &out);
        if (structural) try out.appendSlice(a, "{}");
    }
    try out.appendSlice(a, " {");
    var method = Def.none;
    switch (key) {
        .Copy => {},
        .Clone, .PartialEq, .Default => {
            method = try required(h, trait);
            const fun = c.text(c.row(method).name);
            try out.print(a, "fn {s}", .{fun});
            try out.appendSlice(a, switch (key) {
                .Clone => "(&self)->Self {",
                .PartialEq => "(&self,other:&Self)->bool {",
                .Default => "()->Self {",
                else => unreachable,
            });
            try construct.write(c, p, &out, if (key == .Clone) .clone else if (key == .PartialEq) .equal else .default, is_packed, fun);
            try out.appendSlice(a, "}");
        },
        .Eq => return error.FieldEqualityChecks,
        .Debug => return error.FormatterBuilder,
        .Hash => return error.HashState,
        .Ord, .PartialOrd => return error.DiscriminantOrdering,
        .CoercePointee, .ConstParamTy, .From, .Reborrow, .CoerceShared => return error.UnsupportedDerive,
    }
    try out.append(a, '}');
    const v = try tt.lex(a, c.symbols, out.items, origin.edition);
    const origins = try a.alloc(Tokens.Origin, v.tokens.tags.len);
    const target: ids.Buffer = @fromBackingInt(@as(u32, @intCast(c.buffers.items.len)));
    const ts = try c.intern("__Trait");
    const ps = try c.intern("__Packed");
    const ms = try c.intern("__Structural");
    for (v.tokens.text, origins, 0..) |s, *o, i| {
        o.* = origin;
        o.joint = v.origin(@intCast(i)).joint;
        if (s == .empty) continue;
        const def = if (s == ts) (if (v.tokens.tags[i + 1] == .colon_colon) method else trait) else if (s == ps) copy else if (s == ms) marker else continue;
        if (def == Def.none) return error.DeriveBindingCollision;
        try c.direct.put(a, .{ .buffer = target, .token = @intCast(i) }, def);
    }
    return .{ .tags = v.tokens.tags, .text = v.tokens.text, .origin = origins, .edition = origin.edition };
}

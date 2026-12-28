//! Derives whose impl parameters carry the original constraints unchanged.
const std = @import("std");
const ids = @import("../../ids.zig");
const tree = @import("../../syntax/tree.zig");
const Tokens = @import("../../syntax/tokens.zig").Tokens;
const parse = @import("../../syntax/parse.zig").parse;
const Crate = @import("../crate.zig").Crate;
const Place = @import("../defs.zig").Place;
const tt = @import("../tt.zig");
const lang = @import("input.zig").lang;
const generic = @import("generics.zig");
const Def = ids.Def;
const Str = []const u8;
const Bytes = std.ArrayList(u8);
const Kind = enum { From, Reborrow, CoerceShared };
const Attr = @FieldType(tree.Node, "attr");
const Item = @FieldType(tree.Node, "item_struct");
const A = std.mem.Allocator;

fn eq(x: Str, y: Str) bool {
    return std.mem.eql(u8, x, y);
}

fn hasName(t: *const tree.Tree, v: tt.View, x: Attr, comptime key: Str) bool {
    const q = t.as(.path, x.path);
    if (q.global == .yes or q.segments.len != 1) return false;
    return v.tokens.text.at(@backingInt(t.token(t.list(q.segments)[0]))) == @import("../../symbols.zig").known(key);
}

pub fn helper(c: *Crate, scope: Def, p: Place, at: Place) !bool {
    const t = c.ast(at.buffer);
    const v = c.view(at.buffer);
    if (!hasName(t, v, t.as(.attr, at.node), "coerce_shared")) return false;
    if (t.tag(p.node) != .item_struct) return false;
    const fields = t.as(.item_struct, p.node);
    var path: std.ArrayList(ids.Symbol) = .empty;
    defer path.deinit(c.work);
    for (t.list(fields.attrs)) |n| {
        if (t.tag(n) != .attr) continue;
        const x = t.as(.attr, n);
        if (!c.builtins.attributes.derives.contains(.{ .buffer = at.buffer, .node = n }) and
            !hasName(t, v, x, "derive") and
            !hasName(t, v, x, "derive_const"))
        {
            continue;
        }
        const start = @backingInt(x.args.start);
        const end = @backingInt(x.args.end);
        const tags = v.tokens.tags;
        if (start >= end or tags[start] != .l_paren or v.mate(start) != end - 1) continue;
        var i = start + 1;
        while (i < end - 1) {
            path.clearRetainingCapacity();
            const global = tags[i] == .colon_colon;
            if (global) i += 1;
            const first = i;
            while (i < end - 1 and tt.ident(tags[i])) {
                try path.append(c.work, try c.intern(v.word(i)));
                i += 1;
                if (i == end - 1 or tags[i] != .colon_colon) break;
                i += 1;
            }
            if (path.items.len == 0 or (i < end - 1 and tags[i] != .comma)) break;
            i += 1;
            const collect = @import("../collect.zig");
            const site = collect.definition(c, v.tokens.context(first));
            const res = collect.markedPath(
                c,
                scope,
                site,
                .attribute,
                path.items,
                if (global) c.absolute(v.tokens.editionAt(first - 1)) else .scope,
            ) orelse continue;
            if (res.unresolved != 0 or res.res != .def) continue;
            const d = res.res.def;
            const key = c.home(d).metadata.items[d.index].builtin orelse continue;
            if (eq(c.text(if (key == .empty) c.column(d, .name) else key), "CoerceShared")) return true;
        }
    }
    return false;
}

const Region = struct { tok: u32, fresh: Str };
const Input = struct {
    start: u32 = 0,
    end: u32 = 0,
    regions: []const Region = &.{},
    field: ?tree.Token = null,

    fn emit(in: Input, a: A, v: tt.View, out: *Bytes) !void {
        var i = in.start;
        var r: usize = 0;
        while (i < in.end) : (i += 1) {
            if (r < in.regions.len and in.regions[r].tok == i) {
                try out.appendSlice(a, in.regions[r].fresh);
                r += 1;
            } else {
                if (v.tokens.tags[i] == .raw_ident) try out.appendSlice(a, "r#");
                const text = v.word(i);
                if (text.len == 0) return error.MissingDeriveTypeSpelling;
                try out.appendSlice(a, text);
            }
            try out.append(a, ' ');
        }
    }

    fn header(in: Input, c: *Crate, p: Place, g: tree.Index, out: *Bytes) !void {
        if (in.regions.len == 0) return generic.write(c, p, g, out, "", null);
        var original: Bytes = .empty;
        defer original.deinit(c.work);
        try generic.write(c, p, g, &original, "", null);
        try out.append(c.work, '<');
        for (in.regions) |r| {
            try out.appendSlice(c.work, r.fresh);
            try out.append(c.work, ',');
        }
        try out.appendSlice(c.work, if (original.items.len > 0) original.items[1..] else ">");
    }

    fn predicates(in: Input, c: *Crate, p: Place, g: tree.Index, out: *Bytes) !void {
        const before = out.items.len;
        try generic.predicates(c, p, g, out);
        if (in.regions.len == 0) return;
        if (out.items.len == before) {
            try out.appendSlice(c.work, " where ");
        } else if (!std.mem.endsWith(u8, std.mem.trimEnd(u8, out.items, " \t\n\r"), ",")) {
            try out.append(c.work, ',');
        }
        const v = c.view(p.buffer);
        for (in.regions) |r| try out.print(c.work, "{s}:{s},", .{ v.word(r.tok), r.fresh });
    }
};

fn single(c: *Crate, p: Place, item: Item) !Input {
    const t = c.ast(p.buffer);
    const fields = switch (t.get(item.data)) {
        inline .data_record, .data_tuple => |x| t.list(x.fields),
        else => return error.ExpectedSingleField,
    };
    var one: tree.Index = .none;
    for (fields) |n| {
        if (!c.active(.{ .buffer = p.buffer, .node = n })) continue;
        if (one != .none) return error.ExpectedSingleField;
        one = n;
    }
    if (one == .none) return error.ExpectedSingleField;
    const field = t.as(.field, one);
    if (field.ty == .none) return error.MissingFieldType;
    const start = @backingInt(t.token(field.ty));
    const v = c.view(p.buffer);
    var parsed = try parse(c.work, &v.tokens, .ty, start);
    defer parsed.tree.deinit(c.work);
    if (parsed.tree.faults().len != 0 or parsed.end <= start or parsed.end >= v.tokens.tags.len) {
        return error.InvalidFieldType;
    }
    switch (v.tokens.tags[parsed.end]) {
        .eq, .comma, .r_brace, .r_paren => {},
        else => return error.InvalidFieldType,
    }
    return .{ .start = start, .end = parsed.end, .field = field.name.unwrap() };
}

fn shared(c: *Crate, d: Def, p: Place, g: tree.Index) !Input {
    const t = c.ast(p.buffer);
    const v = c.view(p.buffer);
    var arg: ?tree.Range = null;
    for (c.attrs(d)) |at| {
        if (t.tag(at.node) != .attr) continue;
        const x = t.as(.attr, at.node);
        if (!hasName(t, v, x, "coerce_shared")) continue;
        if (arg != null) return error.DuplicateSharedTarget;
        arg = x.args;
    }
    const range = arg orelse return error.MissingSharedTarget;
    const first = @backingInt(range.start);
    const after = @backingInt(range.end);
    if (after <= first or after - first < 3 or v.tokens.tags[first] != .l_paren or v.mate(first) != after - 1) {
        return error.InvalidSharedTarget;
    }
    var parsed = try parse(c.work, &v.tokens, .ty, first + 1);
    defer parsed.tree.deinit(c.work);
    const tr = &parsed.tree;
    if (tr.faults().len != 0 or parsed.end != after - 1 or parsed.node == .none or tr.tag(parsed.node) != .ty_path) {
        return error.InvalidSharedTarget;
    }
    const path = tr.as(.path, tr.as(.ty_path, parsed.node).path);
    if (path.segments.len == 0) return error.InvalidSharedTarget;
    const segment = tr.list(path.segments)[path.segments.len - 1];
    const args = tr.as(.segment, segment).args;
    if (args == .none or tr.tag(args) != .angle_args) return error.SharedTargetRequiresGenerics;
    var taken: std.StringHashMapUnmanaged(void) = .empty;
    defer taken.deinit(c.work);
    if (g != .none) {
        for (t.list(t.as(.generics, g).params)) |n| {
            if (t.tag(n) == .param_lifetime) {
                try taken.put(c.work, v.word(@backingInt(t.as(.param_lifetime, n).name)), {});
            }
        }
    }
    // Only lifetime arguments on the final segment are shortened. A reference
    // nested in a type argument still refers to the original lifetime.
    var regions: std.ArrayList(Region) = .empty;
    var next: u32 = 0;
    for (tr.list(tr.as(.angle_args, args).args)) |n| {
        if (tr.tag(n) != .lifetime) continue;
        const tok = @backingInt(tr.token(n));
        while (true) {
            const fresh = try std.fmt.allocPrint(c.work, "'__shared{d}", .{next});
            next = try std.math.add(u32, next, 1);
            if (taken.contains(fresh)) continue;
            try regions.append(c.work, .{ .tok = tok, .fresh = fresh });
            break;
        }
    }
    return .{ .start = first + 1, .end = after - 1, .regions = regions.items };
}

pub fn expand(c: *Crate, h: *const Crate, d: Def, name: Str, origin: Tokens.Origin, is_const: bool) !Tokens {
    const kind = std.meta.stringToEnum(Kind, name) orelse return error.UnsupportedDerive;
    const p = c.column(d, .place);
    const t = c.ast(p.buffer);
    if (t.tag(p.node) != .item_struct) return error.ExpectedStruct;
    const item = t.as(.item_struct, p.node);
    const trait = lang(c, h, switch (kind) {
        .From => "From",
        .Reborrow => "reborrow",
        .CoerceShared => "coerce_shared",
    }) orelse return error.MissingDeriveTrait;
    const input: Input = switch (kind) {
        .From => try single(c, p, item),
        .Reborrow => .{},
        .CoerceShared => try shared(c, d, p, item.generics),
    };
    const a = c.work;
    const v = c.view(p.buffer);
    var out: Bytes = .empty;
    try out.appendSlice(a, if (is_const) "#[automatically_derived] const impl" else "#[automatically_derived] impl");
    try input.header(c, p, item.generics, &out);
    try out.append(a, ' ');
    const at = out.items.len;
    try out.appendSlice(a, "__Derived");
    // Both the trait argument and conversion parameter refer to a type
    // supplied by the caller. Preserve marks even when that type came from
    // a different macro expansion.
    var copies: [2]struct { start: usize, end: usize } = undefined;
    var count: usize = 0;
    if (kind != .Reborrow) {
        try out.append(a, '<');
        const first = out.items.len;
        try input.emit(a, v, &out);
        copies[count] = .{ .start = first, .end = out.items.len };
        count += 1;
        try out.append(a, '>');
    }
    try out.print(a, " for r#{s}", .{c.text(c.column(d, .name))});
    try generic.args(c, p, item.generics, &out);
    try input.predicates(c, p, item.generics, &out);
    try out.append(a, '{');
    if (kind == .From) {
        const method = lang(c, h, "from") orelse return error.MissingConversionMethod;
        if (c.column(method, .parent) != trait) return error.InvalidConversionMethod;
        try out.print(a, "#[inline]{s} fn {s}(__value:", .{
            @import("derive.zig").inferred,
            c.text(c.column(method, .name)),
        });
        const first = out.items.len;
        try input.emit(a, v, &out);
        copies[count] = .{ .start = first, .end = out.items.len };
        count += 1;
        try out.appendSlice(a, ")->Self{Self");
        if (input.field) |field| {
            try out.print(a, "{{r#{s}:__value}}", .{v.word(@backingInt(field))});
        } else try out.appendSlice(a, "(__value)");
        try out.append(a, '}');
    }
    try out.append(a, '}');
    const result = try tt.lex(a, c.symbols, out.items, origin.edition);
    const starts = result.tokens.starts orelse return error.MissingGeneratedPositions;
    const origins = try a.alloc(Tokens.Origin, starts.len());
    var pos: ?u32 = null;
    var part: usize = 0;
    var original = input.start;
    for (origins, 0..) |*o, i| {
        const start = starts.at(i);
        if (part < count and start >= copies[part].end) {
            if (original != input.end) return error.DeriveTokenBoundary;
            original = input.start;
            part += 1;
        }
        if (part < count and start >= copies[part].start) {
            if (original >= input.end or result.tokens.tags[i] != v.tokens.tags[original]) {
                return error.DeriveTokenBoundary;
            }
            o.* = v.origin(original);
            original += 1;
        } else o.* = origin;
        o.joint = result.origin(@intCast(i)).joint;
        if (start == at) pos = @intCast(i);
    }
    const target: ids.Buffer = @fromBackingInt(@as(u32, @intCast(c.buffers.items.len)));
    try c.direct.put(c.a, .{ .buffer = target, .token = pos orelse return error.MissingDeriveBinding }, trait);
    return .{
        .tags = result.tokens.tags,
        .text = result.tokens.text,
        .origin = .{ .loose = origins },
        .edition = origin.edition,
    };
}

test "rust.builtin conversion, reborrow and shortened shared targets" {
    const fixture = struct {
        fn read(_: A, _: Str) anyerror!Str {
            return
            \\#[lang="From"] trait Convert<T> { #[lang="from"] fn make(x:T)->Self; }
            \\#[lang="reborrow"] trait Again {}
            \\#[lang="coerce_shared"] trait Share<T> {}
            \\#[rustc_builtin_macro(From)] pub macro Wrap($t:item){}
            \\#[rustc_builtin_macro(Reborrow)] pub macro Replay($t:item){}
            \\#[rustc_builtin_macro(CoerceShared,attributes(coerce_shared))] pub macro Borrow($t:item){}
            \\#[derive(Wrap)] struct New<T>(T);
            \\#[derive_const(Wrap)] struct Record<'a,T>{field:&'a T}
            \\struct Target<'a,T>(&'a T);
            \\#[derive(Replay,Borrow)]
            \\#[coerce_shared(Target<'a,T>)]
            \\struct Source<'a,T>(&'a mut T);
            ;
        }
    };
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const syms = try a.create(tt.Symbols);
    try syms.init(a);
    defer syms.deinit();
    const c = try @import("../crate.zig").build(a, .{
        .symbols = syms,
        .id = @fromBackingInt(0),
        .name = "sample",
        .file = "src/lib.rs",
        .read = fixture.read,
        .edition = .rust2024,
    });
    for (c.faults()) |f| std.debug.print("{s} {s}\n", .{ @tagName(f.code), f.text });
    try t.expectEqual(0, c.faults().len);
    var count: usize = 0;
    for (c.rows.items(.kind), c.rows.items(.place)) |kind, p| {
        if (kind != .impl) continue;
        const tr = c.ast(p.buffer);
        const impl = tr.as(.item_impl, p.node);
        const params = tr.as(.generics, impl.generics);
        try t.expectEqual(count == 1, impl.flags.is_const);
        try t.expectEqual(([_]u32{ 1, 2, 2, 3 })[count], params.params.len);
        try t.expectEqual(@intFromBool(count == 3), params.where_.len);
        try t.expectEqual(@intFromBool(count < 2), impl.items.len);
        count += 1;
    }
    try t.expectEqual(4, count);
}

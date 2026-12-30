//! Derive impl headers. Parameter starts come from the tree. Defaults belong
//! only to the original declaration, including when a closing angle and the
//! equals sign share one lexer token.
const std = @import("std");
const tree = @import("../../syntax/tree.zig");
const Crate = @import("../crate.zig").Crate;
const Place = @import("../defs.zig").Place;
const View = @import("../tt.zig").View;
const mem = std.mem;
const testing = std.testing;
const Bytes = std.ArrayList(u8);
const Str = []const u8;

const Emit = struct {
    a: mem.Allocator,
    v: View,
    out: *Bytes,

    fn token(e: Emit, i: u32) !void {
        const word = e.v.word(i);
        if (word.len == 0) return error.DeriveMissingSpelling;
        if (e.v.tokens.tags[i] == .raw_ident or (e.v.tokens.tags[i] == .ident and mem.startsWith(u8, word, "__"))) {
            try e.out.appendSlice(e.a, "r#");
        }
        try e.out.appendSlice(e.a, word);
    }

    fn range(e: Emit, start: u32, end: u32) !void {
        var i = start;
        while (i < end) : (i += 1) {
            // A forwarded type or const expression has no source delimiter.
            // Preserve its precedence when the synthesized header is lexed.
            switch (e.v.tokens.tags[i]) {
                .open_none, .close_none => |tag| {
                    if (e.v.origin(i).wrap != .syntax or e.v.mate(i) < start or e.v.mate(i) >= end) continue;
                    try e.out.append(e.a, if (tag == .open_none) '(' else ')');
                },
                else => try e.token(i),
            }
            // Whether two tokens touched is known for the place that they were written, not for this one.
            try e.out.append(e.a, ' ');
        }
    }

    fn parameter(e: Emit, start: u32) !void {
        var i = start;
        var angles: usize = 0;
        var extra: usize = 0;
        while (i < e.v.tokens.tags.len) : (i += 1) {
            switch (e.v.tokens.tags[i]) {
                .l_paren, .l_brace, .l_bracket => i = e.v.mate(i),
                .open_none => i = e.v.mate(i),
                .lt, .l_arrow => angles += 1,
                .shl => angles += 2,
                .gt, .gt_eq, .shr, .shr_eq => |tag| {
                    const count: usize = if (tag == .gt or tag == .gt_eq) 1 else 2;
                    if (angles < count or (angles == count and (tag == .gt_eq or tag == .shr_eq))) {
                        extra = angles;
                        break;
                    }
                    angles -= count;
                },
                .comma, .eq, .plus_eq => if (angles == 0) break,
                .eof => return error.DeriveMissingParameterEnd,
                else => {},
            }
        }
        try e.range(start, i);
        try e.out.appendNTimes(e.a, '>', extra);
    }
};

pub fn write(c: *const Crate, p: Place, g: tree.Index, out: *Bytes, bound: Str, packed_bound: ?Str) !void {
    if (g == .none) return;
    const t = c.ast(p.buffer);
    const params = t.list(t.as(.generics, g).params);
    if (params.len == 0) return;
    const e: Emit = .{ .a = c.work, .v = c.view(p.buffer), .out = out };
    var emitted = false;
    for (params) |n| {
        if (!c.active(.{ .buffer = p.buffer, .node = n })) continue;
        try out.append(c.work, if (emitted) ',' else '<');
        emitted = true;
        const start = @backingInt(t.token(n));
        if (t.tag(n) != .param_type or (bound.len == 0 and packed_bound == null)) {
            try e.parameter(start);
            continue;
        }
        const x = t.as(.param_type, n);
        try e.token(start);
        try out.append(c.work, ':');
        try out.appendSlice(c.work, bound);
        if (packed_bound) |other| {
            if (bound.len != 0) try out.append(c.work, '+');
            try out.appendSlice(c.work, other);
        }
        if (x.bounds.len != 0) {
            try out.append(c.work, '+');
            try e.parameter(@backingInt(t.token(t.list(x.bounds)[0])));
        }
    }
    if (emitted) try out.append(c.work, '>');
}

/// Whether it has a type parameter.
pub fn types(c: *const Crate, p: Place, g: tree.Index) bool {
    if (g == .none) return false;
    const t = c.ast(p.buffer);
    for (t.list(t.as(.generics, g).params)) |n| if (t.tag(n) == .param_type) return true;
    return false;
}

pub fn args(c: *const Crate, p: Place, g: tree.Index, out: *Bytes) !void {
    if (g == .none) return;
    const t = c.ast(p.buffer);
    const params = t.list(t.as(.generics, g).params);
    if (params.len == 0) return;
    const e: Emit = .{ .a = c.work, .v = c.view(p.buffer), .out = out };
    var emitted = false;
    for (params) |n| {
        if (!c.active(.{ .buffer = p.buffer, .node = n })) continue;
        try out.append(c.work, if (emitted) ',' else '<');
        emitted = true;
        const name = switch (t.get(n)) {
            inline .param_lifetime, .param_type, .param_const => |x| x.name,
            else => return error.DeriveInvalidParameter,
        };
        try e.token(@backingInt(name));
    }
    if (emitted) try out.append(c.work, '>');
}

pub fn predicates(c: *const Crate, p: Place, g: tree.Index, out: *Bytes) !void {
    if (g == .none) return;
    const t = c.ast(p.buffer);
    const terms = t.list(t.as(.generics, g).where_);
    if (terms.len == 0) return;
    const e: Emit = .{ .a = c.work, .v = c.view(p.buffer), .out = out };
    const start = @backingInt(t.token(terms[0]));
    var i = @backingInt(t.token(terms[terms.len - 1]));
    var angles: usize = 0;
    const tags = e.v.tokens.tags;
    while (i < tags.len) : (i += 1) {
        switch (tags[i]) {
            .l_paren, .l_bracket, .open_none => i = e.v.mate(i),
            .lt, .l_arrow => angles += 1,
            .shl => angles += 2,
            .gt => angles -|= 1,
            .shr => angles -|= 2,
            .l_brace => {
                if (angles == 0 and tags[i - 1] != .bang) break;
                i = e.v.mate(i);
            },
            .semi => break,
            .eof => return error.DeriveMissingWhereEnd,
            else => {},
        }
    }
    try out.appendSlice(c.work, " where ");
    try e.range(start, i);
}

// Derive constrains shorthand projections even inside another field type.
// Explicitly qualified projections retain only the user's predicates.
pub fn projected(c: *const Crate, d: Def, p: Place, g: tree.Index, out: *Bytes, bound: Str, packed_bound: ?Str) !void {
    if (g == .none or bound.len == 0) return;
    const t = c.ast(p.buffer);
    const generics = t.as(.generics, g);
    // Only a type parameter has projections. Without one, a field's type may also be a macro call.
    if (!types(c, p, g)) return;
    var visit: Projections = .{
        .c = c,
        .d = d,
        .t = t,
        .bound = bound,
        .packed_bound = packed_bound,
        .e = .{ .a = c.work, .v = c.view(p.buffer), .out = out },
        .has_where = generics.where_.len != 0,
    };
    try visit.node(p.node);
}

const Projections = struct {
    c: *const Crate,
    d: Def,
    t: *const tree.Tree,
    bound: Str,
    packed_bound: ?Str,
    e: Emit,
    has_where: bool,

    fn list(v: *Projections, l: tree.List) anyerror!void {
        for (v.t.list(l)) |n| try v.node(n);
    }

    fn node(v: *Projections, n: tree.Index) anyerror!void {
        if (n == .none) return;
        switch (v.t.get(n)) {
            inline .item_struct, .item_union => |x| try v.node(x.data),
            .item_enum => |x| try v.list(x.variants),
            .variant => |x| if (v.c.active(.{ .buffer = v.e.v.buffer, .node = n })) try v.node(x.data),
            inline .data_record, .data_tuple => |x| try v.list(x.fields),
            .field => |x| if (v.c.active(.{ .buffer = v.e.v.buffer, .node = n })) try v.node(x.ty),
            inline .ty_ref,
            .ty_ptr,
            .ty_paren,
            .ty_maybe,
            .ty_pattern,
            .ty_unsafe_binder,
            .param,
            => |x| try v.node(x.ty),
            inline .ty_slice, .ty_array => |x| try v.node(x.elem),
            inline .ty_record, .ty_tuple, .ty_union => |x| try v.list(x.elems),
            .ty_fails => |x| {
                try v.node(x.ok);
                try v.node(x.err);
            },
            .ty_fn => |x| {
                try v.list(x.params);
                try v.node(x.ret);
            },
            inline .ty_dyn, .ty_impl => |x| try v.list(x.bounds),
            .bound_trait => |x| try v.node(x.path),
            .ty_path => |x| {
                const path = v.t.as(.path, x.path);
                const segments = v.t.list(path.segments);
                if (path.global == .no and path.qself == .none and segments.len > 1) {
                    const start = v.t.token(segments[0]);
                    const name = v.e.v.tokens.text.at(@backingInt(start));
                    if (v.c.params.get(.{ .owner = v.d, .name = name })) |param| {
                        if (v.c.column(param, .kind) == .param_type) {
                            try v.emit(@backingInt(start), segments[segments.len - 1]);
                        }
                    }
                }
                try v.node(x.path);
            },
            .path => |x| {
                try v.node(x.qself);
                try v.list(x.segments);
            },
            .segment => |x| try v.node(x.args),
            .angle_args => |x| try v.list(x.args),
            .paren_args => |x| {
                try v.list(x.inputs);
                try v.node(x.output);
            },
            .assoc_eq => |x| {
                try v.node(x.args);
                try v.node(x.value);
            },
            .assoc_bound => |x| {
                try v.node(x.args);
                try v.list(x.bounds);
            },
            .ty_never,
            .ty_infer,
            .ty_const,
            .ty_typeof,
            .data_unit,
            .arg_const,
            .lifetime,
            .bound_outlives,
            .bound_use,
            .rtn_args,
            => {},
            .ty_macro => return error.DeriveFieldMacro,
            else => return error.DeriveProjectionNode,
        }
    }

    fn emit(v: *Projections, start: u32, last: tree.Index) !void {
        const e = v.e;
        if (!v.has_where) {
            try e.out.appendSlice(e.a, " where ");
            v.has_where = true;
        } else if (!mem.endsWith(u8, mem.trimEnd(u8, e.out.items, " \t\n"), ",")) try e.out.append(e.a, ',');
        if (v.t.as(.segment, last).args == .none) {
            try e.range(start, @backingInt(v.t.token(last)) + 1);
        } else {
            var path = try @import("../../syntax/parse.zig").parse(e.a, &e.v.tokens, .path, start);
            defer path.tree.deinit(e.a);
            if (path.tree.faults().len != 0) return error.DeriveProjectionPath;
            try e.range(start, path.end);
            if (path.split) |split| {
                if (split.left != .gt) return error.DeriveProjectionDelimiter;
                try e.out.append(e.a, '>');
            }
        }
        try e.out.append(e.a, ':');
        try e.out.appendSlice(e.a, v.bound);
        if (v.packed_bound) |other| {
            try e.out.append(e.a, '+');
            try e.out.appendSlice(e.a, other);
        }
    }
};

test "rust.builtin derive header preserves nested bounds and excludes defaults" {
    const tt = @import("../tt.zig");
    const fixture = struct {
        fn read(_: mem.Allocator, _: Str) anyerror!Str {
            return "macro_rules! make { ($v:ident,$ty:ty) => {pub struct S<'a, r#type: A<B<C>, X=u8> = Y, Q: D += u8, const N: usize = 1>(&'a [r#type; N], Wrap<r#type::Member<u8>>, (r#type::X,), <r#type as F>::Y) where r#type: D<'a, $ty>, <$v as F>::Y: D<u8>; } } make!(X,Option<u32>); macro_rules! word { () => { u8 } } pub struct L<'a>(&'a word!());";
        }
    };
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const syms = try a.create(tt.Symbols);
    try syms.init(a);
    defer syms.deinit();
    var c = try @import("../crate.zig").build(a, .{
        .symbols = syms,
        .id = @fromBackingInt(0),
        .name = "sample",
        .file = "lib.rs",
        .read = fixture.read,
        .edition = .rust2021,
    });
    const d = c.lookup(c.table.root, .types, try c.intern("S")) orelse return error.MissingTestStruct;
    const p = c.column(d.def, .place);
    const g = c.ast(p.buffer).as(.item_struct, p.node).generics;
    var out: Bytes = .empty;
    // A finished crate has no memory for work, and these run before that.
    c.work = a;
    try write(&c, p, g, &out, "M", "P");
    try out.appendSlice(a, " M for S");
    try args(&c, p, g, &out);
    try predicates(&c, p, g, &out);
    try projected(&c, d.def, p, g, &out, "M", "P");
    const lent = (c.lookup(c.table.root, .types, try c.intern("L")) orelse return error.MissingTestStruct).def;
    var none: Bytes = .empty;
    const at = c.column(lent, .place);
    try projected(&c, lent, at, c.ast(at.buffer).as(.item_struct, at.node).generics, &none, "M", null);
    try testing.expectEqual(0, none.items.len);
    const expected = try tt.lex(
        a,
        syms,
        "<'a,r#type:M+P+A<B<C>,X=u8>,Q:M+P+D,const N:usize> M for S<'a,r#type,Q,N> where r#type:D<'a,(Option<u32>)>,<X as F>::Y:D<u8>,r#type::Member<u8>:M+P,r#type::X:M+P",
        .rust2021,
    );
    const actual = try tt.lex(a, syms, out.items, .rust2021);
    try testing.expectEqualSlices(@import("../../syntax/tokens.zig").Tag, expected.tokens.tags, actual.tokens.tags);
    try testing.expectEqualSlices(ids_mod.Symbol, expected.tokens.text.all, actual.tokens.text.all);
}

const ids_mod = @import("../../ids.zig");
const Def = ids_mod.Def;
const Tokens = @import("../../syntax/tokens.zig").Tokens;

pub fn pointee(c: *Crate, h: *const Crate, d: Def, p: Place, g: tree.Index, origin: Tokens.Origin) !Tokens {
    const lang = @import("input.zig").lang;
    const t = c.ast(p.buffer);
    const v = c.view(p.buffer);
    if (t.tag(p.node) != .item_struct or g == .none) return error.InvalidPointeeTarget;
    const params = t.as(.generics, g);
    if (params.params.len != 1 or params.where_.len != 0) return error.ComplexPointeeParameters;
    const n = t.list(params.params)[0];
    if (t.tag(n) != .param_type) return error.ExpectedPointeeType;
    const param = t.as(.param_type, n);
    if (param.bounds.len != 1) return error.PointeeBounds;
    const b = t.list(param.bounds)[0];
    if (t.tag(b) != .bound_trait) return error.PointeeBounds;
    const bound = t.as(.bound_trait, b);
    const q = t.as(.path, bound.path);
    if (!bound.flags.maybe or q.segments.len != 1) return error.PointeeBounds;
    const sym = c.symbol(p, t.token(t.list(q.segments)[0]));
    const sized = lang(c, h, "sized") orelse return error.MissingSized;
    const r = c.table.resolve(c.scope(d), .types, &.{sym}, c.start(.{ .buffer = p.buffer, .node = bound.path })) orelse
        return error.PointeeBounds;
    if (r.res != .def or r.res.def != sized) return error.PointeeBounds;
    var transparent = false;
    for (c.attrs(d)) |at| {
        if (t.tag(at.node) != .attr) continue;
        const a = t.as(.attr, at.node);
        if (!mem.eql(u8, v.word(@backingInt(t.token(a.path))), "repr")) continue;
        const i = @backingInt(a.args.start);
        if (@backingInt(a.args.end) == i + 3 and mem.eql(u8, v.word(i + 1), "transparent")) transparent = true;
    }
    if (!transparent) return error.PointeeRepresentation;
    const a = c.work;
    var out: Bytes = .empty;
    const name = c.text(c.column(d, .name));
    try out.print(a, "#[automatically_derived] impl<__T:?__Sized> __Validated for r#{s}<__T>{{}}", .{name});
    for ([_]Str{ "__Dispatch", "__Coerce" }) |marker| {
        try out.print(
            a,
            "#[automatically_derived] impl<__T:?__Sized+__Unsize<__S>,__S:?__Sized> {s}<r#{s}<__S>> for r#{s}<__T>{{}}",
            .{ marker, name, name },
        );
    }
    const defs = [_]Def{
        sized,
        lang(c, h, "coerce_pointee_validated") orelse return error.MissingPointeeValidation,
        lang(c, h, "dispatch_from_dyn") orelse return error.MissingDispatch,
        lang(c, h, "coerce_unsized") orelse return error.MissingCoercion,
        lang(c, h, "unsize") orelse return error.MissingUnsize,
    };
    const keys = [_]ids_mod.Symbol{
        try c.intern("__Sized"),  try c.intern("__Validated"), try c.intern("__Dispatch"),
        try c.intern("__Coerce"), try c.intern("__Unsize"),
    };
    const result = try @import("../tt.zig").lex(a, c.symbols, out.items, origin.edition);
    const origins = try a.alloc(Tokens.Origin, result.tokens.tags.len);
    const target: ids_mod.Buffer = @fromBackingInt(@as(u32, @intCast(c.buffers.items.len)));
    for (result.tokens.text.all, origins, 0..) |s, *o, i| {
        o.* = origin;
        o.joint = result.origin(@intCast(i)).joint;
        if (result.tokens.tags[i] != .ident) continue;
        for (keys, defs) |key, def| {
            if (s == key) {
                try c.direct.put(c.a, .{ .buffer = target, .token = @intCast(i) }, def);
                break;
            }
        }
    }
    return .{
        .tags = result.tokens.tags,
        .text = result.tokens.text,
        .origin = .{ .loose = origins },
        .edition = origin.edition,
    };
}

test "rust.builtin coercion and const derive emit the oracle impl sets" {
    const fixture = struct {
        fn read(_: mem.Allocator, _: Str) anyerror!Str {
            return
            \\#[lang="sized"] trait Size {}
            \\#[lang="unsize"] trait Widen<T:?Size> {}
            \\#[lang="coerce_pointee_validated"] trait Validated {}
            \\#[lang="dispatch_from_dyn"] trait Dispatch<T> {}
            \\#[lang="coerce_unsized"] trait Coerce<T> {}
            \\#[rustc_builtin_macro(CoercePointee)] pub macro Pointee($t:item){}
            \\#[repr(transparent)] #[derive(Pointee)] struct Ptr<T:?Size>(*const T);
            \\#[rustc_diagnostic_item="Copy"] trait Bitwise {}
            \\#[rustc_builtin_macro(Copy)] pub macro Bits($t:item){}
            \\#[derive_const(Bits)] struct Pair<T>(T,T);
            ;
        }
    };
    const t = testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const symbols = try a.create(@import("../tt.zig").Symbols);
    try symbols.init(a);
    defer symbols.deinit();
    const c = try @import("../crate.zig").build(a, .{
        .symbols = symbols,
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
        const impl = c.ast(p.buffer).as(.item_impl, p.node);
        try t.expectEqual(count == 3, impl.flags.is_const);
        const g = c.ast(p.buffer).as(.generics, impl.generics);
        try t.expectEqual(@as(u32, if (count == 1 or count == 2) 2 else 1), g.params.len);
        count += 1;
    }
    try t.expectEqual(4, count);
}

/// A method becomes an ordinary generic call. The interceptor owns the
/// arguments and decides whether to call the provider, even for defaults.
pub fn intercept(c: *Crate, p: Place, wrapper: Str, module: Str) !?Str {
    const t = c.ast(p.buffer);
    if (t.tag(p.node) != .item_trait) {
        try c.fault(p, .invalid_attribute, "intercept needs a trait definition");
        return null;
    }
    const trait = t.as(.item_trait, p.node);
    const v = c.view(p.buffer);
    if (trait.generics != .none or trait.bounds.len != 0 or v.tokens.tags[@backingInt(trait.name)] != .ident) {
        try c.fault(p, .invalid_attribute, "intercept needs a plain trait without parameters or supertraits");
        return null;
    }
    const name = v.word(@backingInt(trait.name));
    var out: Bytes = .empty;
    const e: Emit = .{ .a = c.work, .v = v, .out = &out };
    try out.print(c.work, "impl<__Provider:{s}> {s} for {s}<__Provider>{{", .{ name, name, wrapper });
    for (t.list(trait.items)) |node| {
        const method: Place = .{ .buffer = p.buffer, .node = node };
        if (!c.active(method)) continue;
        const why = "intercept needs methods with a borrowed self and named arguments";
        if (t.tag(node) != .item_fn) {
            try c.fault(method, .invalid_attribute, why);
            return null;
        }
        const f = t.as(.item_fn, node);
        const params = t.list(f.params);
        const first = @backingInt(t.token(node));
        if (params.len == 0 or t.tag(params[0]) != .param_self or t.as(.param_self, params[0]).by_ref != .yes or
            v.tokens.tags[first] != .kw_fn or f.using != .none or v.tokens.tags[@backingInt(f.name)] != .ident)
        {
            try c.fault(method, .invalid_attribute, why);
            return null;
        }
        var end = if (f.body == .none) first else @backingInt(t.token(f.body));
        if (f.body == .none) {
            while (end < v.tokens.tags.len and v.tokens.tags[end] != .semi) : (end = v.mate(end) + 1) {}
            if (end == v.tokens.tags.len) {
                try c.fault(method, .invalid_attribute, why);
                return null;
            }
        }
        try e.range(first, end);
        const fun = v.word(@backingInt(f.name));
        const label = try mem.join(c.work, "::", &.{ module, name, fun });
        try out.print(c.work, "{{{s}::intercept(self,{s},(", .{
            wrapper,
            try @import("../builtin.zig").quote(c.work, label, false),
        });
        for (params[1..]) |arg| {
            const pat = if (t.tag(arg) == .param) t.as(.param, arg).pat else .none;
            if (pat == .none or t.tag(pat) != .pat_bind or t.as(.pat_bind, pat).sub != .none) {
                try c.fault(method, .invalid_attribute, why);
                return null;
            }
            try e.token(@backingInt(t.as(.pat_bind, pat).name));
            try out.append(c.work, ',');
        }
        try out.print(c.work, "),|__provider,__args| <__Provider as {s}>::{s}(__provider", .{ name, fun });
        for (0..params.len - 1) |i| try out.print(c.work, ",__args.{d}", .{i});
        try out.appendSlice(c.work, "))}");
    }
    try out.append(c.work, '}');
    return out.items;
}

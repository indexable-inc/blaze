const std = @import("std");
const ids = @import("../../ids.zig");
const effect = @import("../../effect.zig");
const tree = @import("../../syntax/tree.zig");
const tt = @import("../tt.zig");
const Tokens = @import("../../syntax/tokens.zig").Tokens;
const Crate = @import("../crate.zig").Crate;
const Place = @import("../defs.zig").Place;
const generics = @import("generics.zig");
const construct = @import("construct.zig");
const lang = @import("input.zig").lang;
const Str = []const u8;
const heap = std.heap;
const mem = std.mem;
const Allocator = std.mem.Allocator;
const Bytes = std.ArrayList(u8);
const Def = ids.Def;
pub const Key = enum {
    Clone,
    Copy,
    PartialEq,
    Default,
    Eq,
    Debug,
    Hash,
    Ord,
    PartialOrd,
    CoercePointee,
    ConstParamTy,
    From,
    Reborrow,
    CoerceShared,
};

fn eq(a: Str, b: Str) bool {
    return mem.eql(u8, a, b);
}

pub fn deferred(name: Str) bool {
    return eq(name, "derive") or eq(name, "derive_const");
}

fn canGenerate(c: *Crate, at: Place) !bool {
    if (!c.atMacroLimit(at.buffer)) return true;
    try c.fault(at, .recursion_limit, "item macro call");
    return false;
}

pub fn attributes(c: *Crate, walk: anytype) !void {
    // Generated impls cannot add derives to the original list.
    const first = c.builtins.checked;
    c.builtins.checked = c.rows.len;
    for (first..c.rows.len) |index| {
        const d = try Def.init(c.options.id, @intCast(index));
        const row = c.row(d);
        if (row.kind == .constructor) continue;
        const state = &c.builtins.attributes;
        if (state.allocator) |p| if (std.meta.eql(p, row.place) and try canGenerate(c, p))
            try @import("attributes.zig").allocatorShim(c, walk, d);
        if (state.alloc_error) |p| if (std.meta.eql(p, row.place) and try canGenerate(c, p))
            try @import("attributes.zig").failureShim(c, walk, d);
        try each(c, walk, d, c.attrs(d));
    }
}

/// Runs the derives among the attributes `places` on `d`.
pub fn each(c: *Crate, walk: anytype, d: Def, places: []const Place) !void {
    var copy = false;
    for (places) |at| {
        const t = c.ast(at.buffer);
        if (t.tag(at.node) != .attr or c.proc(at) != null or c.macros.refused_attrs.contains(at)) continue;
        const attr = t.as(.attr, at.node);
        const derived = c.builtins.attributes.derives.get(at) orelse
            try @import("attributes.zig").settleDerive(c, c.scope(d), c.column(d, .place), at);
        if (derived) |is_const| {
            try list(c, walk, d, at, attr.args, is_const, &copy);
            continue;
        }
        const path = t.as(.path, attr.path);
        if (path.global == .no and path.segments.len == 2 and c.options.edition.isBlaze()) {
            const words = t.list(path.segments);
            const v = c.view(at.buffer);
            if (eq(v.word(@backingInt(t.token(words[0]))), "blaze") and
                eq(v.word(@backingInt(t.token(words[1]))), "intercept"))
            {
                // `attrs.zig` has refused it elsewhere.
                if (c.column(d, .kind) != .trait) continue;
                const start = @backingInt(attr.args.start);
                if (@backingInt(attr.args.end) != start + 3 or
                    v.tokens.tags[start] != .l_paren or
                    v.tokens.tags[start + 1] != .ident)
                {
                    try c.fault(at, .invalid_attribute, "expected #[blaze::intercept(Wrapper)] on a trait");
                    continue;
                }
                if (!try canGenerate(c, at)) continue;
                const builtin = @import("../builtin.zig");
                const scope = c.scope(d);
                if (try generics.intercept(
                    c,
                    c.column(d, .place),
                    v.word(start + 1),
                    try builtin.moduleName(c, scope),
                )) |source| {
                    // The signatures are copied from the trait. Reparse them
                    // with their own receiver and parameter modes.
                    try walk.derived(scope, at, try builtin.generatedAt(c.work, v, v.origin(start), source));
                }
                continue;
            }
        }
        if (path.segments.len != 1 or path.global == .yes) continue;
        const name = c.view(at.buffer).word(@backingInt(t.token(t.list(path.segments)[0])));
        if (!deferred(name)) continue;
        try list(c, walk, d, at, attr.args, eq(name, "derive_const"), &copy);
    }
}

/// The macros that a derive names, in order.
const Named = struct {
    v: tt.View,
    i: u32,
    end: u32,
    segments: std.ArrayList(ids.Symbol) = .empty,

    const Macro = struct { tok: u32, found: ?Def, reported: bool = false };

    fn init(v: tt.View, args: tree.Range) error{InvalidDerive}!Named {
        const start = @backingInt(args.start);
        const end = @backingInt(args.end);
        if (start >= end or end - start < 2 or v.tokens.tags[start] != .l_paren or v.mate(start) != end - 1) {
            return error.InvalidDerive;
        }
        return .{ .v = v, .i = start + 1, .end = end - 1 };
    }

    fn next(n: *Named, c: *Crate, scope: Def, settled: ?Place) !?Macro {
        const tags = n.v.tokens.tags;
        const end = n.end;
        if (n.i >= end) return null;
        n.segments.clearRetainingCapacity();
        const outer = n.i;
        while (n.i < end and tags[n.i] == .open_none) n.i += 1;
        if (n.i == end) return error.InvalidDerivePath;
        const inner = n.i;
        const global = tags[n.i] == .colon_colon;
        if (global) n.i += 1;
        while (true) {
            if (n.i >= end or !tt.ident(tags[n.i])) return error.InvalidDerivePath;
            try n.segments.append(c.work, try c.intern(n.v.word(n.i)));
            n.i += 1;
            if (n.i >= end or tags[n.i] != .colon_colon) break;
            n.i += 1;
        }
        const tok = n.i - 1;
        var open = inner;
        while (open > outer) {
            open -= 1;
            if (n.v.mate(open) != n.i) return error.InvalidDerivePath;
            n.i += 1;
        }
        if (n.i < end and tags[n.i] != .comma) return error.InvalidDeriveSeparator;
        n.i += 1;
        const collect = @import("../collect.zig");
        const site = collect.definition(c, n.v.tokens.context(inner + @as(u32, @intFromBool(global))));
        const r = collect.markedPath(
            c,
            scope,
            site,
            .attribute,
            n.segments.items,
            if (global) c.absolute(n.v.tokens.editionAt(inner)) else .scope,
        ) orelse {
            // A helper probes before imports settle. Only the final list can search.
            if (settled) |at| {
                if (c.options.edition == .blaze2027 and !global and !collect.opaqueMark(c, site)) {
                    if (try c.foundMacro(scope, n.segments.items, at, .attribute)) |res| {
                        if (res == .err) return .{ .tok = tok, .found = null, .reported = true };
                        return .{ .tok = tok, .found = res.def };
                    }
                }
            }
            return .{ .tok = tok, .found = null };
        };
        return .{ .tok = tok, .found = if (r.res == .def and r.unresolved == 0) r.res.def else null };
    }
};

/// Whether a macro that the derive `at` names claims the attribute `name`. Null while one of them has no meaning yet.
pub fn claims(c: *Crate, scope: Def, at: Place, name: ids.Symbol) !?bool {
    var unknown = false;
    // `list` reports what is wrong with the derive.
    var named = Named.init(c.view(at.buffer), c.ast(at.buffer).as(.attr, at.node).args) catch return false;
    while (named.next(c, scope, null) catch |err| switch (err) {
        error.OutOfMemory => return error.OutOfMemory,
        else => return false,
    }) |x| {
        const m = x.found orelse {
            unknown = true;
            continue;
        };
        for (@import("../proc.zig").helpersOf(c, m) orelse continue) |helper| if (helper == name) return true;
    }
    return if (unknown) null else false;
}

/// `copy`: whether this list or one before it derives Copy.
fn list(c: *Crate, walk: anytype, d: Def, at: Place, args: tree.Range, is_const: bool, copy: *bool) !void {
    const v = c.view(at.buffer);
    const scope = c.scope(d);
    var found: std.ArrayList(struct { tok: u32, home: *const Crate, name: Str }) = .empty;
    var named = Named.init(v, args) catch return c.fault(at, .invalid_attribute, "derive");
    while (named.next(c, scope, at) catch |err| switch (err) {
        error.InvalidDerivePath => return c.fault(at, .invalid_attribute, "derive path"),
        error.InvalidDeriveSeparator => return c.fault(at, .invalid_attribute, "derive separator"),
        else => |e| return e,
    }) |x| {
        const tok = x.tok;
        const m = x.found orelse {
            if (!x.reported) try c.fault(at, .unresolved_macro, v.word(tok));
            continue;
        };
        if (try c.macroRefused(at, v, tok, m, true)) {
            const proc = @import("../proc.zig");
            if (proc.helpersOf(c, m)) |helpers| try proc.claim(c, d, helpers);
            continue;
        }
        const h = c.home(m);
        const key = h.metadata.items[m.index].builtin orelse {
            if (try walk.derive(d, at, m, v.origin(tok))) continue;
            try c.fault(at, .gap, v.word(tok));
            continue;
        };
        const name = c.text(if (key == .empty) c.column(m, .name) else key);
        copy.* = copy.* or eq(name, "Copy");
        try found.append(c.work, .{ .tok = tok, .home = h, .name = name });
    }
    if (found.items.len == 0 or !try canGenerate(c, at)) return;
    for (found.items) |x| {
        const tok = x.tok;
        const name = x.name;
        const row = c.row(d);
        if (row.kind == .foreign_type) {
            // An outer attribute receives the entire foreign block, including
            // its derives. Only its output can establish the actual target.
            const block = c.column(row.parent, .place);
            if (c.builtins.attributes.foreign_attrs.get(block)) |pending| {
                const tree_at = c.ast(pending.buffer);
                const path = tree_at.as(.path, tree_at.as(.attr, pending.node).path);
                const segments_at = tree_at.list(path.segments);
                const label = c.view(pending.buffer).word(@backingInt(tree_at.token(segments_at[segments_at.len - 1])));
                try c.fault(
                    at,
                    .gap,
                    try std.fmt.allocPrint(c.a, "{s}: awaiting outer attribute {s}", .{ name, label }),
                );
            } else try c.fault(at, .invalid_attribute, "derive on foreign type");
            continue;
        }
        const result = derive(
            c,
            x.home,
            d,
            name,
            @import("../builtin.zig").generatedOrigin(v, tok),
            is_const,
            copy.*,
        ) catch |err| {
            if (err == error.OutOfMemory) return error.OutOfMemory;
            try c.fault(at, .gap, try std.fmt.allocPrint(c.a, "{s}: {s}", .{ name, @errorName(err) }));
            continue;
        };
        try walk.derived(scope, at, result);
    }
}

fn diagnostic(h: *const Crate, name: Str) ?Def {
    for (h.diagnosticItems()) |item| {
        if (eq(h.text(item.name), name) and h.column(item.def, .kind) == .trait) return item.def;
    }
    return null;
}

fn required(h: *const Crate, d: Def) !Def {
    const p = h.column(d, .place);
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

/// Each field's type must have the trait. The impl may be const although the field's is not.
const check = "if false{const fn __is<T:__Trait+?__Sized>(_:&T){}";

/// In front of each function of a derived impl. A limit on a file or a package covers its text, and nobody but the
/// derive can write an exception into it. Whoever calls the function still has its effects.
pub const may_all = blk: {
    var words: Str = "";
    for (std.enums.values(effect.Effect)) |e| {
        // No limit on a file or a package forbids this one.
        if (e != .given) words = words ++ (if (words.len == 0) "" else ",") ++ effect.word(e);
    }
    break :blk "#[blaze::may(" ++ words ++ ")]";
};

fn derive(
    c: *Crate,
    library: *const Crate,
    derived_item: Def,
    name: Str,
    origin: Tokens.Origin,
    is_const: bool,
    copies: bool,
) !Tokens {
    const key = std.meta.stringToEnum(Key, name) orelse return error.UnsupportedDerive;
    const location = c.column(derived_item, .place);
    const t = c.ast(location.buffer);
    const generic_params = switch (t.get(location.node)) {
        inline .item_struct, .item_enum, .item_union => |x| x.generics,
        else => return error.InvalidDeriveTarget,
    };
    if (key == .From or key == .Reborrow or key == .CoerceShared) {
        return @import("extra.zig").expand(c, library, derived_item, name, origin, is_const);
    }
    if (key == .CoercePointee) {
        if (is_const) return error.ConstPointee;
        return generics.pointee(c, library, derived_item, location, generic_params, origin);
    }
    const trait = (if (key == .ConstParamTy) lang(c, library, "const_param_ty") else diagnostic(library, name)) orelse
        return error.MissingDeriveTrait;
    const equality = if (key == .ConstParamTy)
        diagnostic(library, "Eq") orelse return error.MissingEquality
    else
        Def.none;
    const union_clone = t.tag(location.node) == .item_union and key == .Clone;
    const is_packed = union_clone or (packedRepr(c, derived_item) and key != .Default and key != .Copy);
    const copy = if (is_packed) lang(c, library, "copy") orelse return error.MissingPackedCopy else Def.none;
    const marker = if (key == .PartialEq)
        lang(c, library, "structural_peq") orelse return error.MissingStructuralMarker
    else
        Def.none;
    var spans: construct.SourceMap = .empty;
    var out: Bytes = .empty;
    // `Crate.source` copies what it gives.
    const a = c.work;
    const ty = c.text(c.column(derived_item, .name));
    for (0..@as(usize, if (marker == Def.none) 1 else 2)) |i| {
        const structural = marker != Def.none and i == 0;
        const constant = is_const and !structural;
        try out.appendSlice(
            a,
            if (constant) "#[automatically_derived] const impl" else "#[automatically_derived] impl",
        );
        const bound: Str = if (key == .Default and t.tag(location.node) == .item_enum)
            ""
        else if (key == .ConstParamTy)
            "__Equality+__Trait"
        else if (constant)
            "[const] __Trait"
        else
            "__Trait";
        const packed_bound: ?Str = if (!structural and is_packed) "__Packed" else null;
        try generics.write(c, location, generic_params, &out, bound, packed_bound);
        try out.appendSlice(a, if (structural) " __Structural for " else " __Trait for ");
        try out.appendSlice(a, "r#");
        try out.appendSlice(a, ty);
        try generics.args(c, location, generic_params, &out);
        try generics.predicates(c, location, generic_params, &out);
        try generics.projected(c, derived_item, location, generic_params, &out, bound, packed_bound);
        if (structural) try out.appendSlice(a, "{}");
    }
    try out.appendSlice(a, " {");
    if (key != .Copy and key != .ConstParamTy) try out.appendSlice(a, may_all);
    var helpers: Helpers = .{};
    var method = Def.none;
    var state = Def.none;
    var ordering = Def.none;
    var option = Def.none;
    switch (key) {
        .Copy, .ConstParamTy => {},
        .Clone, .PartialEq, .Default => {
            method = try required(library, trait);
            const fun = c.text(c.column(method, .name));
            try out.print(a, "fn {s}", .{fun});
            try out.appendSlice(a, switch (key) {
                .Clone => "(&self)->Self {",
                .PartialEq => "(&self,other:&Self)->bool {",
                .Default => "()->Self {",
                else => unreachable,
            });
            if (key == .Clone and copies and !union_clone and !generics.types(c, location, generic_params)) {
                try out.appendSlice(a, check);
                try construct.write(c, location, &out, &spans, .check, is_packed, fun);
                try out.appendSlice(a, "}*self");
            } else try construct.write(
                c,
                location,
                &out,
                &spans,
                if (key == .Clone) .clone else if (key == .PartialEq) .equal else .default,
                is_packed,
                fun,
            );
            try out.appendSlice(a, "}");
        },
        .Eq => {
            method = for (library.diagnosticItems()) |item| {
                if (eq(library.text(item.name), "assert_receiver_is_total_eq") and
                    library.column(item.def, .parent) == trait)
                {
                    break item.def;
                }
            } else return error.MissingEqualityCheck;
            const fun = c.text(c.column(method, .name));
            try out.print(a, "fn {s}(&self){{{s}", .{ fun, check });
            try construct.write(c, location, &out, &spans, .check, is_packed, fun);
            try out.appendSlice(a, "}}");
        },
        .Debug => {
            method = try required(library, trait);
            helpers = try formatting(c, library, method);
            const fun = c.text(c.column(method, .name));
            try out.print(a, "fn {s}(&self,__fmt:&mut __Fmt<'_>)->__Return{{", .{fun});
            try construct.writeDebug(
                c,
                location,
                &out,
                &spans,
                is_packed,
                library.text(library.column(helpers.record, .name)),
                library.text(library.column(helpers.tuple, .name)),
            );
            try out.append(a, '}');
        },
        .Hash => {
            method = try required(library, trait);
            state = try stateBound(library, method);
            const fun = c.text(c.column(method, .name));
            try out.print(a, "fn {s}<__H:__State>(&self,__state:&mut __H){{", .{fun});
            try construct.write(c, location, &out, &spans, .hash, is_packed, fun);
            try out.append(a, '}');
        },
        .Ord, .PartialOrd => {
            method = try required(library, trait);
            const fun = c.text(c.column(method, .name));
            ordering = lang(c, library, "Ordering") orelse return error.MissingOrdering;
            if (key == .PartialOrd) option = lang(c, library, "Option") orelse return error.MissingOption;
            try out.print(a, "fn {s}(&self,other:&Self)->", .{fun});
            try out.appendSlice(a, if (key == .PartialOrd) "__Option<__Ordering>{" else "__Ordering{");
            try construct.write(c, location, &out, &spans, .order, is_packed, fun);
            try out.append(a, '}');
        },
        .CoercePointee, .From, .Reborrow, .CoerceShared => return error.UnsupportedDerive,
    }
    try out.append(a, '}');
    const lexed = try tt.lex(a, c.symbols, out.items, origin.edition);
    const origins = try a.alloc(Tokens.Origin, lexed.tokens.tags.len);
    const target: ids.Buffer = @fromBackingInt(@as(u32, @intCast(c.buffers.items.len)));
    const equality_name = try c.intern("__Equality");
    const ts = try c.intern("__Trait");
    const packed_name = try c.intern("__Packed");
    const structural_name = try c.intern("__Structural");
    const state_name = try c.intern("__State");
    const ordering_name = try c.intern("__Ordering");
    const option_name = try c.intern("__Option");
    const discriminant_name = try c.intern("__Disc");
    const formatter_name = try c.intern("__Fmt");
    const return_name = try c.intern("__Return");
    const sized_name = try c.intern("__Sized");
    const source = c.view(location.buffer);
    var copied = spans.items;
    for (lexed.tokens.text.all, origins, 0..) |spelling, *o, i| {
        const offset = lexed.tokens.starts.?.at(i);
        // User tokens can spell any of the compiler's private bindings.
        if (copied.len != 0 and copied[0].offset == offset) {
            o.* = source.origin(@backingInt(copied[0].token));
            o.joint = lexed.origin(@intCast(i)).joint;
            copied = copied[1..];
            continue;
        }
        o.* = origin;
        o.joint = lexed.origin(@intCast(i)).joint;
        if (spelling == .empty or lexed.tokens.tags[i] == .raw_ident) continue;
        const def = if (spelling == ts)
            (if (lexed.tokens.tags[i + 1] == .colon_colon) method else trait)
        else if (spelling == equality_name)
            equality
        else if (spelling == packed_name)
            copy
        else if (spelling == structural_name)
            marker
        else if (spelling == state_name)
            state
        else if (spelling == ordering_name)
            ordering
        else if (spelling == option_name)
            option
        else if (spelling == discriminant_name)
            try discriminant(c, library)
        else if (spelling == formatter_name)
            helpers.receiver
        else if (spelling == return_name)
            helpers.result
        else if (spelling == sized_name)
            lang(c, library, "sized") orelse return error.MissingSized
        else
            continue;
        if (def == Def.none) return error.DeriveBindingCollision;
        try c.direct.put(c.a, .{ .buffer = target, .token = @intCast(i) }, def);
    }
    if (copied.len != 0) return error.InvalidDeriveSpan;
    return .{
        .tags = lexed.tokens.tags,
        .text = lexed.tokens.text,
        .origin = .{ .loose = origins },
        .edition = origin.edition,
    };
}

fn stateBound(h: *const Crate, method: Def) !Def {
    const p = h.column(method, .place);
    const t = h.ast(p.buffer);
    const g = t.as(.item_fn, p.node).generics;
    if (g == .none) return error.HashState;
    const ps = t.list(t.as(.generics, g).params);
    if (ps.len != 1 or t.tag(ps[0]) != .param_type) return error.HashState;
    const bounds = t.list(t.as(.param_type, ps[0]).bounds);
    if (bounds.len != 1 or t.tag(bounds[0]) != .bound_trait) return error.HashState;
    const path = t.as(.bound_trait, bounds[0]).path;
    const q = t.as(.path, path);
    var buf: [16]ids.Symbol = undefined;
    if (q.segments.len == 0 or q.segments.len > buf.len) return error.HashState;
    const seg = h.segments(.{ .buffer = p.buffer, .node = path }, &buf);
    const r = h.table.resolve(h.scope(method), .types, seg, h.start(.{ .buffer = p.buffer, .node = path })) orelse
        return error.HashState;
    if (r.unresolved != 0 or r.res != .def) return error.HashState;
    return r.res.def;
}

fn discriminant(c: *Crate, h: *const Crate) !Def {
    if (c.builtins.discriminants.get(h.options.id)) |d| return d;
    const key = try c.intern("discriminant_value");
    for (h.rows.items(.name), 0..) |s, i| {
        if (s != key) continue;
        const d = try Def.init(h.options.id, @intCast(i));
        if (h.column(d, .kind) != .fn_) continue;
        for (h.attrs(d)) |at| {
            const t = h.ast(at.buffer);
            if (t.tag(at.node) != .attr) continue;
            const path = t.as(.attr, at.node).path;
            if (!eq(h.view(at.buffer).word(@backingInt(t.token(path))), "rustc_intrinsic")) continue;
            try c.builtins.discriminants.put(c.a, h.options.id, d);
            return d;
        }
    }
    return error.MissingDiscriminantIntrinsic;
}

test "rust.builtin ten field expansion" {
    const fixture = struct {
        fn read(_: Allocator, _: Str) anyerror!Str {
            return
            \\#[rustc_diagnostic_item="Clone"] trait Duplicate {fn dup(&self)->Self;}
            \\#[lang="sized"] trait Size {}
            \\pub struct Record(u8,u8,u8,u8,u8,u8,u8,u8,u8,u8);
            ;
        }
    };
    const t = std.testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const syms = try a.create(tt.Symbols);
    try syms.init(a);
    defer syms.deinit();
    var c = try @import("../crate.zig").build(a, .{
        .symbols = syms,
        .id = @fromBackingInt(0),
        .name = "sample",
        .file = "src/lib.rs",
        .read = fixture.read,
        .edition = .rust2024,
    });
    // A finished crate has none.
    c.work = a;
    const d = (c.lookup(c.table.root, .types, try c.intern("Record")) orelse return error.MissingRecord).def;
    const origin = c.view(@fromBackingInt(0)).origin(0);
    const now = @import("../../../accel/platform.zig").now;
    const fast = @import("builtin").mode == .fast;
    const n = if (fast) 4096 else 1;
    const warm = try derive(&c, &c, d, "Clone", origin, false, false);
    try t.expectEqual(10, mem.countScalar(ids.Symbol, warm.text.all, try c.intern("dup")) - 1);
    // A type that is Copy is read in one piece. Its fields are only checked, as they are not const in a const impl.
    const whole = try derive(&c, &c, d, "Clone", origin, true, true);
    try t.expectEqual(1, mem.countScalar(ids.Symbol, whole.text.all, try c.intern("dup")));
    try t.expectEqual(11, mem.countScalar(ids.Symbol, whole.text.all, try c.intern("__is")));
    const start = now();
    for (0..n) |_| {
        const tokens = try derive(&c, &c, d, "Clone", origin, false, false);
        mem.doNotOptimizeAway(tokens);
    }
    if (fast) std.debug.print("ten fields: {d} ns per token expansion\n", .{(now() - start) / n});
}

pub const Helpers = struct {
    method: Def = Def.none,
    receiver: Def = Def.none,
    result: Def = Def.none,
    record: Def = Def.none,
    tuple: Def = Def.none,
};

pub fn typePath(h: *const Crate, owner: Def, p: Place, ty: tree.Index) ?Def {
    const t = h.ast(p.buffer);
    if (ty == .none or t.tag(ty) != .ty_path) return null;
    return singlePath(h, owner, p, t.as(.ty_path, ty).path);
}

fn singlePath(h: *const Crate, owner: Def, p: Place, n: tree.Index) ?Def {
    const t = h.ast(p.buffer);
    const q = t.as(.path, n);
    if (q.segments.len != 1 or q.qself != .none) return null;
    const sym = h.symbol(p, t.token(t.list(q.segments)[0]));
    const r = h.table.resolve(h.scope(owner), .types, &.{sym}, h.start(.{ .buffer = p.buffer, .node = n })) orelse
        return null;
    return if (r.res == .def and r.unresolved == 0) r.res.def else null;
}

fn formatting(c: *Crate, h: *const Crate, method: Def) !Helpers {
    if (h.builtins.helpers.get(h.options.id)) |x| return x;
    if (c.builtins.helpers.get(h.options.id)) |x| return x;
    const result = try formatterHelpers(h, method);
    try c.builtins.helpers.put(c.a, h.options.id, result);
    return result;
}

/// Only the two slice overloads on the method's formatter accept arbitrary
/// field counts. A recipe can name a different formatter in the same crate.
pub fn formatterHelpers(h: *const Crate, method: Def) !Helpers {
    if (h.builtins.helpers.get(h.options.id)) |x| if (x.method == method) return x;
    const p = h.column(method, .place);
    const source = h.ast(p.buffer);
    const f = source.as(.item_fn, p.node);
    if (f.params.len != 2) return error.MissingFormatter;
    const param = source.list(f.params)[1];
    if (source.tag(param) != .param) return error.MissingFormatter;
    const ref = source.as(.param, param).ty;
    if (ref == .none or source.tag(ref) != .ty_ref) return error.MissingFormatter;
    var result: Helpers = .{
        .method = method,
        .receiver = typePath(h, method, p, source.as(.ty_ref, ref).ty) orelse return error.MissingFormatter,
        .result = typePath(h, method, p, f.ret) orelse return error.MissingFormatResult,
    };
    for (h.rows.items(.kind), 0..) |kind, i| {
        if (kind != .impl) continue;
        const owner = try Def.init(h.options.id, @intCast(i));
        const place = h.column(owner, .place);
        const t = h.ast(place.buffer);
        const impl = t.as(.item_impl, place.node);
        if (impl.trait != .none or typePath(h, owner, place, impl.self) != result.receiver) continue;
        for (t.list(impl.items)) |n| {
            if (t.tag(n) != .item_fn) continue;
            const fun = t.as(.item_fn, n);
            if (fun.params.len != 3 and fun.params.len != 4) continue;
            const params = t.list(fun.params);
            const last = params[params.len - 1];
            if (t.tag(last) != .param) continue;
            const ty = t.as(.param, last).ty;
            if (ty == .none or t.tag(ty) != .ty_ref) continue;
            const slice = t.as(.ty_ref, ty).ty;
            if (t.tag(slice) != .ty_slice) continue;
            const elem = t.as(.ty_slice, slice).elem;
            if (t.tag(elem) != .ty_ref or t.tag(t.as(.ty_ref, elem).ty) != .ty_dyn) continue;
            const def = h.owners.get(.{ .buffer = place.buffer, .node = n }) orelse continue;
            const bounds = t.list(t.as(.ty_dyn, t.as(.ty_ref, elem).ty).bounds);
            if (bounds.len != 1 or t.tag(bounds[0]) != .bound_trait) continue;
            if (singlePath(h, def, place, t.as(.bound_trait, bounds[0]).path) != h.column(method, .parent)) continue;
            if (typePath(h, def, place, fun.ret) != result.result) continue;
            const slot = if (params.len == 3) &result.tuple else &result.record;
            if (slot.* != Def.none) return error.AmbiguousFormatHelper;
            slot.* = def;
        }
    }
    if (result.record == Def.none or result.tuple == Def.none) return error.MissingFormatHelpers;
    return result;
}

test "rust.builtin an interceptor needs one expansion" {
    const t = std.testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const syms = try a.create(tt.Symbols);
    try syms.init(a);
    defer syms.deinit();
    for ([_]Str{ "0", "1" }, 0..) |limit, impls| {
        const source = try mem.concat(a, u8, &.{
            "#![recursion_limit = \"", limit, "\"]\n",
            \\struct Meter<T>(T);
            \\#[blaze::intercept(Meter)] trait Gauge {}
        });
        const c = try @import("../crate.zig").build(a, .{
            .symbols = syms,
            .id = @fromBackingInt(0),
            .name = "sample",
            .file = "lib.rs",
            .source = source,
            .read = @import("../proc.zig").Fake.read,
            .edition = .blaze,
        });
        errdefer for (c.faults()) |fault| std.debug.print("{t} {s}\n", .{ fault.code, fault.text });
        try t.expectEqual(1 - impls, c.faults().len);
        if (impls == 0) try t.expectEqual(.recursion_limit, c.faults()[0].code);
        try t.expectEqual(impls, mem.countScalar(@import("../defs.zig").Kind, c.rows.items(.kind), .impl));
    }
}

test "rust.builtin foreign block derives wait for the outer attribute output" {
    const names = @import("../crate.zig");
    const fixture = struct {
        fn read(_: Allocator, _: Str) anyerror!Str {
            return
            \\#[rustc_diagnostic_item="Clone"] trait Duplicate {fn dup(&self)->Self;}
            \\#[rustc_builtin_macro(Clone)] pub macro CopyValue($t:item){}
            \\#[transform] extern "C" { #[derive(CopyValue)] pub type Value; }
            ;
        }
    };
    const t = std.testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const syms = try a.create(tt.Symbols);
    try syms.init(a);
    defer syms.deinit();
    var options: names.Options = .{
        .symbols = syms,
        .id = @fromBackingInt(0),
        .name = "sample",
        .file = "lib.rs",
        .read = fixture.read,
        .edition = .rust2024,
    };
    var before = try names.build(a, options);
    try t.expectEqual(2, before.faults().len);
    try t.expectEqualStrings("Clone: awaiting outer attribute transform", before.faults()[1].text);
    var it = before.builtins.attributes.foreign_attrs.valueIterator();
    const call = (it.next() orelse return error.MissingOuterCall).*;
    const out = try tt.lex(a, syms, "#[derive(CopyValue)] pub struct Value(u8);", .rust2024);
    options.outputs = &.{.{ .call = call, .tokens = out.tokens }};
    const after = try names.build(a, options);
    try t.expectEqual(0, after.faults().len);
    try t.expectEqual(1, mem.countScalar(@import("../defs.zig").Kind, after.rows.items(.kind), .impl));
}

test "rust.builtin 3293 supplied derives allow intervening helpers without replacing the item" {
    const names = @import("../crate.zig");
    const fixture = struct {
        fn read(_: Allocator, source: Str) anyerror!Str {
            return source;
        }
    };
    const t = std.testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const syms = try a.create(tt.Symbols);
    try syms.init(a);
    defer syms.deinit();
    const left = try tt.lex(a, syms, "pub struct Left;", .rust2024);
    const right = try tt.lex(a, syms, "pub struct Right;", .rust2024);
    const helper = try syms.intern("label");
    for ([_]struct { Str, usize }{
        .{ "#[derive(a::First)] #[label(key=\"x\")] #[derive(b::Second)] pub struct S;", 0 },
        .{ "#[derive(a::First)] #[other] #[derive(b::Second)] pub struct S;", 1 },
        .{ "#[derive(a::First)] #[label] #[derive(b::Second)] pub struct S; #[label] struct T;", 1 },
    }) |case| {
        var options: names.Options = .{
            .symbols = syms,
            .id = @fromBackingInt(0),
            .name = "sample",
            .file = case[0],
            .read = fixture.read,
            .edition = .rust2024,
        };
        const before = try names.build(a, options);
        const target = before.lookup(before.table.root, .types, try syms.intern("S")).?.def;
        const attrs = before.attrs(target);
        options.outputs = &.{
            .{ .call = attrs[0], .tokens = left.tokens, .derive_helpers = &.{helper} },
            .{ .call = attrs[2], .tokens = right.tokens, .derive_helpers = &.{} },
        };
        const after = try names.build(a, options);
        try t.expectEqual(case[1], after.faults().len);
        for ([_]Str{ "Left", "S", "Right" }) |key| {
            try t.expect(after.lookup(after.table.root, .types, try syms.intern(key)) != null);
        }
    }
}

test "rust.builtin every derive keeps Rust method and pattern syntax on holders and values" {
    const fixture = struct {
        /// The macros and what they name, then the items. Blaze 2027 has no macros of its own, so there they are two
        /// crates.
        fn read(a: Allocator, file: Str) !Str {
            var out: Bytes = .empty;
            if (mem.eql(u8, file, "macros.rs")) {
                try out.appendSlice(
                    a,
                    "pub mod pre { pub mod rust_2024 {} } #[prelude_import] use crate::pre::rust_2024::*;",
                );
            }
            if (!mem.eql(u8, file, "items.rs")) try out.appendSlice(a,
                \\#[lang="sized"] pub trait Size {}
                \\#[lang="unsize"] pub trait Widen<T:?Size> {}
                \\#[lang="coerce_pointee_validated"] pub trait Validated {}
                \\#[lang="dispatch_from_dyn"] pub trait Dispatch<T> {}
                \\#[lang="coerce_unsized"] pub trait Coerce<T> {}
                \\#[lang="From"] pub trait Convert<T> { #[lang="from"] fn make(x:T)->Self; }
                \\#[lang="reborrow"] pub trait Again {}
                \\#[lang="coerce_shared"] pub trait Share<T> {}
                \\#[lang="const_param_ty"] pub trait Const {}
                \\#[lang="structural_peq"] pub trait Structural {}
                \\#[lang="Ordering"] pub enum Order { Smaller, Equal, Larger }
                \\#[lang="Option"] pub enum Maybe<T> { No, Yes(T) }
                \\#[rustc_diagnostic_item="Clone"] pub trait Duplicate {fn dup(x:&Self)->Self;}
                \\#[rustc_diagnostic_item="Copy"] pub trait Bits {}
                \\#[rustc_diagnostic_item="PartialEq"] pub trait Same {fn eq(x:&Self,y:&Self)->bool;}
                \\#[rustc_diagnostic_item="Eq"] pub trait Total {#[rustc_diagnostic_item="assert_receiver_is_total_eq"] fn check(x:&Self);}
                \\#[rustc_diagnostic_item="Default"] pub trait Init {fn init()->Self;}
                \\#[rustc_diagnostic_item="Ord"] pub trait Compare {fn cmp(x:&Self,y:&Self)->Order;}
                \\#[rustc_diagnostic_item="PartialOrd"] pub trait Partial {fn cmp(x:&Self,y:&Self)->Maybe<Order>;}
                \\pub trait State {}
                \\#[rustc_diagnostic_item="Hash"] pub trait Digest {fn hash<H:State>(x:&Self,h:&mut H);}
                \\pub struct Result;
                \\#[rustc_diagnostic_item="Formatter"] pub struct Printer<'a>(&'a str);
                \\#[rustc_diagnostic_item="Debug"] pub trait Show {fn fmt(x:&Self,p:&mut Printer<'_>)->Result;}
                \\impl<'a> Printer<'a> {
                \\    pub fn tuple(x:&Self,s:&str,xs:&[&dyn Show])->Result {Result}
                \\    pub fn record(x:&Self,s:&str,n:&[&str],xs:&[&dyn Show])->Result {Result}
                \\}
            );
            if (!mem.eql(u8, file, "items.rs")) {
                inline for (comptime std.enums.values(Key)) |key| {
                    const name = @tagName(key);
                    try out.print(a, "#[rustc_builtin_macro({s}{s})] pub macro D{s}($t:item){{}}", .{
                        name,
                        if (key == .CoerceShared) ",attributes(coerce_shared)" else "",
                        name,
                    });
                }
            }
            if (mem.eql(u8, file, "macros.rs")) return out.items;
            const derives =
                "#[derive(DClone,DCopy,DPartialEq,DEq,DDefault,DOrd,DPartialOrd,DHash,DDebug,DConstParamTy,DFrom,DReborrow,DCoerceShared)] #[coerce_shared(Target<u8>)]";
            if (mem.eql(u8, file, "items.rs")) try out.appendSlice(a, "use core::*; ");
            try out.appendSlice(
                a,
                "struct Target<T>(T);" ++ derives ++ "struct Value(u8);" ++ derives ++ "struct Holder(&str);" ++
                    \\#[repr(transparent)] #[derive(DCoercePointee)] struct Ptr<T:?Size>(*const T);
                    \\#[repr(transparent)] #[derive(DCoercePointee)] struct Ref<T:?Size>(&T);
                    \\#[derive(DClone)] enum Choice { Text { data: &str } }
                ,
            );
            return @import("../../syntax/spelled.zig").spelled(
                a,
                if (mem.eql(u8, file, "items.rs")) .blaze2027 else .rust2024,
                out.items,
            );
        }
    };
    const t = std.testing;
    for ([_]ids.Edition{ .rust2024, .blaze, .blaze2027 }) |edition| {
        var arena = heap.ArenaAllocator.init(t.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        const syms = try a.create(tt.Symbols);
        try syms.init(a);
        defer syms.deinit();
        const build = @import("../crate.zig").build;
        const apart = edition == .blaze2027;
        const macros = try build(a, .{
            .symbols = syms,
            .id = @fromBackingInt(0),
            .name = "core",
            .file = "macros.rs",
            .read = fixture.read,
            .edition = .rust2024,
        });
        const c = try build(a, .{
            .symbols = syms,
            .id = @fromBackingInt(1),
            .name = "sample",
            .file = if (apart) "items.rs" else "lib.rs",
            .read = fixture.read,
            .edition = edition,
            .deps = if (apart) &.{.{ .name = "core", .crate = &macros }} else &.{},
            .libraries = if (apart) &.{&macros} else &.{},
        });
        for (c.faults()) |f| std.debug.print("{s} {s}\n", .{ @tagName(f.code), f.text });
        try t.expectEqual(0, c.faults().len);
        const expected = if (edition == .blaze2027) ids.Edition.blaze else edition;
        var count: usize = 0;
        var functions: usize = 0;
        var matched = false;
        for (c.rows.items(.kind), c.rows.items(.place)) |kind, p| {
            if (kind != .impl or @backingInt(p.buffer) == 0) continue;
            count += 1;
            const tokens = c.view(p.buffer).tokens;
            for (tokens.tags, 0..) |tag, i| {
                if (tag == .kw_match) matched = true;
                if (tag == .kw_impl or tag == .kw_fn or tag == .kw_match) {
                    try t.expectEqual(expected, tokens.editionAt(@intCast(i)));
                }
            }
            const tr = c.ast(p.buffer);
            const impl = tr.as(.item_impl, p.node);
            for (tr.list(impl.items)) |n| {
                functions += 1;
                const made = tr.as(.item_fn, n);
                // A limit on the file has no hold on it.
                try t.expect(for (tr.list(made.attrs)) |attr| {
                    const segments = tr.list(tr.as(.path, tr.as(.attr, attr).path).segments);
                    if (mem.eql(u8, c.view(p.buffer).word(@backingInt(tr.token(segments[segments.len - 1]))), "may")) {
                        break true;
                    }
                } else false);
                for (tr.list(made.params)) |param| {
                    if (tr.tag(param) == .param) try t.expectEqual(tree.Mode.rust, tr.as(.param, param).mode);
                }
            }
        }
        // Each target adds a structural marker, and each pointee emits three impls.
        try t.expectEqual(2 * (13 + 1 + 3) + 1, count);
        try t.expect(matched);
        try t.expect(functions != 0);
    }
}

//! Terms as short Rust-like text, for failure lists. Unresolved variables
//! print as `?`, erased regions not at all.
const std = @import("std");
const ty = @import("ty.zig");
const ids = @import("../ids.zig");
const numbers = @import("numbers.zig");
const Def = ids.Def;
const Term = ty.Term;
const Io = std.Io;
const W = *Io.Writer;

/// Needs `text`, `name` and `parent` of an item query.
pub fn write(w: W, ts: ty.Types, q: anytype, t: Term) Io.Writer.Error!void {
    return term(w, ts, q, t, 0);
}

/// The same with the path of each item from its crate.
pub fn writePaths(w: W, ts: ty.Types, q: anytype, t: Term) Io.Writer.Error!void {
    return term(w, ts, Paths(@TypeOf(q)){ .q = q }, t, 0);
}

fn Paths(comptime Q: type) type {
    return struct {
        q: Q,
        pub const paths = true;

        fn text(s: @This(), name_: ids.Symbol) []const u8 {
            return s.q.text(name_);
        }

        fn name(s: @This(), d: Def) ids.Symbol {
            return s.q.name(d);
        }

        fn parent(s: @This(), d: Def) ?Def {
            return s.q.parent(d);
        }

        fn kind(s: @This(), d: Def) @TypeOf(s.q.kind(d)) {
            return s.q.kind(d);
        }
    };
}

/// The path of an item from its crate.
pub fn path(w: W, q: anytype, d: Def) Io.Writer.Error!void {
    return item(w, Paths(@TypeOf(q)){ .q = q }, d);
}

fn full(comptime Q: type) bool {
    return @typeInfo(Q) == .@"struct" and @hasDecl(Q, "paths");
}

fn item(w: W, q: anytype, d: Def) Io.Writer.Error!void {
    if (comptime full(@TypeOf(q))) {
        if (q.parent(d)) |up| {
            // A block that has items of its own. No path goes through it.
            if (q.kind(d) == .module and q.text(q.name(d)).len == 0) return item(w, q, up);
            try item(w, q, up);
            try w.writeAll("::");
        }
    }
    const word = q.text(q.name(d));
    if (comptime full(@TypeOf(q))) if (word.len == 0) return w.print("{{{{{t}}}}}", .{q.kind(d)});
    try w.writeAll(word);
}

/// Named by the item that it stands in. A number of the definition depends on what else was there before, and
/// a place moves with every line above, but the text of a refusal is kept for as long as its body is.
fn unnamed(w: W, q: anytype, kind: ty.Tag, d: Def) Io.Writer.Error!void {
    var at = d;
    while (q.parent(at)) |up| {
        at = up;
        const word = q.text(q.name(at));
        if (word.len != 0) return w.print("{{{t} in {s}}}", .{ kind, word });
    }
    try w.print("{{{t}}}", .{kind});
}

// Diagnostic callers elide regions. A signature supplies their names and binder scope.
fn explicit(comptime Q: type) bool {
    return @typeInfo(Q) == .@"struct" and @hasDecl(Q, "lifetime");
}

fn term(w: W, ts: ty.Types, q: anytype, t: Term, depth: u32) Io.Writer.Error!void {
    if (comptime explicit(@TypeOf(q))) {
        if (depth == ty.nesting_limit) return q.refuse(error.SignatureTooDeep);
        if (ts.tag(t) == .param or ts.tag(t) == .ct_param) {
            const index = if (ts.tag(t) == .param) ts.get(t).param.index else ts.get(t).ct_param.index;
            if (q.synthetic(index)) return w.print("__Arg{d}", .{index});
        }
        if (ts.tag(t) == .alias and ts.get(t).alias.kind == .opaque_) {
            return q.opaqueBounds(w, ts.get(t).alias) catch |err| q.refuse(err);
        }
        if (ts.tag(t) == .re_bound or ts.tag(t) == .re_param) return q.lifetime(w, t);
    } else if (depth == 12) return w.writeAll("..");
    const n = depth + 1;
    switch (ts.get(t)) {
        .prim => |p| try w.writeAll(if (p == .never) "!" else @tagName(p)),
        .arbitrary_int => |x| try w.print("{c}{d}", .{ @as(u8, if (x.value.signed) 'i' else 'u'), x.value.bits }),
        inline .adt, .fn_def => |x| {
            try item(w, q, x.def);
            try generics(w, ts, q, ts.items(x.args), n);
        },
        .foreign => |x| try item(w, q, x.def),
        .ref => |x| {
            try w.writeByte('&');
            if (comptime explicit(@TypeOf(q))) {
                try term(w, ts, q, x.region, n);
                try w.writeByte(' ');
            }
            if (x.mutability == .mut) try w.writeAll("mut ");
            try term(w, ts, q, x.ty, n);
        },
        .ptr => |x| {
            try w.writeAll(if (x.mutability == .mut) "*mut " else "*const ");
            try term(w, ts, q, x.ty, n);
        },
        .slice => |x| {
            try w.writeByte('[');
            try term(w, ts, q, x.elem, n);
            try w.writeByte(']');
        },
        .array => |x| {
            try w.writeByte('[');
            try term(w, ts, q, x.elem, n);
            try w.writeAll("; ");
            try term(w, ts, q, x.len, n);
            try w.writeByte(']');
        },
        .tuple => |x| {
            if (x.names != .empty) {
                var names = std.mem.splitScalar(u8, q.text(x.names)[1..], ',');
                try w.writeByte('{');
                for (ts.items(x.elems), 0..) |elem, i| {
                    if (i != 0) try w.writeAll(", ");
                    try w.print("{s}: ", .{names.next().?});
                    try term(w, ts, q, elem.term(), n);
                }
                return w.writeByte('}');
            }
            try w.writeByte('(');
            const elems = ts.items(x.elems);
            try list(w, ts, q, elems, n);
            try w.writeAll(if (elems.len == 1) ",)" else ")");
        },
        .fn_ptr => |x| {
            try term(w, ts, try binder(w, &q, x.regions), x.sig, n);
        },
        .sig => |x| {
            const all = ts.items(x.tys);
            if (x.flags.pure) try w.writeAll("pure ");
            if (comptime explicit(@TypeOf(q))) {
                if (x.flags.is_unsafe) try w.writeAll("unsafe ");
                if (x.abi != .empty) try w.print("extern \"{s}\" ", .{q.text(x.abi)});
            }
            try w.writeAll("fn(");
            try list(w, ts, q, all[0 .. all.len - 1], n);
            if (comptime explicit(@TypeOf(q))) {
                if (x.flags.variadic) try w.writeAll(if (all.len == 1) "..." else ", ...");
            }
            try w.writeByte(')');
            if (comptime full(@TypeOf(q)) or explicit(@TypeOf(q))) if (all[all.len - 1].term() == Term.unit) return;
            try w.writeAll(" -> ");
            try term(w, ts, q, all[all.len - 1].term(), n);
        },
        inline .closure, .coroutine, .coroutine_closure => |x, k| if (comptime full(@TypeOf(q)))
            try item(w, q, x.def)
        else
            try unnamed(w, q, k, x.def),
        .dynamic => |x| {
            try w.writeAll("dyn ");
            const inner = try binder(w, &q, x.regions);
            for (ts.items(x.preds), 0..) |p, i| {
                if (i != 0) try w.writeAll(" + ");
                try term(w, ts, inner, p.term(), n);
            }
            if (comptime explicit(@TypeOf(q))) {
                try w.writeAll(" + ");
                try term(w, ts, inner, x.region, n);
            }
        },
        inline .param, .re_param, .ct_param => |x| if (x.name == .empty)
            try w.print("#{d}", .{x.index})
        else
            try w.writeAll(q.text(x.name)),
        .alias => |x| {
            const args = ts.items(x.args);
            if (x.kind == .projection and args.len != 0) {
                try projection(w, ts, q, x.def, args, n);
            } else {
                try w.writeAll(if (x.kind == .opaque_) "impl#" else "");
                try item(w, q, x.def);
                try generics(w, ts, q, args, n);
            }
        },
        .pattern => |x| {
            try term(w, ts, q, x.ty, n);
            try w.print(" is {t}", .{x.kind});
        },
        .infer => |x| try w.writeAll(switch (x.kind) {
            .general => "?",
            .int => "?int",
            .float => "?float",
        }),
        .re_infer, .ct_infer => try w.writeByte('?'),
        .placeholder => |x| try w.print("!{d}", .{x.id}),
        .err => try w.writeAll("{error}"),
        .re_static => try w.writeAll("'static"),
        .re_erased => try w.writeAll("'_"),
        .re_bound => |x| try w.print("'b{d}.{d}", .{ x.depth, x.index }),
        .re_placeholder => |x| try w.print("'!{d}", .{x.index}),
        .ct_int => |x| {
            const number = numbers.value(ts, x);
            if (x.ty == Term.bool) return w.print("{}", .{number != 0});
            if (x.ty == Term.prim(.char)) return character(w, @intCast(number));
            try w.print("{d}", .{number});
        },
        .ct_tree => |x| {
            try term(w, ts, q, x.ty, n);
            try generics(w, ts, q, ts.items(x.fields), n);
        },
        .ct_str => |x| try w.print("\"{s}\"", .{q.text(x.text)}),
        .ct_unevaluated => |x| {
            const word = q.text(q.name(x.def));
            try w.print("const {s}", .{if (word.len == 0) "{..}" else word});
            try generics(w, ts, q, ts.items(x.args), n);
        },
        .list => |items| try list(w, ts, q, items, n),
        .is_trait => |x| {
            const inner = try binder(w, &q, x.regions);
            const args = ts.items(x.args);
            if (args.len != 0) try term(w, ts, inner, args[0].term(), n);
            try w.writeAll(": ");
            if (x.constness != .not) try w.writeAll(if (x.constness == .const_) "const " else "[const] ");
            if (x.polarity == .negative) try w.writeByte('!');
            try item(w, q, x.trait);
            if (args.len != 0) try generics(w, ts, inner, args[1..], n);
        },
        .is_projection => |x| {
            const inner = try binder(w, &q, x.regions);
            try projection(w, ts, inner, x.def, ts.items(x.args), n);
            try w.writeAll(" == ");
            try term(w, ts, inner, x.term.term(), n);
        },
        .outlives_region => |x| {
            try term(w, ts, q, x.a, n);
            try w.writeAll(": ");
            try term(w, ts, q, x.b, n);
        },
        .outlives_ty => |x| {
            try term(w, ts, q, x.ty, n);
            try w.writeAll(": ");
            try term(w, ts, q, x.region, n);
        },
        .each_field => |x| {
            const args = ts.items(x.args);
            try w.writeAll("each ");
            try term(w, ts, q, args[0].term(), n);
            try w.writeAll(": ");
            try item(w, q, x.trait);
            try generics(w, ts, q, args[1..], n);
        },
        .const_holds => |x| try term(w, ts, q, x.value, n),
        .const_has_type => |x| {
            try w.writeAll("const ");
            try term(w, ts, q, x.value, n);
            try w.writeAll(": ");
            try term(w, ts, q, x.ty, n);
        },
        .exists_trait => |x| {
            try item(w, q, x.trait);
            try generics(w, ts, q, ts.items(x.args), n);
        },
        .exists_projection => |x| {
            try w.print("{s}=", .{q.text(q.name(x.def))});
            try term(w, ts, q, x.term.term(), n);
        },
        .exists_auto => |x| try item(w, q, x.trait),
    }
}

fn binder(w: W, q: anytype, regions: u32) Io.Writer.Error!@TypeOf(q.*) {
    if (comptime explicit(@TypeOf(q.*))) return q.bind(w, regions);
    if (regions != 0) try w.print("for<{d}> ", .{regions});
    return q.*;
}

fn projection(w: W, ts: ty.Types, q: anytype, d: Def, args: []const ty.Arg, n: u32) !void {
    try w.writeByte('<');
    if (args.len != 0) try term(w, ts, q, args[0].term(), n);
    if (q.parent(d)) |tr| {
        try w.writeAll(" as ");
        try item(w, q, tr);
    }
    if (args.len != 0) try generics(w, ts, q, args[1..], n);
    try w.print(">::{s}", .{q.text(q.name(d))});
}

fn generics(w: W, ts: ty.Types, q: anytype, args: []const ty.Arg, n: u32) !void {
    for (args) |arg| {
        if (arg.term() != Term.re_erased) break;
    } else return;
    try w.writeByte('<');
    try list(w, ts, q, args, n);
    try w.writeByte('>');
}

fn list(w: W, ts: ty.Types, q: anytype, args: []const ty.Arg, n: u32) !void {
    var first = true;
    for (args) |arg| {
        if (arg.term() == Term.re_erased) continue;
        if (!first) try w.writeAll(", ");
        first = false;
        try term(w, ts, q, arg.term(), n);
    }
}

/// Characters that cannot be seen or told from a space, that join the letter before them, or that turn the text around
/// them. By the data of Unicode 17.0.0: Cc, Cf, Zs, Zl, Zp and Co without NUL and the space, what is ignorable by
/// default, and each mark whose script is Inherited. rustc also escapes the other marks that extend a letter and what
/// is not assigned.
const unseen = [_][2]u21{
    .{ 0x1, 0x1f },
    .{ 0x7f, 0xa0 },
    .{ 0xad, 0xad },
    .{ 0x300, 0x36f },
    .{ 0x485, 0x486 },
    .{ 0x600, 0x605 },
    .{ 0x61c, 0x61c },
    .{ 0x64b, 0x655 },
    .{ 0x670, 0x670 },
    .{ 0x6dd, 0x6dd },
    .{ 0x70f, 0x70f },
    .{ 0x890, 0x891 },
    .{ 0x8e2, 0x8e2 },
    .{ 0x951, 0x954 },
    .{ 0x115f, 0x1160 },
    .{ 0x1680, 0x1680 },
    .{ 0x17b4, 0x17b5 },
    .{ 0x180b, 0x180f },
    .{ 0x1ab0, 0x1add },
    .{ 0x1ae0, 0x1aeb },
    .{ 0x1cd0, 0x1cd2 },
    .{ 0x1cd4, 0x1ce0 },
    .{ 0x1ce2, 0x1ce8 },
    .{ 0x1ced, 0x1ced },
    .{ 0x1cf4, 0x1cf4 },
    .{ 0x1cf8, 0x1cf9 },
    .{ 0x1dc0, 0x1dff },
    .{ 0x2000, 0x200f },
    .{ 0x2028, 0x202f },
    .{ 0x205f, 0x206f },
    .{ 0x20d0, 0x20f0 },
    .{ 0x3000, 0x3000 },
    .{ 0x302a, 0x302d },
    .{ 0x3099, 0x309a },
    .{ 0x3164, 0x3164 },
    .{ 0xe000, 0xf8ff },
    .{ 0xfe00, 0xfe0f },
    .{ 0xfe20, 0xfe2d },
    .{ 0xfeff, 0xfeff },
    .{ 0xffa0, 0xffa0 },
    .{ 0xfff0, 0xfffb },
    .{ 0x101fd, 0x101fd },
    .{ 0x102e0, 0x102e0 },
    .{ 0x110bd, 0x110bd },
    .{ 0x110cd, 0x110cd },
    .{ 0x1133b, 0x1133b },
    .{ 0x13430, 0x1343f },
    .{ 0x1bca0, 0x1bca3 },
    .{ 0x1cf00, 0x1cf2d },
    .{ 0x1cf30, 0x1cf46 },
    .{ 0x1d167, 0x1d169 },
    .{ 0x1d173, 0x1d182 },
    .{ 0x1d185, 0x1d18b },
    .{ 0x1d1aa, 0x1d1ad },
    .{ 0xe0000, 0xe0fff },
    .{ 0xf0000, 0xffffd },
    .{ 0x100000, 0x10fffd },
};

pub fn character(w: W, c: u21) Io.Writer.Error!void {
    try w.writeByte('\'');
    try letter(w, c, '\'');
    try w.writeByte('\'');
}

/// `c` between two of `quote`. ASCII is as rustc writes it, and so is what `unseen` has.
pub fn letter(w: W, c: u21, quote: u8) Io.Writer.Error!void {
    switch (c) {
        0 => return w.writeAll("\\0"),
        '\t' => return w.writeAll("\\t"),
        '\r' => return w.writeAll("\\r"),
        '\n' => return w.writeAll("\\n"),
        '\\' => return w.writeAll("\\\\"),
        else => if (c == quote) return w.print("\\{u}", .{c}),
    }
    for (unseen) |run| if (run[0] <= c and c <= run[1]) return w.print("\\u{{{x}}}", .{c});
    try w.print("{u}", .{c});
}

const TestNames = struct {
    pub fn text(_: @This(), s: ids.Symbol) []const u8 {
        return switch (@backingInt(s)) {
            1 => "Map",
            2 => "Iterator",
            3 => "Item",
            else => "T",
        };
    }

    pub fn name(_: @This(), d: Def) ids.Symbol {
        return @fromBackingInt(d.index);
    }

    pub fn parent(_: @This(), _: Def) ?Def {
        return .{ .crate = 0, .index = 2 };
    }
};

test "rust.types.show prints predicates with generics and leaves erased regions out" {
    const t = std.testing;
    const global = try t.allocator.create(ty.Global);
    defer t.allocator.destroy(global);
    try global.init(t.allocator);
    defer global.deinit();
    const local = try t.allocator.create(ty.Types.Local);
    defer t.allocator.destroy(local);
    try local.init(t.allocator);
    defer local.deinit();
    const ts: ty.Types = .{ .global = global, .local = local };
    const ref = try ts.make(.{ .ref = .{
        .region = .re_erased,
        .ty = try ts.make(.{ .infer = .{ .kind = .int, .id = 0 } }),
        .mutability = .mut,
    } });
    const map = try ts.make(.{ .adt = .{
        .def = .{ .crate = 0, .index = 1 },
        .args = try ts.list(&.{ .of(.region, .re_erased), .of(.ty, ref) }),
    } });
    const args = try ts.list(&.{.of(.ty, map)});
    var out = Io.Writer.Allocating.init(t.allocator);
    defer out.deinit();
    try write(
        &out.writer,
        ts,
        TestNames{},
        try ts.make(.{ .is_projection = .{
            .regions = 1,
            .def = .{ .crate = 0, .index = 3 },
            .args = args,
            .term = .of(.ty, .unit),
        } }),
    );
    try out.writer.writeAll("; ");
    try write(
        &out.writer,
        ts,
        TestNames{},
        try ts.make(.{ .is_trait = .{
            .regions = 0,
            .trait = .{ .crate = 0, .index = 2 },
            .args = args,
            .polarity = .positive,
            .constness = .maybe,
        } }),
    );
    try t.expectEqualStrings(
        "for<1> <Map<&mut ?int> as Iterator>::Item == (); Map<&mut ?int>: [const] Iterator",
        out.written(),
    );
}

test "rust.types.show prints a const argument as it is written" {
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const ts: ty.Types = .{ .global = try a.create(ty.Global), .local = try a.create(ty.Types.Local) };
    try ts.global.init(a);
    try ts.local.?.init(a);
    var out = Io.Writer.Allocating.init(a);
    const small = try ts.make(.{ .arbitrary_int = .{ .value = .{ .bits = 7, .signed = true } } });
    const most = std.math.maxInt(u128);
    for ([_]struct { Term, u128, []const u8 }{
        .{ .prim(.i8), most, "-1" },
        .{ .prim(.i8), 5, "5" },
        .{ small, most, "-1" },
        .{ .prim(.isize), most, "-1" },
        .{ .prim(.i128), 1 << 127, "-170141183460469231731687303715884105728" },
        .{ .prim(.u128), most, "340282366920938463463374607431768211455" },
        .{ .prim(.char), 0xe9, "'é'" },
        .{ .prim(.char), '"', "'\"'" },
        .{ .prim(.char), '\'', "'\\''" },
        .{ .prim(.char), '\\', "'\\\\'" },
        .{ .prim(.char), '\n', "'\\n'" },
        .{ .prim(.char), 0x1b, "'\\u{1b}'" },
        .{ .prim(.char), 0x7f, "'\\u{7f}'" },
        .{ .prim(.char), 0xa0, "'\\u{a0}'" },
        .{ .prim(.char), 0xa1, "'¡'" },
        .{ .prim(.char), 0x301, "'\\u{301}'" },
        .{ .prim(.char), 0x61c, "'\\u{61c}'" },
        .{ .prim(.char), 0x2028, "'\\u{2028}'" },
        .{ .prim(.char), 0x202e, "'\\u{202e}'" },
        .{ .prim(.char), 0x3099, "'\\u{3099}'" },
        .{ .prim(.char), 0xe000, "'\\u{e000}'" },
        .{ .prim(.char), 0xe0fff, "'\\u{e0fff}'" },
        .{ .bool, 1, "true" },
        .{ .bool, 0, "false" },
    }) |case| {
        const of, const bits, const expected = case;
        out.clearRetainingCapacity();
        try write(&out.writer, ts, TestNames{}, try numbers.integerTerm(ts, of, bits));
        try t.expectEqualStrings(expected, out.written());
    }
}

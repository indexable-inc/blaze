//! The text of `type_name`. A program can print and compare it, so it is rustc's text, letter by letter.
const std = @import("std");
const ty = @import("../types/ty.zig");
const fold = @import("../types/fold.zig");
const Def = @import("../ids.zig").Def;
const T = ty.Term;
const mem = std.mem;
const Args = []const ty.Arg;
const Writer = std.Io.Writer;

pub fn of(queue: anytype, t: T) anyerror![]const u8 {
    var text: Writer.Allocating = .init(queue.scratch);
    var p: Printer(@TypeOf(queue)) = .{ .queue = queue, .ts = queue.ts, .w = &text.writer };
    p.term(t) catch |err| return if (err == error.WriteFailed) error.OutOfMemory else err;
    return text.written();
}

pub fn Printer(comptime Queue: type) type {
    return struct {
        queue: Queue,
        ts: ty.Types,
        w: *Writer,
        omit_arguments: bool = false,

        const Self = @This();

        /// The definition around `d`. A block that has items is none: what it holds is inside the body, closure or
        /// constant around it.
        fn parent(p: *Self, d: Def) ?Def {
            const q = p.queue.q;
            q.read(d, .shell);
            var at = q.parent(d) orelse return null;
            while (q.kind(at) == .module and q.name(at) == .empty) {
                q.read(at, .shell);
                at = switch (q.column(at, .const_context)) {
                    .block => |body| body,
                    else => q.parent(at) orelse return at,
                };
            }
            return at;
        }

        /// Whether the body of `d` is a future's: that of an `async fn` or an async closure. An `async` block is one
        /// itself.
        fn deferred(p: *Self, d: Def) bool {
            const q = p.queue.q;
            return switch (q.kind(d)) {
                .fn_, .assoc_fn => @import("../items/lower.zig").shows(q, d),
                .closure => switch (q.node(d)) {
                    .expr_closure => |x| x.flags.is_async,
                    else => false,
                },
                else => false,
            };
        }

        /// `args` are those of `d`, or none for an item around the one that has them.
        pub fn path(p: *Self, d: Def, args: Args) anyerror!void {
            const q = p.queue.q;
            q.read(d, .shell);
            if (q.kind(d) == .impl) return p.impl(d, args);
            const up = p.parent(d) orelse return p.w.writeAll(q.text(q.name(d)));
            if (p.omit_arguments) return p.simple(d, up, &.{});
            const g = try q.generics(d);
            if (try p.own(g, args)) |shown| {
                try p.simple(d, up, args[0..g.start]);
                return p.generics(shown);
            }
            return p.simple(d, up, args[0..@min(g.start, args.len)]);
        }

        fn simple(p: *Self, d: Def, up: Def, args: Args) anyerror!void {
            const q = p.queue.q;
            if (q.kind(up) == .trait and args.len != 0) {
                try p.qualified(args[0].term(), up, args);
            } else {
                try p.path(up, args);
            }
            // What stands in the body stands in the future.
            const inside = switch (q.kind(d)) {
                .opaque_type, .param_impl, .param_type, .param_const, .param_lifetime => false,
                else => p.deferred(up),
            };
            if (inside) try p.w.writeAll("::{{closure}}");
            try p.w.writeAll("::");
            try p.w.writeAll(switch (q.kind(d)) {
                // The future that `call_once` of an async closure makes has the place of the closure.
                .closure => if (inside and std.meta.eql(q.column(d, .place), q.column(up, .place)))
                    "{{call_once}}"
                else
                    "{{closure}}",
                .anon_const => "{{constant}}",
                .constructor => "{{constructor}}",
                .foreign_mod => "{{extern}}",
                .opaque_type, .param_impl => "{{opaque}}",
                .use => "{{use}}",
                .global_asm => "{{global_asm}}",
                .impl => unreachable,
                .module,
                .struct_,
                .union_,
                .enum_,
                .variant,
                .trait,
                .trait_alias,
                .type_alias,
                .foreign_type,
                .fn_,
                .const_,
                .static,
                .assoc_type,
                .assoc_fn,
                .assoc_const,
                .field,
                .param_type,
                .param_const,
                .param_lifetime,
                .extern_crate,
                .macro,
                => q.text(q.name(d)),
            });
        }

        /// The arguments that `d` declares itself, without `Self` and without the last ones that say what the default
        /// says.
        fn own(p: *Self, g: anytype, args: Args) !?Args {
            if (g.own.len == 0 or args.len < g.count()) return null;
            const first: usize = @intFromBool(g.has_self and g.parent == null);
            var end = g.own.len;
            while (end > first) : (end -= 1) {
                const default = g.own[end - 1].default orelse break;
                const said = try fold.subst(p.ts, default.term(), try p.ts.list(args[0 .. g.start + end - 1]));
                if (try fold.forCode(p.ts, said) != try fold.forCode(p.ts, args[g.start + end - 1].term())) break;
            }
            return if (end == first) null else args[g.start + first .. g.start + end];
        }

        fn generics(p: *Self, args: Args) anyerror!void {
            try p.w.writeByte('<');
            try p.list(args);
            try p.w.writeByte('>');
        }

        fn list(p: *Self, args: Args) anyerror!void {
            for (args, 0..) |arg, i| {
                if (i != 0) try p.w.writeAll(", ");
                try p.term(arg.term());
            }
        }

        fn qualified(p: *Self, self: T, trait: ?Def, args: Args) anyerror!void {
            if (trait == null) switch (p.ts.tag(self)) {
                .adt, .foreign, .prim => if (self != T.never) return p.term(self),
                else => {},
            };
            try p.w.writeByte('<');
            try p.term(self);
            if (trait) |tr| {
                try p.w.writeAll(" as ");
                try p.path(tr, args);
            }
            try p.w.writeByte('>');
        }

        fn impl(p: *Self, d: Def, args: Args) anyerror!void {
            const q = p.queue.q;
            const said = try q.impl(d);
            var self = said.self;
            var given: ty.List = if (said.trait) |tr| tr.args else T.no_args;
            if (args.len >= (try q.generics(d)).count() and args.len != 0) {
                const with = try p.ts.list(args);
                self = try p.queue.normalized(self, with);
                given = try p.queue.normalized(given, with);
            }
            const trait: ?Def = if (said.trait) |tr| tr.def else null;
            const home = p.parent(d) orelse return error.ImplWithoutParent;
            const near = blk: {
                if (try p.characteristic(self)) |named| if (p.parent(named) == home) break :blk true;
                if (trait) |tr| if (p.parent(tr) == home) break :blk true;
                break :blk false;
            };
            if (near) return p.qualified(self, trait, p.ts.items(given));
            try p.path(home, &.{});
            try p.w.writeAll("::<impl ");
            if (trait) |tr| {
                try p.path(tr, p.ts.items(given));
                try p.w.writeAll(" for ");
            }
            try p.term(self);
            try p.w.writeByte('>');
        }

        /// The definition whose module can hold the impls for `t`.
        fn characteristic(p: *Self, t: T) !?Def {
            return switch (p.ts.get(t)) {
                inline .adt, .fn_def, .closure, .coroutine, .coroutine_closure, .foreign => |x| x.def,
                .dynamic => |x| for (p.ts.items(x.preds)) |pred| {
                    if (p.ts.tag(pred.term()) == .exists_trait) break p.ts.get(pred.term()).exists_trait.trait;
                } else null,
                inline .array, .slice => |x| p.characteristic(x.elem),
                inline .ref, .ptr, .pattern => |x| p.characteristic(x.ty),
                .tuple => |x| for (p.ts.items(x.elems)) |e| {
                    if (try p.characteristic(e.term())) |d| break d;
                } else null,
                else => null,
            };
        }

        fn term(p: *Self, t: T) anyerror!void {
            const w = p.w;
            const q = p.queue.q;
            switch (p.ts.get(t)) {
                .prim => |x| try w.writeAll(if (x == .never) "!" else @tagName(x)),
                .arbitrary_int => |x| try w.print("{c}{d}", .{
                    @as(u8, if (x.value.signed) 'i' else 'u'),
                    x.value.bits,
                }),
                inline .adt, .fn_def, .closure, .coroutine_closure, .alias => |x| try p.path(x.def, p.ts.items(x.args)),
                .coroutine => |x| {
                    try p.path(x.def, p.ts.items(x.args));
                    if (p.deferred(x.def)) try w.writeAll("::{{closure}}");
                },
                .foreign => |x| try p.path(x.def, &.{}),
                .ref => |x| {
                    try w.writeByte('&');
                    if (p.ts.tag(x.region) == .re_bound) try w.writeAll("'_ ");
                    if (x.mutability == .mut) try w.writeAll("mut ");
                    try p.term(x.ty);
                },
                .ptr => |x| {
                    try w.writeAll(if (x.mutability == .mut) "*mut " else "*const ");
                    try p.term(x.ty);
                },
                .slice => |x| {
                    try w.writeByte('[');
                    try p.term(x.elem);
                    try w.writeByte(']');
                },
                .array => |x| {
                    try w.writeByte('[');
                    try p.term(x.elem);
                    try w.writeAll("; ");
                    try p.term(x.len);
                    try w.writeByte(']');
                },
                .tuple => |x| {
                    if (x.names != .empty) {
                        var names = mem.splitScalar(u8, q.text(x.names)[1..], ',');
                        try w.writeByte('{');
                        for (p.ts.items(x.elems), 0..) |elem, i| {
                            if (i != 0) try w.writeAll(", ");
                            try w.print("{s}: ", .{names.next().?});
                            try p.term(elem.term());
                        }
                        return w.writeByte('}');
                    }
                    try w.writeByte('(');
                    try p.list(p.ts.items(x.elems));
                    try w.writeAll(if (p.ts.items(x.elems).len == 1) ",)" else ")");
                },
                .fn_ptr => |x| {
                    const sig = p.ts.get(x.sig).sig;
                    if (sig.flags.is_unsafe) try w.writeAll("unsafe ");
                    const abi = q.text(sig.abi);
                    if (abi.len != 0 and !mem.eql(u8, abi, "Rust")) try w.print("extern \"{s}\" ", .{abi});
                    try w.writeAll("fn");
                    const tys = p.ts.items(sig.tys);
                    try p.call(tys[0 .. tys.len - 1], sig.flags.variadic, tys[tys.len - 1].term());
                },
                .dynamic => |x| {
                    const bound = p.ts.tag(x.region) == .re_bound;
                    if (bound) try w.writeByte('(');
                    try w.writeAll("dyn ");
                    try p.object(p.ts.items(x.preds));
                    if (bound) try w.writeAll(" + '_)");
                },
                .param => try w.writeByte('_'),
                .re_static, .re_erased, .re_param, .re_bound => try w.writeAll("'_"),
                .ct_param => |x| try w.writeAll(q.text(x.name)),
                .ct_int => |x| try p.number(
                    x.ty,
                    @as(u128, @as(u64, x.w3) << 32 | x.w2) << 64 | (@as(u64, x.w1) << 32 | x.w0),
                ),
                .ct_tree => |x| try p.tree(x.ty, p.ts.items(x.fields)),
                .ct_str => |x| try p.quoted(q.text(x.text)),
                // rustc shows the text of the expression.
                .ct_unevaluated => return error.GapTypeNameConstant,
                .pattern => return error.GapTypeNamePattern,
                .infer, .placeholder, .err, .re_infer, .re_placeholder, .ct_infer => return error.GapOpenInstance,
                .list,
                .sig,
                .is_trait,
                .is_projection,
                .outlives_region,
                .outlives_ty,
                .const_has_type,
                .each_field,
                .const_holds,
                .exists_trait,
                .exists_projection,
                .exists_auto,
                => return error.NotAType,
            }
        }

        fn call(p: *Self, inputs: Args, variadic: bool, output: T) anyerror!void {
            try p.w.writeByte('(');
            try p.list(inputs);
            if (variadic) try p.w.writeAll(if (inputs.len == 0) "..." else ", ...");
            try p.w.writeByte(')');
            if (output == T.unit) return;
            try p.w.writeAll(" -> ");
            try p.term(output);
        }

        const Named = struct {
            name: []const u8,
            term: T,

            fn less(_: void, x: Named, y: Named) bool {
                return mem.order(u8, x.name, y.name) == .lt;
            }
        };

        fn object(p: *Self, preds: Args) anyerror!void {
            const q = p.queue.q;
            const a = p.queue.scratch;
            var first = true;
            var items: std.ArrayList(Named) = .empty;
            var autos: std.ArrayList(Named) = .empty;
            var principal: ?@FieldType(ty.Kind, "exists_trait") = null;
            for (preds) |pred| switch (p.ts.get(pred.term())) {
                .exists_trait => |x| principal = x,
                .exists_projection => |x| {
                    q.read(x.def, .shell);
                    try items.append(a, .{ .name = q.text(q.name(x.def)), .term = pred.term() });
                },
                .exists_auto => |x| {
                    var text: Writer.Allocating = .init(a);
                    var inner: Self = .{ .queue = p.queue, .ts = p.ts, .w = &text.writer };
                    try inner.path(x.trait, &.{});
                    try autos.append(a, .{ .name = text.written(), .term = pred.term() });
                },
                else => return error.InvalidExistential,
            };
            if (principal) |x| {
                first = false;
                const args = p.ts.items(x.args);
                const sugar = switch (q.langOf(x.trait) orelse .sized) {
                    .@"fn", .fn_mut, .fn_once => args.len == 1 and
                        p.ts.tag(args[0].term()) == .tuple and
                        items.items.len == 1,
                    else => false,
                };
                if (sugar) {
                    try p.path(x.trait, &.{});
                    try p.call(
                        p.ts.items(p.ts.get(args[0].term()).tuple.elems),
                        false,
                        p.ts.get(items.items[0].term).exists_projection.term.term(),
                    );
                } else {
                    // `Self` is no argument that a default could name.
                    const all = try a.alloc(ty.Arg, args.len + 1);
                    all[0] = .of(.ty, .unit);
                    @memcpy(all[1..], args);
                    const shown = try p.own(try q.generics(x.trait), all) orelse &.{};
                    const implied = if (items.items.len == 0) &.{} else try p.supers(x.trait, all);
                    mem.sort(Named, items.items, {}, Named.less);
                    try p.path(x.trait, &.{});
                    var open = false;
                    for (shown) |arg| {
                        try p.w.writeAll(if (open) ", " else "<");
                        open = true;
                        try p.term(arg.term());
                    }
                    for (items.items) |item| {
                        const said = p.ts.get(item.term).exists_projection;
                        const text = try of(p.queue, said.term.term());
                        for (implied) |i| {
                            if (i.def == said.def and mem.eql(u8, i.text, text)) break;
                        } else {
                            try p.w.print("{s}{s} = ", .{ if (open) ", " else "<", item.name });
                            try p.term(said.term.term());
                            open = true;
                        }
                    }
                    if (open) try p.w.writeByte('>');
                }
            }
            mem.sort(Named, autos.items, {}, Named.less);
            for (autos.items) |auto| {
                if (!first) try p.w.writeAll(" + ");
                first = false;
                try p.w.writeAll(auto.name);
            }
        }

        const Implied = struct { def: Def, text: []const u8 };

        /// What the supertraits of `trait` say of their items, which the text of an object leaves out.
        fn supers(p: *Self, trait: Def, args: Args) anyerror![]const Implied {
            const a = p.queue.scratch;
            var out: std.ArrayList(Implied) = .empty;
            var above: std.array_hash_map.Auto(struct { Def, ty.List }, void) = .empty;
            try above.put(a, .{ trait, try p.ts.list(args) }, {});
            var i: usize = 0;
            while (i < above.count()) : (i += 1) {
                // Checking the object's type has refused supertraits without end.
                const tr, const with = above.keys()[i];
                for (try p.queue.q.superPredicates(tr)) |pred| switch (p.ts.get(try fold.subst(p.ts, pred, with))) {
                    .is_trait => |x| if (p.ts.items(x.args)[0].term() == T.unit)
                        try above.put(a, .{ x.trait, x.args }, {}),
                    .is_projection => |x| try out.append(a, .{ .def = x.def, .text = try of(p.queue, x.term.term()) }),
                    else => {},
                };
            }
            return out.items;
        }

        fn number(p: *Self, t: T, bits: u128) anyerror!void {
            const w = p.w;
            if (t == T.bool) return w.writeAll(if (bits != 0) "true" else "false");
            if (t == T.prim(.char)) {
                try w.writeByte('\'');
                try p.escaped(@intCast(bits), '\'');
                return w.writeByte('\'');
            }
            const int = try @import("bits.zig").int(p.ts, t);
            const unused: u7 = @intCast(128 - @as(u8, int.bits));
            const top = @as(u128, std.math.maxInt(u128)) >> unused;
            if (int.signed) {
                const x = @as(i128, @bitCast(bits << unused)) >> unused;
                const most: i128 = @intCast(top >> 1);
                if (x == most or x == -most - 1) {
                    try p.term(t);
                    return w.writeAll(if (x == most) "::MAX" else "::MIN");
                }
                return w.print("{d}", .{x});
            }
            if (bits == top) {
                try p.term(t);
                return w.writeAll("::MAX");
            }
            return w.print("{d}", .{bits});
        }

        fn quoted(p: *Self, text: []const u8) anyerror!void {
            try p.w.writeByte('"');
            for (text) |c| try p.escaped(c, '"');
            try p.w.writeByte('"');
        }

        /// As `escape_debug` does, for ASCII.
        fn escaped(p: *Self, c: u32, quote: u8) anyerror!void {
            const w = p.w;
            // Which others can be printed is a table of Unicode's.
            if (c >= 0x80) return error.GapTypeNameConstant;
            const byte: u8 = @intCast(c);
            switch (byte) {
                0 => try w.writeAll("\\0"),
                '\t' => try w.writeAll("\\t"),
                '\r' => try w.writeAll("\\r"),
                '\n' => try w.writeAll("\\n"),
                '\\' => try w.writeAll("\\\\"),
                else => if (byte == quote)
                    try w.print("\\{c}", .{byte})
                else if (std.ascii.isPrint(byte))
                    try w.writeByte(byte)
                else
                    try w.print("\\u{{{x}}}", .{byte}),
            }
        }

        fn bytes(p: *Self, fields: Args) anyerror!void {
            const w = p.w;
            try w.writeAll("b\"");
            for (fields) |field| {
                const byte: u8 = @intCast(p.ts.get(field.term()).ct_int.w0);
                switch (byte) {
                    '\t' => try w.writeAll("\\t"),
                    '\r' => try w.writeAll("\\r"),
                    '\n' => try w.writeAll("\\n"),
                    '\\', '"', '\'' => try w.print("\\{c}", .{byte}),
                    else => if (std.ascii.isPrint(byte)) try w.writeByte(byte) else try w.print("\\x{x:0>2}", .{byte}),
                }
            }
            try w.writeByte('"');
        }

        fn tree(p: *Self, t: T, fields: Args) anyerror!void {
            const w = p.w;
            const q = p.queue.q;
            switch (p.ts.get(t)) {
                .ref => |x| {
                    const inner = p.ts.get(fields[0].term());
                    if (x.ty == T.prim(.str)) {
                        const said = p.ts.items(inner.ct_tree.fields);
                        const text = try p.queue.scratch.alloc(u8, said.len);
                        for (text, said) |*to, byte| to.* = @intCast(p.ts.get(byte.term()).ct_int.w0);
                        return p.quoted(text);
                    }
                    const slice = p.ts.get(x.ty);
                    if (slice == .slice and slice.slice.elem == T.prim(.u8)) {
                        return p.bytes(p.ts.items(inner.ct_tree.fields));
                    }
                    try w.writeByte('&');
                    try p.term(fields[0].term());
                },
                .slice => {
                    try w.writeByte('[');
                    try p.list(fields);
                    try w.writeByte(']');
                },
                .array => |x| {
                    if (x.elem == T.prim(.u8)) {
                        try w.writeByte('*');
                        return p.bytes(fields);
                    }
                    try w.writeByte('[');
                    try p.list(fields);
                    try w.writeByte(']');
                },
                .tuple => {
                    try w.writeByte('(');
                    try p.list(fields);
                    try w.writeAll(if (fields.len == 1) ",)" else ")");
                },
                .adt => |x| {
                    const adt = try q.adt(x.def);
                    const choice = q.kind(x.def) == .enum_;
                    const variant = adt.variants[if (choice) p.ts.get(fields[0].term()).ct_int.w0 else 0];
                    const parts = fields[@intFromBool(choice)..];
                    try p.path(if (choice) variant.def else x.def, p.ts.items(x.args));
                    switch (variant.shape) {
                        .unit => {},
                        .tuple => {
                            try w.writeByte('(');
                            try p.list(parts);
                            try w.writeByte(')');
                        },
                        .record => {
                            try w.writeAll(" { ");
                            for (variant.fields, parts, 0..) |field, part, i| {
                                if (i != 0) try w.writeAll(", ");
                                q.read(field, .shell);
                                try w.print("{s}: ", .{q.text(q.name(field))});
                                try p.term(part.term());
                            }
                            try w.writeAll(" }");
                        },
                    }
                },
                else => return error.GapTypeNameConstant,
            }
        }
    };
}

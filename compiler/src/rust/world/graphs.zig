//! The checked bodies of one crate as records: `flow/graph.zig` in JSON, with types written out and items named as in `id.zig`.
//! One object a line: a function or constant with its graph, or why it has none, each struct, enum or union that a line
//! before it names, and each impl that has an item which one names. Overflow is always checked. The reader is `foundation/meaning/translate.zig`
//! in ix.
//!
//! What a graph has that no line says: where it came from, regions, what unwinds, and what only the borrow check reads.
const std = @import("std");
const ids = @import("../ids.zig");
const id = @import("id.zig");
const ty = @import("../types/ty.zig");
const types = @import("../types/mod.zig");
const g = @import("../flow/graph.zig");
const flows = @import("../flow/mod.zig");
const stored = @import("../body/mod.zig").stored;
const check = @import("../check.zig");
const mono = @import("../mono/mod.zig");
const bitsOf = @import("../mono/effects/certain.zig").bitsOf;
const Crate = @import("../names/crate.zig").Crate;
const Database = @import("../session.zig").Database;
const Map = @import("../map.zig").Map;
const Def = ids.Def;
const Instance = types.select.Instance;
const AutoArrayHashMapUnmanaged = std.AutoArrayHashMapUnmanaged;

const args_key = ",\"args\":";
const Destructor = struct { method: Def, body: Def };
const Writer = std.Io.Writer;
const A = std.mem.Allocator;
const S = []const u8;

pub const Graphs = struct {
    a: A,
    c: *const Crate,
    q: *Database.Worker,
    ts: ty.Types,
    names: id.Ids,
    /// The line being written. It goes out whole, or its item gets a line that says why it has none.
    to: *Writer,
    /// For the solver.
    cache: flows.Cache = .{},
    /// Structs, enums and unions that a line names, in that order.
    data: AutoArrayHashMapUnmanaged(Def, void) = .empty,
    /// Impls with an item that a line names. An id has the trait as the source writes it, so two of one name look the
    /// same there.
    impls: AutoArrayHashMapUnmanaged(Def, void) = .empty,
    /// Items of other crates that a line names, in that order.
    reached: AutoArrayHashMapUnmanaged(Def, void) = .empty,
    diagnostics: ?*Writer,
    warned: Map(Def, void) = .empty,
    drops: Map(Def, ?Destructor) = .empty,
    // A body is printed once. Replay only its parameter-dependent edges for each caller.
    edges: Map(Def, []const Instance) = .empty,
    calls: std.ArrayList(Instance) = .empty,
    instances: AutoArrayHashMapUnmanaged(Instance, u16) = .empty,

    /// A non-null diagnostics writer enables transitive reachability and receives selection failures.
    pub fn write(a: A, c: *const Crate, db: *Database, diagnostics: ?*Writer, to: *Writer) !void {
        var q = db.worker(a, 0);
        defer stored.release(&q);
        q.current = c.options.id;
        q.buildWholeIndex() catch |err| switch (err) {
            error.OutOfMemory => return err,
            // Each body that needs what is missing says so.
            else => {},
        };
        var made: Writer.Allocating = .init(a);
        var local: ty.Types.Local = undefined;
        try local.init(a);
        var w: Graphs = .{
            .a = a,
            .c = c,
            .q = &q,
            .ts = .{ .global = db.types.global, .local = &local },
            .names = .{ .a = a, .of = c },
            .to = &made.writer,
            .diagnostics = diagnostics,
        };
        var data: usize = 0;
        var impls: usize = 0;
        for (0..c.rows.len) |i| {
            const d = try Def.init(c.options.id, @intCast(i));
            if (!check.hasBody(c, d, c.column(d, .kind))) continue;
            try w.line(&made, to, "body", d, item);
            try w.named(&made, to, &data, &impls);
        }
        var next: usize = 0;
        var visit: usize = 0;
        while (diagnostics != null) {
            while (next < w.reached.count()) : (next += 1) {
                const d = w.reached.keys()[next];
                try w.line(&made, to, "body", d, item);
                try w.named(&made, to, &data, &impls);
            }
            if (visit == w.instances.count()) break;
            const inst = w.instances.keys()[visit];
            const depth = w.instances.values()[visit];
            visit += 1;
            w.enter(c.options.id);
            for (w.edges.get(inst.def) orelse continue) |edge| {
                const args = try types.fold.substErase(w.ts, edge.args, inst.args);
                _ = try w.call(edge.def, args, depth + 1);
            }
        }
    }

    fn enter(w: *Graphs, owner: ids.Crate) void {
        if (w.q.current == owner) return;
        w.q.current = owner;
        // Solver cache keys do not include the crate whose impls are visible.
        w.cache = .{};
    }

    fn reach(w: *Graphs, d: Def) !void {
        if (w.diagnostics == null or d.isMade() or d.owner() == w.c.options.id) return;
        if (check.hasBody(w.c.home(d), d, w.q.kind(d))) try w.reached.put(w.a, d, {});
    }

    /// The types and impls that no line is about yet. Each can name more of both.
    fn named(w: *Graphs, made: *Writer.Allocating, to: *Writer, data: *usize, impls: *usize) !void {
        while (data.* < w.data.count() or impls.* < w.impls.count()) {
            while (data.* < w.data.count()) : (data.* += 1) {
                try w.line(made, to, "data", w.data.keys()[data.*], definition);
            }
            while (impls.* < w.impls.count()) : (impls.* += 1) {
                try w.line(made, to, "impl", w.impls.keys()[impls.*], implementation);
            }
        }
    }

    fn line(w: *Graphs, made: *Writer.Allocating, to: *Writer, what: S, d: Def, comptime tell: anytype) !void {
        w.enter(d.owner());
        made.clearRetainingCapacity();
        tell(w, d) catch |err| {
            if (err == error.OutOfMemory or err == error.WriteFailed) return err;
            made.clearRetainingCapacity();
            try w.to.print("{{\"{s}\":", .{what});
            try w.def(d);
            try w.to.writeAll(",\"why\":");
            try w.string(@errorName(err));
            try w.to.writeAll("}\n");
        };
        try to.writeAll(made.written());
    }

    fn item(w: *Graphs, d: Def) anyerror!void {
        w.calls.clearRetainingCapacity();
        const kind = w.q.kind(d);
        try w.to.writeAll("{\"body\":");
        try w.def(d);
        try w.to.print(",\"kind\":\"{t}\",\"unsafe\":{}", .{ kind, if (kind == .fn_ or kind == .assoc_fn) blk: {
            const sig = try w.q.signature(d);
            break :blk w.ts.get(sig.sig).sig.flags.is_unsafe;
        } else false });
        try w.generics(d);
        var graphs: std.ArrayList(g.Body) = .empty;
        const why: S = if (w.graph(d, &graphs)) |made| switch (made) {
            .body => |b| {
                try w.to.writeAll(",\"graph\":");
                try w.body(&b, true);
                try w.to.writeAll(",\"closures\":[");
                for (graphs.items, 0..) |*child, i| {
                    if (i != 0) try w.to.writeByte(',');
                    try w.to.writeAll("{\"id\":");
                    try w.def(child.owner);
                    try w.to.writeAll(",\"graph\":");
                    try w.body(child, true);
                    try w.to.writeByte('}');
                }
                if (w.calls.items.len != 0) try w.edges.put(w.a, d, try w.calls.toOwnedSlice(w.a));
                return w.to.writeAll("]}\n");
            },
            .fault => |f| @tagName(f.code),
        } else |err| if (err == error.OutOfMemory or err == error.WriteFailed) return err else @errorName(err);
        try w.to.writeAll(",\"why\":");
        try w.string(why);
        try w.to.writeAll("}\n");
    }

    fn graph(w: *Graphs, d: Def, children: *std.ArrayList(g.Body)) !flows.Result {
        const kept = switch ((try stored.checked(w.q, d)).*) {
            .body => |*b| b,
            .faults => return error.IllTyped,
            .refused => |r| return r.err,
        };
        const checked = try kept.take(w.a, w.q.db, .judge);
        const output = try types.fold.erase(w.ts, try flows.stored.declared(w.ts, w.q, d));
        return flows.family(
            w.a,
            w.ts,
            w.q,
            &w.cache,
            &checked.h,
            &checked.t,
            output,
            w.q.db.crates.inReuseKey()[d.crate].options.edition,
            true,
            children,
            .whole,
        );
    }

    fn generics(w: *Graphs, d: Def) !void {
        try w.to.writeAll(",\"generics\":[");
        const all = try w.q.generics(d);
        for (0..all.count()) |i| {
            const p = all.at(@intCast(i));
            if (i != 0) try w.to.writeByte(',');
            try w.to.print("{{\"sort\":\"{s}\",\"name\":", .{if (p.sort == .const_) "const" else @tagName(p.sort)});
            try w.string(w.q.text(p.name));
            try w.to.writeByte('}');
        }
        try w.to.writeByte(']');
    }

    fn definition(w: *Graphs, d: Def) anyerror!void {
        const x = try w.q.adt(d);
        const drop = try w.destructor(d);
        try w.to.writeAll("{\"data\":");
        try w.def(d);
        try w.to.print(",\"kind\":\"{s}\",\"cell\":{},\"drops\":{}", .{ switch (x.kind) {
            .struct_ => "struct",
            .union_ => "union",
            .enum_ => "enum",
        }, x.flags.unsafe_cell, drop != null });
        if (w.diagnostics != null) {
            if (drop) |destructor_fn| {
                try w.to.writeAll(",\"destructor\":");
                try w.def(destructor_fn.body);
            }
        }
        try w.generics(d);
        try w.to.writeAll(",\"variants\":[");
        var next: ?i128 = 0;
        for (x.variants, 0..) |v, i| {
            if (i != 0) try w.to.writeByte(',');
            try w.to.writeAll("{\"name\":");
            try w.string(w.q.text(w.q.name(v.def)));
            if (v.discriminant == .explicit) next = try w.integer(v.discriminant.explicit, .no_args);
            // A string, for no reader of JSON has to hold more than 53 bits.
            if (next) |n| try w.to.print(",\"value\":\"{d}\"", .{n});
            if (next) |n| next = std.math.add(i128, n, 1) catch null;
            try w.to.writeAll(",\"fields\":[");
            for (v.fields, 0..) |f, k| {
                if (k != 0) try w.to.writeByte(',');
                try w.to.writeAll("{\"name\":");
                try w.string(w.q.text(w.q.name(f)));
                try w.to.writeAll(",\"ty\":");
                try w.term(try types.fold.erase(w.ts, try w.q.typeOf(f)));
                try w.to.writeByte('}');
            }
            try w.to.writeAll("]}");
        }
        try w.to.writeAll("]}\n");
    }

    fn implementation(w: *Graphs, d: Def) anyerror!void {
        const x = try w.q.impl(d);
        try w.to.writeAll("{\"impl\":");
        try w.def(d);
        try w.to.writeAll(",\"trait\":");
        if (x.trait) |tr| {
            try w.def(tr.def);
            try w.to.writeAll(args_key);
            try w.list(tr.args);
        } else try w.to.writeAll("null");
        try w.to.writeAll(",\"for\":");
        try w.term(try types.fold.erase(w.ts, x.self));
        try w.generics(d);
        try w.to.writeAll("}\n");
    }

    /// The implicit call in drop glue has no fn_def in the graph.
    fn destructor(w: *Graphs, d: Def) !?Destructor {
        if (w.drops.get(d)) |known| return known;
        const tr = w.q.lang(.drop) orelse return null;
        var it = w.q.implsOf(d.owner(), tr, .{ .def = d });
        const method: ?Destructor = while (it.next()) |impl| {
            const x = try w.q.impl(impl);
            const self = w.ts.get(x.self);
            if (self != .adt or self.adt.def != d or x.trait.?.polarity == .negative) continue;
            const member = try @import("../mono/glue.zig").dropMethod(w.ts, w.q, tr);
            for (x.items) |item_def| if (w.q.kind(item_def) == .assoc_fn) try w.reach(item_def);
            break .{ .method = member, .body = x.provides(w.q, member) orelse member };
        } else null;
        try w.drops.put(w.a, d, method);
        return method;
    }

    /// The value of a constant without parameters.
    fn integer(w: *Graphs, d: Def, args: ty.List) !?i128 {
        const f = w.ts.flags(args);
        if (f.has_param or f.has_infer) return null;
        switch (try mono.above.constant(w.q, d, args)) {
            .value => |t| if (w.ts.tag(t) == .ct_int) return signed(w.ts, w.ts.get(t).ct_int) catch null,
            .open, .cycle, .fault => {},
        }
        return null;
    }

    /// A promoted constant holds the list that it is in, to name its neighbours. So the list stands once, `outer`.
    fn body(w: *Graphs, b: *const g.Body, outer: bool) anyerror!void {
        const v: View = .{ .w = w, .b = b };
        try w.to.print("{{\"args\":{d},\"spread\":{},\"locals\":[", .{ b.args, b.spread });
        for (b.locals, 0..) |l, i| {
            if (i != 0) try w.to.writeByte(',');
            try w.to.writeAll("{\"ty\":");
            try w.term(l.ty);
            if (l.name != .empty) {
                try w.to.writeAll(",\"name\":");
                try w.string(w.q.text(l.name));
            }
            try w.to.writeByte('}');
        }
        try w.to.writeAll("],\"blocks\":[");
        for (b.blocks, 0..) |x, i| {
            if (i != 0) try w.to.writeByte(',');
            try w.to.writeAll("{\"statements\":[");
            for (b.statements[x.statements.start..][0..x.statements.len], 0..) |st, k| {
                if (k != 0) try w.to.writeByte(',');
                try v.value(st);
            }
            try w.to.writeAll("],\"end\":");
            try v.value(x.terminator);
            try w.to.print(",\"cleanup\":{}}}", .{x.cleanup});
        }
        try w.to.writeAll("],\"promoted\":[");
        const listed = if (outer) b.promoted else &.{};
        for (listed, 0..) |p, i| {
            if (i != 0) try w.to.writeByte(',');
            try w.body(p, false);
        }
        try w.to.writeAll("]}");
    }

    /// A closure is counted among those of the item around it.
    fn def(w: *Graphs, d: Def) !void {
        if (d.isMade()) return w.string("made");
        const c = w.c.home(d);
        var above = d;
        while (above != Def.none) : (above = c.column(above, .parent)) {
            if (c.column(above, .kind) == .impl) try w.impls.put(w.a, above, {});
        }
        const home = id.itemOf(c, d);
        try w.reach(d);
        if (d != home) try w.reach(home);
        const base = try w.names.get(home);
        if (d == home) return w.string(base);
        var out: Writer.Allocating = .init(w.a);
        try out.writer.writeAll(base);
        var chain: [64]Def = undefined;
        var n: usize = 0;
        var at = d;
        while (at != home) : (at = c.column(at, .parent)) {
            if (n == chain.len) return error.GapNesting;
            chain[n] = at;
            n += 1;
        }
        while (n > 0) {
            n -= 1;
            const x = chain[n];
            const name = c.text(c.column(x, .name));
            if (name.len != 0) try out.writer.print("::{s}", .{name}) else {
                const near = c.children(c.column(x, .parent));
                try out.writer.print("::{{{t}#{d}}}", .{
                    c.column(x, .kind),
                    std.mem.indexOfScalar(Def, near, x) orelse near.len,
                });
            }
        }
        try w.string(out.written());
    }

    fn string(w: *Graphs, s: S) !void {
        try std.json.Stringify.encodeJsonString(s, .{}, w.to);
    }

    fn list(w: *Graphs, l: ty.List) anyerror!void {
        try w.to.writeByte('[');
        for (w.ts.items(l), 0..) |x, i| {
            if (i != 0) try w.to.writeByte(',');
            if (x.sort == .region) try w.to.writeAll("\"region\"") else try w.term(x.term());
        }
        try w.to.writeByte(']');
    }

    fn term(w: *Graphs, t: ty.Term) anyerror!void {
        const to = w.to;
        switch (w.ts.get(t)) {
            .prim => |p| try to.print("\"{t}\"", .{p}),
            .adt => |x| {
                try w.data.put(w.a, x.def, {});
                if (w.diagnostics != null and x.args != ty.Term.no_args) {
                    if (try w.destructor(x.def)) |drop| _ = try w.call(drop.method, try w.ts.list(&.{.of(.ty, t)}), 0);
                }
                try to.writeAll("{\"adt\":");
                try w.def(x.def);
                try to.writeAll(args_key);
                try w.list(x.args);
                try to.writeByte('}');
            },
            .ref => |x| {
                try to.print("{{\"ref\":\"{t}\",\"ty\":", .{x.mutability});
                try w.term(x.ty);
                try to.writeByte('}');
            },
            .ptr => |x| {
                try to.print("{{\"ptr\":\"{t}\",\"ty\":", .{x.mutability});
                try w.term(x.ty);
                try to.writeByte('}');
            },
            .slice => |x| {
                try to.writeAll("{\"slice\":");
                try w.term(x.elem);
                try to.writeByte('}');
            },
            .array => |x| {
                try to.writeAll("{\"array\":");
                try w.term(x.elem);
                try to.writeAll(",\"len\":");
                try w.term(x.len);
                try to.writeByte('}');
            },
            .tuple => |x| {
                try to.writeAll("{\"tuple\":");
                try w.list(x.elems);
                if (x.names != .empty) {
                    try to.writeAll(",\"names\":[");
                    var labels = std.mem.splitScalar(u8, w.q.text(x.names)[1..], ',');
                    for (w.ts.items(x.elems), 0..) |_, i| {
                        if (i != 0) try to.writeByte(',');
                        try w.string(labels.next().?);
                    }
                    try to.writeByte(']');
                }
                try to.writeByte('}');
            },
            .fn_def => |x| {
                try to.writeAll("{\"fn\":");
                try w.def(x.def);
                try to.writeAll(args_key);
                try w.list(x.args);
                try w.selection(x.def, x.args);
                try to.writeByte('}');
            },
            .closure => |x| {
                try to.writeAll("{\"closure\":");
                try w.def(x.def);
                try to.writeAll(args_key);
                try w.list(x.args);
                try to.writeByte('}');
            },
            .alias => |x| {
                try to.print("{{\"alias\":\"{t}\",\"of\":", .{x.kind});
                try w.def(x.def);
                try to.writeAll(args_key);
                try w.list(x.args);
                try to.writeByte('}');
            },
            .param => |x| try to.print("{{\"param\":{d}}}", .{x.index}),
            .ct_param => |x| try to.print("{{\"param\":{d}}}", .{x.index}),
            .ct_int => |x| {
                if (signed(w.ts, x)) |n| {
                    try to.print("{{\"int\":\"{d}\",\"ty\":", .{n});
                } else |_| {
                    try to.print("{{\"int\":\"{d}\",\"ty\":", .{bitsOf(x)});
                }
                try w.term(x.ty);
                try to.writeByte('}');
            },
            .ct_unevaluated => |x| {
                try w.reach(x.def);
                if (try w.integer(x.def, x.args)) |n| try to.print("{{\"int\":\"{d}\",\"ty\":\"usize\"}}", .{n}) else {
                    try to.writeAll("{\"item\":");
                    try w.def(x.def);
                    try to.writeAll(args_key);
                    try w.list(x.args);
                    if (w.diagnostics != null) try w.selection(x.def, x.args);
                    try to.writeByte('}');
                }
            },
            inline else => |_, tag| try to.writeAll("{\"other\":\"" ++ @tagName(tag) ++ "\"}"),
        }
    }

    fn selection(w: *Graphs, d: Def, args: ty.List) anyerror!void {
        if (try w.call(d, args, 0)) |i| {
            try w.to.writeAll(",\"runs\":");
            try w.def(i.def);
            try w.to.writeAll(",\"with\":");
            try w.list(i.args);
        } else if (w.diagnostics != null and !d.isMade()) {
            if (w.q.parent(d)) |parent| {
                if (w.q.kind(parent) == .trait) {
                    try w.to.writeAll(",\"unresolved\":true");
                    return;
                }
            }
            if (w.q.kind(d) != .closure and !check.hasBody(w.c.home(d), d, w.q.kind(d)))
                try w.to.writeAll(",\"declaration\":true");
        }
    }

    fn call(w: *Graphs, d: Def, args: ty.List, depth: u16) !?Instance {
        if (d.isMade()) return null;
        if (w.ts.flags(args).has_param) {
            if (w.diagnostics != null and depth == 0) try w.calls.append(w.a, .{ .def = d, .args = args });
            return null;
        }
        const selected = w.chosen(d, args) catch |err| {
            if (err == error.OutOfMemory) return err;
            if (w.diagnostics) |out| {
                if (!(try w.warned.getOrPut(w.a, d)).found_existing)
                    try out.print("world: unresolved instance of {s} ({t})\n", .{ try w.names.get(d), err });
            }
            return null;
        };
        if (w.diagnostics != null) {
            const target = selected orelse Instance{ .def = d, .args = args };
            try w.reach(target.def);
            if (target.args != ty.Term.no_args and !w.instances.contains(target)) {
                // Polymorphic recursion can generate infinitely many distinct arguments.
                if (depth > @import("../recursion.zig").ofCrate(w.c)) return error.GraphInstanceDepth;
                try w.instances.put(w.a, target, depth);
            }
        }
        return selected;
    }

    /// The function that a trait's method is for these arguments.
    fn chosen(w: *Graphs, d: Def, args: ty.List) !?types.select.Instance {
        if (w.q.kind(d) != .assoc_fn and w.q.kind(d) != .assoc_const) return null;
        const parent = w.q.parent(d) orelse return null;
        if (w.q.kind(parent) != .trait) return null;
        var table = types.infer.Table.init(w.a, w.ts, w.q.current);
        defer table.deinit();
        table.erased = true;
        var solver = types.solve.Solver(@TypeOf(w.q)).init(w.q, &table, &w.cache, .no_args);
        // Substitution can expose an associated type such as I::Item.
        var concrete = args;
        if (w.ts.flags(args).has_alias) {
            if ((try solver.normalize(&concrete)).status != .yes) return error.GapInstanceNormalization;
        }
        return try types.select.resolveInstance(&solver, d, concrete);
    }
};

/// Writes the parts of a graph by their declared form: a case without a payload is its name, one with is `{"name":payload}`.
const View = struct {
    w: *Graphs,
    b: *const g.Body,

    fn value(v: View, x: anytype) anyerror!void {
        const X = @TypeOf(x);
        const to = v.w.to;
        switch (X) {
            g.Place => {
                try to.print("{{\"local\":{d},\"path\":", .{@backingInt(x.local)});
                try v.many(v.b.projection(x));
                return to.writeByte('}');
            },
            g.Local, g.Block => return to.print("{d}", .{@backingInt(x)}),
            ty.Term => return v.w.term(x),
            Def => return v.w.def(x),
            g.Constant => return v.constant(x),
            else => {},
        }
        switch (@typeInfo(X)) {
            .bool, .int => try to.print("{}", .{x}),
            .@"enum" => try to.print("\"{t}\"", .{x}),
            .optional => if (x) |y| try v.value(y) else try to.writeAll("null"),
            .@"union" => switch (x) {
                inline else => |payload, tag| if (@TypeOf(payload) == void)
                    try to.writeAll("\"" ++ @tagName(tag) ++ "\"")
                else {
                    try to.writeAll("{\"" ++ @tagName(tag) ++ "\":");
                    try v.value(payload);
                    try to.writeByte('}');
                },
            },
            .@"struct" => {
                try to.writeByte('{');
                var n: usize = 0;
                inline for (comptime std.meta.fieldNames(X)) |name| {
                    const F = @FieldType(X, name);
                    if (F == g.Unwind or F == ?g.Teardown or F == g.WrittenRange or F == g.Region) continue;
                    try to.writeAll(if (n == 0) "\"" ++ name ++ "\":" else ",\"" ++ name ++ "\":");
                    n += 1;
                    const y = @field(x, name);
                    if (F != g.Range) try v.value(y) else if (comptime std.mem.eql(u8, name, "targets")) {
                        try to.writeByte('[');
                        for (v.b.targets[y.start..][0..y.len], 0..) |t, i| {
                            if (i != 0) try to.writeByte(',');
                            // A string, like each number that can be large.
                            try to.print("{{\"value\":\"{d}\",\"block\":{d}}}", .{ t.value, @backingInt(t.block) });
                        }
                        try to.writeByte(']');
                    } else try v.many(v.b.operands[y.start..][0..y.len]);
                }
                try to.writeByte('}');
            },
            else => @compileError("no form for " ++ @typeName(X)),
        }
    }

    fn many(v: View, xs: anytype) anyerror!void {
        try v.w.to.writeByte('[');
        for (xs, 0..) |x, i| {
            if (i != 0) try v.w.to.writeByte(',');
            try v.value(x);
        }
        try v.w.to.writeByte(']');
    }

    fn constant(v: View, k: g.Constant) anyerror!void {
        const w = v.w;
        const to = w.to;
        try to.writeAll("{\"ty\":");
        try w.term(k.ty);
        switch (k.value) {
            .zero_sized => {},
            .term => |t| {
                try to.writeAll(",\"value\":");
                try w.term(t);
            },
            .item => |x| {
                if (x.promoted == null) {
                    if (try w.integer(x.def, x.args)) |n| try to.print(",\"value\":{{\"int\":\"{d}\"}}", .{n});
                }
                try to.writeAll(",\"item\":");
                try w.def(x.def);
                if (x.promoted == null and w.diagnostics != null) {
                    try to.writeAll(args_key);
                    try w.list(x.args);
                    try w.selection(x.def, x.args);
                }
                if (x.promoted) |p| try to.print(",\"promoted\":{d}", .{p});
            },
            .bytes => |x| try to.print(",\"{t}\":\"{x}\"", .{ x.kind, w.q.text(x.text) }),
            .static => |d| {
                try to.writeAll(",\"static\":");
                try w.def(d);
            },
            .assembly => try to.print(",\"other\":\"{t}\"", .{k.value}),
        }
        try to.writeByte('}');
    }
};

/// A constant as a number with its sign.
fn signed(ts: ty.Types, n: anytype) !i128 {
    const value = bitsOf(n);
    const bits: u7 = switch (if (ty.primOf(n.ty)) |p| ty.Ty.prim(ts.fixed(p)) else n.ty) {
        ty.Ty.prim(.i8) => 8,
        ty.Ty.prim(.i16) => 16,
        ty.Ty.prim(.i32) => 32,
        ty.Ty.prim(.i64) => 64,
        ty.Ty.prim(.i128) => return @bitCast(value),
        else => return std.math.cast(i128, value) orelse error.GapWideConstant,
    };
    const shift: u7 = @intCast(@as(u8, 128) - bits);
    return @as(i128, @bitCast(value << shift)) >> shift;
}

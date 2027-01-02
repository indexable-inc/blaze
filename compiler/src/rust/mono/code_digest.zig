//! What a function does, as a number: the `CodeDigest` of `packages/reflect`. See `design/outside.md`.
//!
//! It is the hash of one text. The text starts with the function and then has each function, type and static that the
//! text before it names, in the order in which it does. A function there is its graph with the arguments of the
//! instance, which knows no comment, no file and no name of a local. The text says where in it a function stands, not
//! what it is called, so a group of functions that call each other needs no rule of its own. It is read before
//! `mono` puts anything of the target into it.
//!
//! Only what is reached counts. A pointer calls some function whose address was taken, and an object has a table that
//! was made: the text has all of these too. So such a call is known unless a function can come from elsewhere, and
//! that is refused.
const std = @import("std");
const g = @import("../flow/graph.zig");
const ids = @import("../ids.zig");
const ty = @import("../types/ty.zig");
const types = @import("../types/mod.zig");
const constants = @import("../code/constants.zig");
const callable = @import("callable.zig");
const dispatch = @import("dispatch.zig");
const intrinsics = @import("intrinsics.zig");
const has = @import("../items/data.zig").hasAttribute;
const LangItem = @import("../types/query.zig").LangItem;
const Origin = @import("../body/hir.zig").Origin;
const Queue = @import("mod.zig").Queue;
const Stored = @import("../flow/stored.zig").Stored;
const Site = constants.Site;
const Def = ids.Def;
const T = ty.Term;
const Hash = std.crypto.hash.Blake3;
const assert = std.debug.assert;
const fmt = std.fmt;
const mem = std.mem;
const meta = std.meta;

pub const Digest = [Hash.digest_length]u8;

/// Changes with the text above. The version of the compiler is no part of it: another one that builds the same graph
/// gives the same digest, and one that builds another graph does not.
const domain = "blaze code digest 1";
const max_nodes = 1 << 18;
const max_depth = 128;

const Node = union(enum) {
    /// By the name of the item that runs.
    function: T,
    /// What a struct, enum, union, closure or coroutine holds.
    type: T,
    static: Def,
};
/// The node that names it first, and where.
const Found = struct { by: u32, site: Site };

/// A call that does not say which function it runs.
const Open = struct { by: u32, site: Site, of: enum { pointer, object, compiled } };
/// How a function can come from outside of the text.
const Outside = enum { argument, static, number, foreign, compiled };

pub fn of(queue: *Queue, t: T) anyerror!Digest {
    // The text has names of traits, and a refusal has lines. No record compares either.
    if (queue.q.reads) |r| r.touch(.faulty);
    // It is about the program also when a constant asks.
    const program = queue.program;
    queue.program = null;
    defer queue.program = program;
    const asks = queue.mute();
    defer queue.asks = asks;
    var w: Walk = .{ .queue = queue, .a = queue.scratch, .site = undefined };
    w.hash.update(domain);
    const root = try item(queue.ts, t) orelse {
        queue.out.said.fault = try fmt.allocPrint(
            queue.a,
            "`code_digest` needs a function or a closure, and `{s}` does not say which one runs",
            .{try intrinsics.typeName(queue, t)},
        );
        return error.UnknownCode;
    };
    w.site = dispatch.definitionSite(queue.q, queue.ts.get(root).fn_def.def);
    try w.function(root);
    if (w.nodes.count() == 0) {
        queue.out.said.fault = try fmt.allocPrint(
            queue.a,
            "`code_digest` needs one function, and `{s}` asks an object which one runs",
            .{try intrinsics.typeName(queue, t)},
        );
        return error.UnknownCode;
    }
    // Of the impl, when it was asked for the method of a trait.
    const own = queue.ts.get(w.nodes.keys()[0].function).fn_def.def;
    if (!own.isMade()) w.nodes.values()[0].site = dispatch.definitionSite(queue.q, own);
    var i: u32 = 0;
    while (i < w.nodes.count()) : (i += 1) {
        w.at = i;
        w.site = w.nodes.values()[i].site;
        try w.node(w.nodes.keys()[i]);
    }
    if (w.open) |open| if (w.outside) |outside| return w.unknown(open, outside);
    return w.end();
}

/// The function that a value of type `t` is. Null when the type does not say.
fn item(ts: ty.Types, t: T) !?T {
    return switch (ts.get(t)) {
        .fn_def => t,
        .closure => |c| try ts.make(.{ .fn_def = .{ .def = c.def, .args = c.args } }),
        else => null,
    };
}

/// What runs from here on is the end of a program that failed, and what it prints is not covered.
fn panics(lang: LangItem) bool {
    return lang != .panic_location and (lang == .begin_panic or mem.startsWith(u8, @tagName(lang), "panic"));
}

const Walk = struct {
    queue: *Queue,
    a: mem.Allocator,
    hash: Hash = .init(.{}),
    nodes: std.AutoArrayHashMapUnmanaged(Node, Found) = .empty,
    /// The memory of constants, which holds no cycle, by content.
    memories: std.AutoHashMapUnmanaged(constants.ImageId, Digest) = .empty,
    open: ?Open = null,
    outside: ?Outside = null,
    /// The node that is being written, and the place in it.
    at: u32 = 0,
    site: Site,
    depth: u32 = 0,
    body: *const g.Body = undefined,
    stored: *const Stored = undefined,
    args: T = T.no_args,

    fn end(w: *Walk) Digest {
        var out: Digest = undefined;
        w.hash.final(&out);
        return out;
    }

    fn int(w: *Walk, n: anytype) void {
        var bytes: [16]u8 = undefined;
        mem.writeInt(u128, &bytes, n, .little);
        w.hash.update(&bytes);
    }

    fn text(w: *Walk, bytes: []const u8) void {
        w.int(bytes.len);
        w.hash.update(bytes);
    }

    fn deeper(w: *Walk) !void {
        if (w.depth == max_depth) return error.GapCodeDigestDepth;
        w.depth += 1;
    }

    fn ref(w: *Walk, n: Node) !void {
        const entry = try w.nodes.getOrPut(w.a, n);
        if (!entry.found_existing) {
            if (entry.index == max_nodes) return error.GapCodeDigestSize;
            entry.value_ptr.* = .{ .by = w.at, .site = w.site };
        }
        w.int(entry.index);
    }

    fn node(w: *Walk, n: Node) anyerror!void {
        assert(w.depth == 0);
        w.int(@backingInt(meta.activeTag(n)));
        switch (n) {
            .function => |key| try w.behaviour(key),
            .type => |t| try w.held(t),
            .static => |d| try w.initial(d),
        }
        assert(w.depth == 0);
    }

    // Functions

    /// Names what runs when `key` is called.
    fn function(w: *Walk, key: T) anyerror!void {
        const f = w.queue.ts.get(key).fn_def;
        if (w.runtime(f.def)) return w.ref(.{ .function = key });
        const target = try w.queue.dispatch.resolve(w.queue, key);
        // Which entry of the table it is, not what the trait calls it.
        if (w.queue.dispatch.vtables.methods.get(target)) |m| {
            w.opens(.object);
            w.int(m.index);
            return w.term(m.interface);
        }
        try w.ref(.{ .function = target });
    }

    fn opens(w: *Walk, what: @FieldType(Open, "of")) void {
        if (w.open == null) w.open = .{ .by = w.at, .site = w.site, .of = what };
    }

    fn enters(w: *Walk, how: Outside) void {
        if (w.outside == null) w.outside = how;
    }

    /// What the compiler supplies for the library, such as the allocator. Which one a program has is not what its code
    /// means.
    fn runtime(w: *Walk, d: Def) bool {
        const q = w.queue.q;
        return !d.isMade() and
            q.kind(d) == .fn_ and
            has(q, d, .rustc_std_internal_symbol) and
            q.node(d) == .item_fn and
            q.node(d).item_fn.body == .none;
    }

    fn behaviour(w: *Walk, key: T) anyerror!void {
        const queue = w.queue;
        const q = queue.q;
        const f = queue.ts.get(key).fn_def;
        const Is = enum { panic, runtime, intrinsic, forward, foreign, body };
        if (!f.def.isMade()) {
            if (q.langOf(f.def)) |lang| {
                if (panics(lang)) {
                    w.int(@backingInt(Is.panic));
                    return w.text(@tagName(lang));
                }
            }
            if (w.runtime(f.def)) {
                w.int(@backingInt(Is.runtime));
                return w.text(dispatch.normalize(queue.out.target, try dispatch.linkName(q, f.def)));
            }
            if (try queue.dispatch.rule(queue, .{ .constant = .{ .ty = key, .value = .zero_sized } })) |rule| {
                w.int(@backingInt(Is.intrinsic));
                return w.intrinsic(rule, f.def, f.args);
            }
        }
        if (queue.dispatch.forwards.get(key)) |to| {
            w.int(@backingInt(Is.forward));
            return if (to) |provider| w.function(provider);
        }
        if (queue.madeOf(key) == null) {
            if (q.kind(f.def) != .fn_ and q.kind(f.def) != .assoc_fn) return error.GapCallableShim;
            if (q.node(f.def) != .item_fn) return error.GapBodyOrigin;
            if (q.node(f.def).item_fn.body == .none) {
                w.int(@backingInt(Is.foreign));
                return w.foreign(f.def, f.args);
            }
        }
        w.int(@backingInt(Is.body));
        w.stored = try queue.named(key);
        const body = try w.stored.body(w.a);
        w.body = &body;
        w.args = f.args;
        try w.code();
    }

    /// Of the system it counts by its name: that is what the program asks for, and each machine has its own. Code that
    /// a package brings along in another language would be missing here.
    fn foreign(w: *Walk, d: Def, args: T) !void {
        const q = w.queue.q;
        const name = dispatch.normalize(w.queue.out.target, try dispatch.linkName(q, d));
        const by = w.nodes.values()[w.at].by;
        const caller = w.nodes.keys()[by];
        const known = caller == .function and
            !w.queue.ts.get(caller.function).fn_def.def.isMade() and
            try q.enables(w.queue.ts.get(caller.function).fn_def.def, "staged_api");
        if (!known) {
            const display = mem.cutPrefix(u8, name, "\x01") orelse name;
            return w.refuse(
                by,
                w.site,
                try fmt.allocPrint(w.a, "calls the foreign function `{s}`, whose code is not here", .{display}),
            );
        }
        w.text(name);
        const sig = try w.typeOf((try q.signature(d)).sig, args);
        try w.term(sig);
        const all = w.queue.ts.items(w.queue.ts.get(sig).sig.tys);
        if (try w.gives(all[all.len - 1].term(), .behind)) w.enters(.foreign);
    }

    fn intrinsic(w: *Walk, rule: intrinsics.Rule, d: Def, args: T) !void {
        const queue = w.queue;
        w.text(try dispatch.linkName(queue.q, d));
        try w.term(args);
        const given = queue.ts.items(args);
        switch (rule) {
            // Its arguments, the function for constants, and the one for programs.
            .select_eval => {
                if (given.len < 3) return error.InvalidIntrinsic;
                try w.calls(given[2].term());
            },
            .catch_panic => w.opens(.pointer),
            .transmute => {
                if (given.len != 2) return error.InvalidIntrinsic;
                try w.reinterprets(given[0].term(), given[1].term());
            },
            .code_run => {
                w.opens(.compiled);
                w.enters(.compiled);
            },
            .caller_location => return w.refuse(w.nodes.values()[w.at].by, w.site, "asks for the line that called it"),
            .type_id => w.int(try queue.typeId(given[0].term())),
            .type_name => w.text(try @import("type_name.zig").of(queue, given[0].term())),
            .module_type => w.text(try @import("module.zig").describe(queue, given[0].term(), "the entry")),
            // The digest of a function here is what that function does.
            .code_digest => try w.calls(given[0].term()),
            .code_of => |form| w.text(try @import("quote.zig").of(queue, given[0].term(), form)),
            else => {},
        }
    }

    // Bodies

    fn typeOf(w: *Walk, t: T, args: T) !T {
        return w.queue.unrecorded(t, args);
    }

    fn code(w: *Walk) anyerror!void {
        const b = w.body;
        w.int(b.args);
        w.int(@intFromBool(b.spread));
        w.int(b.locals.len);
        for (b.locals, 0..) |local, i| {
            const t = try w.typeOf(local.ty, w.args);
            try w.term(t);
            if (w.at != 0 or i == 0 or i > b.args) continue;
            if (try w.gives(t, .behind)) w.enters(.argument);
        }
        w.int(b.blocks.len);
        for (b.blocks) |*block| {
            w.site = .{ .crate = b.owner.crate, .origin = block.origin };
            for (b.statements[block.statements.start..][0..block.statements.len]) |*statement| switch (statement.*) {
                .storage_live, .storage_dead, .fake_read, .ascribe, .mention => {},
                .assign, .set_discriminant, .assume, .copy_nonoverlapping => try w.any(statement.*),
            };
            try w.terminator(&block.terminator);
        }
    }

    fn terminator(w: *Walk, t: *const g.Terminator) anyerror!void {
        w.int(@backingInt(meta.activeTag(t.*)));
        switch (t.*) {
            .switch_int => |x| {
                try w.any(x.value);
                try w.any(x.ty);
                const targets = w.body.targets[x.targets.start..][0..x.targets.len];
                w.int(targets.len);
                for (targets) |target| try w.any(target);
                try w.any(x.otherwise);
                try w.any(x.names);
            },
            .drop => |x| {
                try w.any(x.place);
                try w.ends(
                    try w.typeOf(try g.placeType(w.queue.ts, w.body.locals, w.body.projections, x.place), w.args),
                    x.shell,
                );
                try w.any(x.target);
                try w.any(x.unwind);
            },
            .call => |x| {
                try w.callee(x.callee);
                try w.any(x.args);
                try w.any(x.dest);
                try w.any(x.target);
                try w.any(x.unwind);
            },
            .tail_call => |x| {
                try w.callee(x.callee);
                try w.any(x.args);
            },
            .false_edge, .false_unwind, .yield => return error.GraphNotLowered,
            inline .goto,
            .return_,
            .unwind_resume,
            .unwind_terminate,
            .unreachable_,
            .canceled,
            .assert,
            => |x| try w.any(x),
        }
    }

    fn callee(w: *Walk, op: g.Operand) !void {
        try w.any(op);
        if (op == .constant and op.constant.value == .assembly) return;
        try w.calls(try w.typeOf(try g.operandType(w.queue.ts, w.body.locals, w.body.projections, op), w.args));
    }

    fn calls(w: *Walk, t: T) !void {
        if (try item(w.queue.ts, t)) |key| return w.function(key);
        if (w.queue.ts.tag(t) != .fn_ptr) return error.UnknownCallee;
        w.opens(.pointer);
    }

    fn ends(w: *Walk, t: T, shell: bool) !void {
        switch (try w.queue.ending(t, if (shell) .shell else .whole)) {
            .trivial => w.int(0),
            .item => |key| {
                w.int(1);
                try w.function(key);
            },
        }
    }

    const Cast = @FieldType(g.Rvalue, "cast");
    const Asm = @typeInfo(@FieldType(g.Body, "asms")).pointer.child;

    /// Writes all that a part of a graph has. What is left out is a type here, so a new field counts by itself.
    fn any(w: *Walk, v: anytype) anyerror!void {
        const V = @TypeOf(v);
        switch (V) {
            // Only the borrow check reads them.
            Origin, g.Region, g.WrittenRange => return,
            T => return w.term(try w.typeOf(v, w.args)),
            ids.Symbol => return w.text(w.queue.q.text(v)),
            Def => return w.definition(v),
            g.Constant => return w.constant(&v),
            g.Aggregate => return w.aggregate(v),
            Cast => return w.cast(v),
            g.Place => {
                w.int(@backingInt(v.local));
                w.int(v.path.len);
                for (w.body.projection(v)) |step| try w.any(step);
                return;
            },
            // The others, of steps, targets and statements, are read where they are.
            g.Range => {
                w.int(v.len);
                for (w.body.operands[v.start..][0..v.len]) |op| try w.any(op);
                return;
            },
            // The drops are written out, so nothing is left that a move does and a copy does not.
            g.Operand => {
                w.int(@intFromBool(v == .constant));
                return switch (v) {
                    .copy, .move => |place| w.any(place),
                    .constant => |k| w.constant(&k),
                };
            },
            // Whether a panic goes on or stops is a choice of the build.
            g.Unwind => return w.any(@as(?g.Block, if (v == .cleanup) v.cleanup else null)),
            else => {},
        }
        switch (@typeInfo(V)) {
            .pointer => |info| {
                comptime assert(info.size == .slice);
                w.int(v.len);
                for (v) |x| try w.any(x);
            },
            .optional => {
                w.int(@intFromBool(v != null));
                if (v) |x| try w.any(x);
            },
            .@"union" => {
                w.int(@backingInt(meta.activeTag(v)));
                switch (v) {
                    inline else => |x| try w.any(x),
                }
            },
            .@"struct" => |info| if (info.layout == .@"packed")
                w.int(@as(info.backing_integer.?, @bitCast(v)))
            else inline for (comptime meta.fieldNames(V)) |name|
                try w.any(@field(v, name)),
            .@"enum" => w.int(@backingInt(v)),
            .int => w.int(v),
            .bool => w.int(@intFromBool(v)),
            .void => {},
            else => comptime unreachable,
        }
    }

    fn aggregate(w: *Walk, kind: g.Aggregate) !void {
        const ts = w.queue.ts;
        w.int(@backingInt(meta.activeTag(kind)));
        switch (kind) {
            .tuple => {},
            .array => |t| try w.any(t),
            .raw_ptr => |x| try w.any(x),
            .adt => |x| {
                try w.any(try ts.make(.{ .adt = .{ .def = x.def, .args = x.args } }));
                w.int(x.variant);
                try w.any(x.active_field);
            },
            .closure => |x| try w.any(try ts.make(.{ .closure = .{ .def = x.def, .args = x.args } })),
            .coroutine => |x| try w.any(try ts.make(.{ .coroutine = .{ .def = x.def, .args = x.args } })),
        }
    }

    fn cast(w: *Walk, c: Cast) !void {
        const ts = w.queue.ts;
        const from = try w.typeOf(try g.operandType(ts, w.body.locals, w.body.projections, c.value), w.args);
        const to = try w.typeOf(c.ty, w.args);
        w.int(@backingInt(c.kind));
        try w.any(c.value);
        try w.term(from);
        try w.term(to);
        switch (c.kind) {
            .reify_fn => try w.function(from),
            .closure_fn => try w.function(try callable.pointed(w.queue, from, to)),
            .unsize => try w.table(from, to),
            .transmute => try w.reinterprets(from, to),
            else => {},
        }
    }

    /// `flow/effects.conjures`, also for a function in a field.
    fn reinterprets(w: *Walk, from: T, to: T) !void {
        if (try w.gives(to, .itself) and !try w.gives(from, .behind)) w.enters(.number);
    }

    /// What an object can do that a cast makes here.
    fn table(w: *Walk, from: T, to: T) !void {
        const queue = w.queue;
        const ts = queue.ts;
        const made = @import("effects/reach.zig").behind(ts, from, to) orelse return;
        try w.term(made.value);
        var infer = types.infer.Table.codegen(w.a, ts);
        defer infer.deinit();
        var solver = types.solve.Solver(@TypeOf(queue.q)).init(queue.q, &infer, &queue.solve_cache, T.no_args);
        const methods = (try types.select.vtable(&solver, w.a, made.object)).methods;
        w.int(methods.len);
        for (methods) |m| {
            const args = try w.a.dupe(ty.Arg, ts.items(try queue.normalized(m.args, T.no_args)));
            args[0] = .of(.ty, made.value);
            try w.function(try ts.make(.{ .fn_def = .{ .def = m.def, .args = try ts.list(args) } }));
        }
        try w.ends(made.value, false);
    }

    // Constants

    fn constant(w: *Walk, k: *const g.Constant) !void {
        const queue = w.queue;
        const t = try w.typeOf(k.ty, w.args);
        try w.term(t);
        if (queue.ts.tag(t) == .fn_def) return;
        w.int(@backingInt(meta.activeTag(k.value)));
        switch (k.value) {
            .zero_sized => {},
            .term => |x| try w.any(x),
            .static => |d| try w.definition(d),
            .bytes => |x| try w.any(x),
            .assembly => |n| try w.assembly(&w.body.asms[n]),
            .item => |x| {
                const key: @TypeOf(x) = .{
                    .def = x.def,
                    .args = try queue.normalized(x.args, w.args),
                    .promoted = x.promoted,
                };
                if (x.promoted == null) try queue.evaluate(key) else try queue.promote(w.stored, key, 1);
                try w.memory(queue.pool.items.get(key).?.image);
            },
        }
    }

    fn assembly(w: *Walk, x: *const Asm) !void {
        try w.any(x.template);
        try w.any(x.options);
        try w.any(x.clobber_abis);
        w.int(x.operands.len);
        for (x.operands) |op| {
            w.int(@backingInt(meta.activeTag(op)));
            switch (op) {
                .const_ => |c| switch (c) {
                    .term => |t| try w.any(t),
                    .item => |i| {
                        const key: @FieldType(@FieldType(g.Constant, "value"), "item") = .{
                            .def = i.def,
                            .args = try w.queue.normalized(i.args, w.args),
                        };
                        try w.queue.evaluate(key);
                        try w.memory(w.queue.pool.items.get(key).?.image);
                    },
                },
                inline .reg, .sym, .label => |v| try w.any(v),
            }
        }
    }

    /// Of a constant by what it holds, so two that hold the same are the same. A static is a place.
    fn memory(w: *Walk, id: constants.ImageId) anyerror!void {
        const queue = w.queue;
        const it = queue.pool.image(id);
        if (it.static) {
            var statics = queue.pool.statics.iterator();
            // A declaration of it elsewhere has the same memory.
            while (statics.next()) |entry| {
                if (entry.value_ptr.* == id) {
                    const source = queue.q.node(entry.key_ptr.*);
                    if (source == .item_static and source.item_static.value != .none) {
                        return w.ref(.{ .static = entry.key_ptr.* });
                    }
                }
            }
            return error.InvalidConstantImage;
        }
        if (w.memories.get(id)) |known| return w.hash.update(&known);
        try w.deeper();
        defer w.depth -= 1;
        const outer = w.hash;
        w.hash = .init(.{});
        try w.content(it);
        const digest = w.end();
        w.hash = outer;
        try w.memories.put(w.a, id, digest);
        w.hash.update(&digest);
    }

    fn content(w: *Walk, it: constants.Image) anyerror!void {
        if (it.state == .missing) return it.state.missing;
        w.int(@backingInt(meta.activeTag(it.is)));
        switch (it.is) {
            .function => |key| try w.function(key),
            .vtable => {
                const view = w.queue.pool.view(it).?;
                w.int(view.before);
                try w.term(view.table.key.source);
                w.int(view.table.entries.len);
                for (view.table.entries) |entry| try w.function(entry);
            },
            .external => {
                w.enters(.static);
                w.text(w.queue.out.module.extern_syms.items[w.queue.pool.abroad(it).?.symbol]);
            },
            .data => {
                w.int(it.bytes.len);
                var at: usize = 0;
                w.int(it.undef.len);
                for (it.undef) |gap| {
                    w.int(gap.start);
                    w.int(gap.len);
                    w.hash.update(it.bytes[at..gap.start]);
                    at = gap.start + gap.len;
                }
                w.hash.update(it.bytes[at..]);
                w.int(it.pointers.len);
                for (it.pointers) |link| {
                    w.int(link.offset);
                    try w.memory(link.target);
                }
            },
        }
    }

    fn definition(w: *Walk, d: Def) !void {
        const q = w.queue.q;
        w.int(@backingInt(q.kind(d)));
        switch (q.kind(d)) {
            .static => try w.ref(.{ .static = d }),
            .fn_, .assoc_fn => try w.function(try w.queue.ts.make(.{ .fn_def = .{ .def = d, .args = T.no_args } })),
            else => return error.GapCodeDigestItem,
        }
    }

    /// What a static starts as. Who writes to it later can put a function there.
    fn initial(w: *Walk, d: Def) !void {
        const queue = w.queue;
        const node_of = queue.q.node(d);
        if (node_of != .item_static) return error.GapBodyOrigin;
        try w.term(try w.typeOf(try queue.q.typeOf(d), T.no_args));
        if (node_of.item_static.value == .none) {
            const own = try queue.dispatch.static(queue, d) orelse {
                w.enters(.static);
                return w.text(dispatch.normalize(queue.out.target, try dispatch.linkName(queue.q, d)));
            };
            return w.ref(.{ .static = own });
        }
        try queue.bind(d, 1);
        if (queue.pool.threads.get(d)) |thread| {
            w.enters(.static);
            return w.content(queue.pool.image(thread.initial));
        }
        const it = queue.pool.image(queue.pool.statics.get(d) orelse return error.GapForeignStatic);
        w.int(@intFromBool(it.writable));
        if (it.writable) w.enters(.static);
        try w.content(it);
    }

    // Types

    /// By what it is. A name counts only where the language makes a difference by it: the trait of an object.
    fn term(w: *Walk, t: T) anyerror!void {
        const ts = w.queue.ts;
        if (t == T.no_args) return w.int(std.math.maxInt(u32));
        try w.deeper();
        defer w.depth -= 1;
        const kind = ts.get(t);
        w.int(@backingInt(meta.activeTag(kind)));
        switch (kind) {
            .prim => |x| w.int(@backingInt(x)),
            .arbitrary_int => |x| w.int(@as(u32, @bitCast(x.value))),
            .adt, .closure, .coroutine, .coroutine_closure => try w.ref(.{ .type = t }),
            .foreign => |x| w.text(w.queue.q.text(w.queue.q.name(x.def))),
            inline .ref, .ptr => |x| {
                w.int(@backingInt(x.mutability));
                try w.term(x.ty);
            },
            .slice => |x| try w.term(x.elem),
            .array => |x| {
                try w.term(x.elem);
                try w.term(x.len);
            },
            .tuple => |x| try w.term(x.elems),
            // Whoever calls it names it.
            .fn_def => {},
            .fn_ptr => |x| try w.term(x.sig),
            .sig => |x| {
                try w.term(x.tys);
                w.int(@as(u32, @bitCast(x.flags)));
                w.text(w.queue.q.text(x.abi));
            },
            .dynamic => |x| try w.object(x.preds),
            .pattern => |x| {
                w.int(@backingInt(x.kind));
                for ([_]T{ x.ty, x.start, x.end, x.alternatives }) |part| try w.term(part);
            },
            .ct_int => |x| for ([_]u32{ x.w0, x.w1, x.w2, x.w3 }) |word| w.int(word),
            .ct_tree => |x| for ([_]T{ x.ty, x.fields }) |part| try w.term(part),
            .ct_str => |x| w.text(w.queue.q.text(x.text)),
            .list => |all| {
                w.int(all.len);
                for (all) |arg| if (arg.sort != .region) try w.term(arg.term());
            },
            else => return error.GapOpenInstance,
        }
    }

    /// The numbers of traits belong to one session, and the parts of the type stand in their order.
    fn object(w: *Walk, preds: T) !void {
        const q = w.queue.q;
        const ts = w.queue.ts;
        const Part = struct {
            name: []const u8,
            args: T,
            is: T,

            fn before(_: void, x: @This(), y: @This()) bool {
                return mem.lessThan(u8, x.name, y.name);
            }
        };
        var parts: std.ArrayList(Part) = .empty;
        for (ts.items(preds)) |pred| switch (ts.get(pred.term())) {
            .exists_trait => |x| try parts.append(w.a, .{
                .name = q.text(q.name(x.trait)),
                .args = x.args,
                .is = T.no_args,
            }),
            .exists_projection => |x| try parts.append(w.a, .{
                .name = q.text(q.name(x.def)),
                .args = x.args,
                .is = x.term.term(),
            }),
            // It has no methods.
            .exists_auto => {},
            else => return error.GapOpenInstance,
        };
        mem.sort(Part, parts.items, {}, Part.before);
        w.int(parts.items.len);
        for (parts.items) |part| {
            w.text(part.name);
            try w.term(part.args);
            try w.term(part.is);
        }
    }

    fn held(w: *Walk, t: T) !void {
        const queue = w.queue;
        const ts = queue.ts;
        switch (ts.get(t)) {
            .adt => |x| {
                const info = try queue.q.adt(x.def);
                const f = info.flags;
                w.int(@backingInt(info.kind));
                for ([_]bool{ f.phantom_data, f.owned_box, f.manually_drop, f.unsafe_cell, f.maybe_dangling }) |flag| {
                    w.int(@intFromBool(flag));
                }
                try w.any(info.repr);
                w.int(info.variants.len);
                if (info.kind == .enum_) {
                    for (try queue.layout.discriminants(w.a, info)) |value| w.int(@as(u128, @bitCast(value)));
                }
                for (info.variants) |variant| {
                    w.int(variant.fields.len);
                    for (variant.fields) |field| try w.term(try w.typeOf(try queue.q.typeOf(field), x.args));
                }
            },
            .closure, .coroutine_closure => {
                const captures = try queue.layout.captures(t);
                w.int(captures.len);
                for (captures) |capture| try w.term(capture);
            },
            .coroutine => {
                const frame = try callable.frame(queue, t);
                w.int(frame.states);
                w.int(frame.fields.len);
                for (frame.fields) |field| try w.term(field);
                w.text(frame.conflicts);
            },
            else => unreachable,
        }
    }

    /// Whether a `T` in memory itself can be a function or an object, or also what is behind its pointers.
    const Where = enum { itself, behind };

    /// Whether who gives a `t` can give a function with it that nobody names here.
    fn gives(w: *Walk, t: T, where: Where) !bool {
        var seen: std.AutoHashMapUnmanaged(T, void) = .empty;
        return w.holds(t, where, &seen);
    }

    fn holds(w: *Walk, t: T, where: Where, seen: *std.AutoHashMapUnmanaged(T, void)) anyerror!bool {
        const queue = w.queue;
        const ts = queue.ts;
        if ((try seen.getOrPut(w.a, t)).found_existing) return false;
        try w.deeper();
        defer w.depth -= 1;
        switch (ts.get(t)) {
            .fn_ptr, .dynamic => return true,
            inline .ref, .ptr => |x| return if (where == .behind or ts.tag(x.ty) == .dynamic)
                w.holds(x.ty, where, seen)
            else
                false,
            .pattern => |x| return w.holds(x.ty, where, seen),
            inline .array, .slice => |x| return w.holds(x.elem, where, seen),
            .tuple => |x| for (ts.items(x.elems)) |part| {
                if (try w.holds(part.term(), where, seen)) return true;
            },
            .adt => |x| for ((try queue.q.adt(x.def)).variants) |variant| for (variant.fields) |field| {
                if (try w.holds(try w.typeOf(try queue.q.typeOf(field), x.args), where, seen)) return true;
            },
            .closure, .coroutine_closure => for (try queue.layout.captures(t)) |capture| {
                if (try w.holds(capture, where, seen)) return true;
            },
            .coroutine => for ((try callable.frame(queue, t)).fields) |field| {
                if (try w.holds(field, where, seen)) return true;
            },
            else => {},
        }
        return false;
    }

    // Refusals

    fn unknown(w: *Walk, open: Open, outside: Outside) anyerror {
        const what = switch (open.of) {
            .pointer => "calls a function pointer",
            .object => "calls a method of a trait object",
            .compiled => "runs code that is compiled while the program runs",
        };
        return w.refuse(open.by, open.site, try fmt.allocPrint(w.a, "{s}, {s}", .{ what, switch (outside) {
            .argument => "and an argument can bring one that nobody knows here",
            .static => "and what writes to a static can put one there",
            .number => "and a transmute makes one of a number",
            .foreign => "and a foreign function gives one",
            .compiled => "which nobody knows here",
        } }));
    }

    /// The place is in the crate that asks, where the person who reads it can change something: the call there that
    /// leads to what is refused.
    fn refuse(w: *Walk, by: u32, site: Site, what: []const u8) anyerror {
        const queue = w.queue;
        const own = w.nodes.values()[0].site.crate;
        var at = by;
        var place = site;
        while (place.crate != own and at != 0) {
            const found = w.nodes.values()[at];
            assert(found.by < at);
            place = found.site;
            at = found.by;
        }
        const root = try w.shown(0);
        const where = try @import("locations.zig").Locations.shown(queue, place);
        queue.out.said.fault = if (at == by)
            try fmt.allocPrint(queue.a, "the code of `{s}` is not all known: `{s}` {s}, at {s}", .{
                root,
                try w.shown(at),
                what,
                where,
            })
        else
            try fmt.allocPrint(
                queue.a,
                "the code of `{s}` is not all known: a call in `{s}`, at {s}, leads to `{s}`, which {s}",
                .{ root, try w.shown(at), where, try w.shown(by), what },
            );
        return error.UnknownCode;
    }

    fn shown(w: *Walk, at: u32) ![]const u8 {
        const queue = w.queue;
        return switch (w.nodes.keys()[at]) {
            inline .function, .type => |t| intrinsics.typeName(queue, t),
            .static => |d| queue.q.text(queue.q.name(d)),
        };
    }
};

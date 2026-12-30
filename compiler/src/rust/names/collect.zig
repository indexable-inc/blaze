const std = @import("std");
const ids = @import("../ids.zig");
const tree = @import("../syntax/tree.zig");
const defs = @import("defs.zig");
const attrs = @import("attrs.zig");
const tt = @import("tt.zig");
const proc = @import("proc.zig");
const reach = @import("../package/reach.zig");
const replaced = @import("replaced.zig");
const Dir = @import("modules.zig").Dir;
const Crate = @import("crate.zig").Crate;
const Def = ids.Def;
const Place = defs.Place;
const Symbol = ids.Symbol;
const List = std.ArrayList;
const Vis = defs.Visibility;
const imports = @import("imports.zig");
const recursion = @import("../recursion.zig");
const mem = std.mem;
const assert = std.debug.assert;
const Context = struct {
    parent: Def,
    scope: Def,
    dir: Dir,
    depth: u32 = 0,
    macro_depth: u32 = 0,
    /// Parent node in `Walk.orders` (`0` at the crate root), so deferred expansions keep source order.
    order: u32 = 0,
};
const OrderNode = struct { parent: u32, index: u32, depth: u32 };

fn orderLess(orders: []const OrderNode, a_in: u32, b_in: u32) bool {
    assert(a_in != 0);
    assert(a_in <= orders.len);
    assert(b_in != 0);
    assert(b_in <= orders.len);
    if (a_in == b_in) return false;
    var a = a_in;
    var b = b_in;
    while (orders[a - 1].depth > orders[b - 1].depth) a = orders[a - 1].parent;
    while (orders[b - 1].depth > orders[a - 1].depth) b = orders[b - 1].parent;
    if (a == b) return orders[a_in - 1].depth < orders[b_in - 1].depth;
    while (orders[a - 1].parent != orders[b - 1].parent) {
        a = orders[a - 1].parent;
        b = orders[b - 1].parent;
    }
    return orders[a - 1].index < orders[b - 1].index;
}

const Snapshot = Crate.Snapshot;
const builtin_attrs = @import("builtin/attributes.zig");
const Gate = builtin_attrs.Gate;
const Verdict = builtin_attrs.Verdict;
/// An item whose attributes do not say yet what it becomes.
const Guarded = struct { snapshot: Snapshot, ctx: Context, place: Place, gate: Gate, order: u32 };
const Pending = struct {
    snapshot: Snapshot,
    ctx: Context,
    place: Place,
    segments: []const Symbol,
    start: imports.Start,
    /// What the path means, if that is known. The call waits for another reason: a builtin reads what
    /// another call is still to declare, as `global_asm!(m!())` does, or the walk is `deep`.
    target: ?Def = null,
    eager_discovery: bool = false,
    order: u32,
};
/// A chain of calls this long goes on from the queue, so that the crate's limit bounds it and not the stack.
const deep = 256;
/// A call that waits for its batch, and where its answer goes.
const Queued = struct { snapshot: Snapshot, ctx: Context, call: proc.Call, order: u32 };
/// An item with derives in front of the attribute macro that replaced it, in source order.
const Replaced = struct { item: replaced.Item, order: u32 };
/// An import of one word.
const Reexport = struct { snapshot: Snapshot, scope: Def, name: Symbol, use: u32, textual: ?Def };
const Shadow = struct { name: Symbol, previous: ?Def };

pub fn run(c: *Crate, p: Place, items: tree.List) !void {
    var w: Walk = .{ .c = c, .harness = c.options.harness };
    const root = c.table.root;
    try w.list(.{ .parent = root, .scope = root, .dir = Dir.root(c.options.file) }, p.buffer, items);
    if (c.options.again) try c.ends.put(c.a, root, c.current);
    try settle(&w);
}

/// Every call that is ready runs before the next batch, so one process answers
/// as many as it can. Derives come last: a macro that is still to run may
/// define or import what they name. A chain of calls ends at the recursion limit.
fn settle(w: *Walk) anyerror!void {
    const c = w.c;
    var discovered: List(Pending) = .empty;
    while (true) {
        try solve(w);
        if (w.calls.items.len == 0 and try w.release()) {
            if (w.boundary == Def.none and c.options.edition == .blaze2027) c.invalidateFound();
            continue;
        }
        if (w.calls.items.len == 0) {
            for (c.builtins.checked..c.rows.len) |i| try attrs.finish(c, try Def.init(c.options.id, @intCast(i)));
            try @import("builtin.zig").attributes(c, w);
            const items = w.replaced.items;
            w.replaced = .empty;
            // The crate has a list of these.
            if (items.len != 0 and c.splice != null) return error.NotSpliced;
            if (items.len > 1) {
                mem.sort(Replaced, items, w.orders.items, struct {
                    fn less(orders: []const OrderNode, a: Replaced, b: Replaced) bool {
                        return orderLess(orders, a.order, b.order);
                    }
                }.less);
                for (items[1..], items[0 .. items.len - 1]) |cur, prev| {
                    assert(orderLess(w.orders.items, prev.order, cur.order));
                }
            }
            for (items) |x| {
                const prev_derive_order = w.derive_order;
                w.derive_order = x.order;
                defer w.derive_order = prev_derive_order;
                try replaced.run(c, w, x.item);
            }
        }
        if (w.calls.items.len == 0) {
            if (c.options.edition == .blaze2027 and try discover(w, &discovered)) continue;
            if (!w.harness) break;
            w.harness = false;
            try @import("builtin/harness.zig").main(c, w);
            continue;
        }
        if (w.boundary == Def.none and c.options.edition == .blaze2027) c.invalidateFound();
        try w.batch();
    }
    // Expansion can expose another definition of the very name that made it run.
    for (discovered.items) |call| {
        if (try c.foundMacro(call.ctx.scope, call.segments, call.place, .call)) |r| {
            if (r == .err or r.def == call.target.?) continue;
        }
        try c.fault(call.place, .unresolved_macro, c.text(call.segments[call.segments.len - 1]));
    }
    for (w.guarded.items) |slot| if (slot) |g| try g.gate.reject(c, g.place);
    try builtin_attrs.finish(c);
    try proc.judge(c);
    for (w.pending.items) |opt| {
        if (opt) |call| {
            if (call.target) |d| {
                const saved = c.current.parent;
                defer c.current.parent = saved;
                try c.reopen(call.snapshot);
                _ = try checked(c, d, call.place, bang(c, call.place).args, call.ctx.scope);
                continue;
            }
            // The body walk knows more, and reports what it cannot find.
            if (w.statement(call.ctx)) continue;
            const x = bang(c, call.place);
            try c.record(.{ .buffer = call.place.buffer, .node = x.path }, .{ .res = .err });
            try c.fault(call.place, .unresolved_macro, c.text(call.segments[call.segments.len - 1]));
        }
    }
}

/// Wait for ordinary imports and expansions. Decide the whole batch before
/// expanding any call so that siblings see the same set of definitions.
fn discover(w: *Walk, discovered: *List(Pending)) !bool {
    const c = w.c;
    const before = discovered.items.len;
    for (w.pending.items) |*slot| {
        const call = slot.* orelse continue;
        if (call.target != null or call.start != .scope) continue;
        const path = bang(c, call.place).path;
        if (isOpaque(c, call.place, path)) continue;
        const r = try c.foundMacro(call.ctx.scope, call.segments, call.place, .call) orelse continue;
        if (r == .err) {
            try c.record(.{ .buffer = call.place.buffer, .node = path }, .{ .res = .err });
            slot.* = null;
            continue;
        }
        slot.*.?.target = r.def;
        try discovered.append(c.work, slot.*.?);
    }
    if (before == discovered.items.len) {
        // An already resolved builtin can still be waiting for an argument.
        // Give it one final pass with the settled module names.
        var again = false;
        for (w.pending.items) |*slot| {
            if (slot.*) |*call| {
                if (call.target != null and !call.eager_discovery) {
                    call.eager_discovery = true;
                    again = true;
                }
            }
        }
        return again;
    }
    if (w.boundary == Def.none) c.invalidateFound();
    return true;
}

fn solve(w: *Walk) anyerror!void {
    const c = w.c;
    var guard_rounds: u32 = 0;
    while (true) {
        try w.reexport();
        try c.table.solve();
        if (w.prelude) |at| {
            if (c.table.imported(at)) |r| {
                if (r.res == .def) {
                    c.table.prelude = r.res.def;
                }
            }
        }
        var progress = false;
        const n = w.pending.items.len;
        for (0..n) |i| {
            const call = w.pending.items[i] orelse continue;
            const x = bang(c, call.place);
            const target = call.target orelse blk: {
                if (call.segments.len == 1 and call.start == .scope and !isOpaque(c, call.place, x.path)) {
                    if (c.emitted.lookup(c, call.ctx.scope, call.segments[0], call.snapshot, null)) |d| break :blk d;
                }
                const res = macroPath(c, call.ctx.scope, call.place, x.path, call.segments, call.start) orelse continue;
                if (res.unresolved != 0) continue;
                break :blk res.res.def;
            };
            w.pending.items[i] = null;
            // Reopen only the lexical history visible when this call was queued.
            const saved = c.current.parent;
            defer c.current.parent = saved;
            try c.reopen(call.snapshot);
            if (try w.expand(call, target)) {
                progress = true;
            } else {
                w.pending.items[i] = call;
                w.pending.items[i].?.target = target;
            }
        }
        if (progress) continue;
        // Bound chains of mutually guarded declarations like recursive macro calls.
        if (guard_rounds == 128) {
            for (w.guarded.items) |slot| {
                if (slot) |g| try c.fault(g.place, .recursion_limit, "item that waits for a name");
            }
            w.guarded.clearRetainingCapacity();
            break;
        }
        guard_rounds += 1;
        const count = w.guarded.items.len;
        for (0..count) |i| {
            const g = w.guarded.items[i] orelse continue;
            if (!try g.gate.ready(c)) continue;
            w.guarded.items[i] = null;
            const saved = c.current.parent;
            defer c.current.parent = saved;
            try c.reopen(g.snapshot);
            try w.itemIn(g.ctx, g.place, false, g.order);
            progress = true;
        }
        if (!progress) break;
    }
}

pub const localSite = lexical.localSite;

pub fn declaration(tag: tree.Tag) bool {
    return switch (tag) {
        .stmt_let, .stmt_expr, .stmt_empty, .stmt_macro, .item_macro_call => false,
        else => true,
    };
}

/// The path and input of a macro call that can declare items.
fn bang(c: *const Crate, p: Place) struct { path: tree.Index, args: tree.Range } {
    return switch (c.ast(p.buffer).get(p.node)) {
        inline .item_macro_call, .stmt_macro => |x| .{ .path = x.path, .args = x.args },
        else => unreachable,
    };
}

/// The file that a buffer's items are in, which `include!` can have read, and how many calls deep the buffer is.
fn written(c: *const Crate, buf: ids.Buffer) struct { file: []const u8, depth: u32 } {
    var depth: u32 = 0;
    var source = buf;
    var included: ?[]const u8 = null;
    while (true) switch (c.sources()[@backingInt(source)].from) {
        .file => |file| return .{ .file = included orelse file, .depth = depth },
        .call => |call| {
            depth += 1;
            if (included == null) {
                if (c.texts.get(source)) |x| {
                    included = x.file;
                }
            }
            source = call.buffer;
        },
    };
}

/// The scope of a block that declares items, itself or through the macros it
/// calls as statements. Those are expanded here, so that every item of the
/// block sees what they declare. `around` knows the macros of the blocks around
/// this one, up to here: their own sites say nothing of where in them this block is.
pub fn block(c: *Crate, owner: Def, at: Place, list: tree.List, around: *@import("late.zig").Walk) !Def {
    const buf = at.buffer;
    // A macro can emit another function containing the same invocation.
    // The late queue resets its walk depth at each function.
    const from = written(c, buf);
    if (from.depth > recursion.ofCrate(c)) {
        try c.fault(at, .recursion_limit, "block item expansion");
        return owner;
    }
    const outer = c.scope(owner);
    const d = try c.add(
        .{ .kind = .module, .name = .empty, .parent = owner, .place = at, .vis = .{ .restricted = outer } },
        .{},
    );
    try c.table.block(d, outer);
    const ctx: Context = .{ .parent = d, .scope = d, .dir = Dir.root(from.file) };
    var w: Walk = .{ .c = c, .boundary = d, .around = around };
    const outside = c.reader;
    defer c.reader = outside;
    c.reader = .{ .block = .{ .boundary = d, .around = around } };
    for (around.stack.items) |e| {
        if (e.key.space == .macro and e.key.context == .root) try c.mark(d, e.key.name, e.res.def);
    }
    try w.statements(ctx, buf, list);
    try settle(&w);
    return d;
}

/// Adds a function to a module, or to an impl in one, of a crate that is done, for `splice.zig`.
pub fn late(c: *Crate, parent: Def, at: Place) !void {
    var w: Walk = .{ .c = c };
    try w.item(
        .{
            .parent = parent,
            .scope = if (c.row(parent).kind == .impl) c.row(parent).parent else parent,
            .dir = Dir.root(c.options.file),
        },
        at,
    );
    if (w.guarded.items.len != 0 or w.pending.items.len != 0 or w.calls.items.len != 0) return error.NotSpliced;
}

const Walk = struct {
    boundary: Def = .none,
    around: ?*@import("late.zig").Walk = null,
    c: *Crate,
    /// The `main` of its tests is still to come.
    harness: bool = false,
    prelude: ?Place = null,
    guarded: List(?Guarded) = .empty,
    pending: List(?Pending) = .empty,
    calls: List(Queued) = .empty,
    /// Items with derives in front of the macro that replaced them.
    replaced: List(Replaced) = .empty,
    changes: List(Shadow) = .empty,
    /// A call before them can still give the macro that they name.
    reexports: List(Reexport) = .empty,
    /// How many macros calls had given when `reexports` was last looked up.
    seen: u32 = 0,
    /// Hierarchical encounter order of deferred items and macro calls, so batches expand in source order.
    orders: List(OrderNode) = .empty,
    /// Encounter order of each derivable item, so ordinary and replaced derives sort together.
    item_orders: @import("../map.zig").Map(Def, u32) = .empty,
    /// Active replaced-item order while its derives are queued in `replaced.run`.
    derive_order: u32 = 0,

    fn childOrder(w: *Walk, parent: u32) !u32 {
        if (w.orders.items.len >= std.math.maxInt(u32)) return error.TooManyMacroCalls;
        assert(parent <= w.orders.items.len);
        const index: u32 = @intCast(w.orders.items.len);
        const depth: u32 = if (parent == 0) 0 else w.orders.items[parent - 1].depth + 1;
        try w.orders.append(w.c.work, .{ .parent = parent, .index = index, .depth = depth });
        return index + 1;
    }

    fn lookup(w: *Walk, name: Symbol) ?Def {
        return w.c.atSite(w.boundary, name, w.c.current);
    }

    fn list(w: *Walk, ctx: Context, b: ids.Buffer, l: tree.List) anyerror!void {
        try w.noteImports(ctx, b, l);
        for (0..l.len) |i| {
            const p: Place = .{ .buffer = b, .node = w.c.ast(b).list(l)[i] };
            const before = w.c.current;
            try w.item(ctx, p);
            if (w.c.options.again and w.c.owners.get(p) == null) try w.c.stops.put(w.c.a, p, before);
        }
    }

    fn noteImports(w: *Walk, ctx: Context, b: ids.Buffer, l: tree.List) !void {
        const t = w.c.ast(b);
        const attributes = builtin_attrs;
        for (t.list(l)) |n| switch (t.tag(n)) {
            .item_use => try attributes.noteImports(w.c, ctx.scope, .{ .buffer = b, .node = t.as(.item_use, n).tree }),
            .item_extern_crate => if (ctx.scope == w.c.table.root)
                try attributes.noteCrate(
                    w.c,
                    w.c.symbol(.{ .buffer = b, .node = n }, t.as(.item_extern_crate, n).name),
                ),
            else => {},
        };
    }

    fn statements(w: *Walk, ctx: Context, b: ids.Buffer, l: tree.List) anyerror!void {
        try w.noteImports(ctx, b, l);
        for (0..l.len) |i| {
            const n = w.c.ast(b).list(l)[i];
            const tag = w.c.ast(b).tag(n);
            if (declaration(tag) or tag == .stmt_macro or tag == .item_macro_call) {
                try w.item(ctx, .{ .buffer = b, .node = n });
            }
        }
    }

    /// Calls right in the block of a body expand to statements.
    fn statement(w: *const Walk, ctx: Context) bool {
        return w.boundary != Def.none and ctx.parent == w.boundary;
    }

    /// Who sees every field sees the function that takes them. An import passes over it for others.
    fn constructorVisibility(w: *Walk, ctor: Def) Vis {
        const c = w.c;
        const all = c.rows.slice();
        const parent = all.items(.parent)[ctor.index];
        var vis = all.items(.vis)[ctor.index];
        for (all.items(.kind)[ctor.index +
            1 ..], all.items(.parent)[ctor.index + 1 ..], all.items(.vis)[ctor.index + 1 ..]) |kind, of, own|
        {
            if (kind == .field and of == parent and c.table.wider(vis, own)) vis = own;
        }
        all.items(.vis)[ctor.index] = vis;
        return vis;
    }

    fn visibility(w: *Walk, ctx: Context, p: Place, n: tree.Index) !Vis {
        const c = w.c;
        // An item in a block is private to the module around the block.
        const module = c.table.enclosingModule(ctx.scope);
        if (n == .none) return .{ .restricted = module };
        const vis = c.ast(p.buffer).as(.visibility, n);
        switch (vis.kind) {
            .public => return .public,
            .crate => return .{ .restricted = c.table.root },
            .self => return .{ .restricted = module },
            .super => if (module != c.table.root)
                return .{ .restricted = c.table.enclosingModule(c.scope(c.column(module, .parent))) },
            .in_path => {
                const at = Place{ .buffer = p.buffer, .node = vis.path };
                const r = try c.resolvePath(ctx.parent, at, c.useStart(at), .types, null, false);
                try c.record(at, r);
                const around: Vis = .{ .restricted = module };
                if (r.res == .err) return around;
                const name = c.text(c.symbol(at, c.ast(p.buffer).token(at.node)));
                if (r.unresolved != 0) {
                    try c.fault(at, .unresolved_path, name);
                    return around;
                }
                if (r.res != .def or c.column(r.res.def, .kind) != .module) {
                    try c.fault(at, .no_module, name);
                    return around;
                }
                var outer = module;
                while (outer != r.res.def) : (outer = c.column(outer, .parent)) {
                    if (outer == c.table.root) {
                        try c.fault(at, .unrelated_module, name);
                        return around;
                    }
                }
                return .{ .restricted = outer };
            },
        }
        try c.fault(p, .private, "invalid visibility");
        return .{ .restricted = module };
    }

    /// Nothing is left that could define a missing name, so the items that wait for one go on
    /// without it. True when there were some.
    fn release(w: *Walk) !bool {
        const c = w.c;
        var any = false;
        for (0..w.guarded.items.len) |i| {
            const g = w.guarded.items[i] orelse continue;
            if (g.gate.path != null) continue;
            w.guarded.items[i] = null;
            any = true;
            const saved = c.current.parent;
            defer c.current.parent = saved;
            try c.reopen(g.snapshot);
            try w.itemIn(g.ctx, g.place, true, g.order);
        }
        return any;
    }

    fn item(w: *Walk, ctx: Context, p: Place) anyerror!void {
        return w.itemIn(ctx, p, false, null);
    }

    fn itemIn(walk: *Walk, ctx: Context, item_place: Place, last: bool, order: ?u32) anyerror!void {
        const c = walk.c;
        if (ctx.depth >= 512) return c.fault(item_place, .recursion_limit, "module or expansion");
        const node = c.ast(item_place.buffer).get(item_place.node);
        var name: Symbol = .empty;
        var name_token: ?tree.Token = null;
        var vis_node: tree.Index = .none;
        var attrs_list: tree.List = .{};
        var generics: tree.Index = .none;
        switch (node) {
            inline else => |x| {
                const T = @TypeOf(x);
                if (@hasField(T, "attrs")) attrs_list = x.attrs;
                if (@hasField(T, "vis")) vis_node = x.vis;
                if (@hasField(T, "generics")) generics = x.generics;
                if (@hasField(T, "name")) {
                    name_token = if (@TypeOf(x.name) == tree.Token) x.name else x.name.unwrap();
                    if (name_token) |tok| name = c.symbol(item_place, tok);
                }
            },
        }
        var verdict: Verdict = .now;
        const runner = node == .item_fn and node.item_fn.flags.runner;
        const enabled = !runner or builtin_attrs.testing(c);
        var item_attrs = (if (enabled)
            try attrs.readIn(c, item_place, attrs_list, ctx.scope, &verdict, last)
        else
            null) orelse switch (verdict) {
            .now => {
                if (c.options.again) try c.left.append(c.a, item_place);
                return c.inactive.put(c.work, item_place, {});
            },
            .wait => |g| {
                try walk.guarded.append(c.work, .{
                    .snapshot = c.current,
                    .ctx = ctx,
                    .place = item_place,
                    .gate = g,
                    .order = order orelse try walk.childOrder(ctx.order),
                });
                c.current.end += 1;
                return;
            },
            .call => |found| {
                // Whoever walks the syntax passes the item by. Its replacement is in another buffer.
                try c.inactive.put(c.work, item_place, {});
                const x = found orelse return;
                const item_order = order orelse try walk.childOrder(ctx.order);
                if (x.derives) |places| {
                    // Reserve a child slot before the attribute expands so its derives precede any generated items.
                    const derive_order = try walk.childOrder(item_order);
                    try walk.replaced.append(c.work, .{
                        .item = .{
                            .snapshot = c.current,
                            .scope = ctx.scope,
                            .place = item_place,
                            .places = places,
                            .by = x.call.at,
                        },
                        .order = derive_order,
                    });
                }
                if (try walk.tooDeep(ctx, x.call.at)) return;
                if (x.call.args == null) {
                    const input = x.call.input;
                    const tokens = lexical.rules(
                        c,
                        x.call.macro,
                        input.view,
                        input.first,
                        input.last,
                        x.call.at,
                    ) catch |err| return rejected(c, x.call.macro, x.call.at, err);
                    var out_ctx = ctx;
                    out_ctx.order = item_order;
                    return walk.output(out_ctx, x.call.at, tokens);
                }
                try walk.calls.append(c.work, .{
                    .snapshot = c.current,
                    .ctx = ctx,
                    .call = x.call,
                    .order = item_order,
                });
                c.current.end += 1;
                return;
            },
        };
        for (item_attrs.places) |at| {
            if (c.proc(at)) |tokens| {
                if (!try walk.tooDeep(ctx, at)) try walk.output(ctx, at, tokens);
                if (c.provided.get(at).?.derive_helpers != null) continue;
                const tr = c.ast(at.buffer);
                if (tr.tag(at.node) == .attr) {
                    const attr = tr.as(.attr, at.node);
                    const s = c.view(at.buffer).word(@backingInt(tr.token(attr.path)));
                    if (!mem.eql(u8, s, "derive") and !mem.eql(u8, s, "derive_const")) return;
                }
            }
        }
        const parent = c.row(ctx.parent);
        if (runner) try builtin_attrs.registerTest(c, item_place, .@"test");
        const assoc = parent.kind == .impl or parent.kind == .trait;
        if (c.options.edition != .blaze2027 and vis_node != .none and switch (parent.kind) {
            .enum_, .trait, .variant => true,
            .impl => c.ast(parent.place.buffer).as(.item_impl, parent.place.node).trait != .none,
            else => switch (node) {
                .item_foreign_mod, .item_impl => true,
                else => false,
            },
        }) try c.fault(.{ .buffer = item_place.buffer, .node = vis_node }, .needless_visibility, "");
        // The defining crate owns visibility, even for items supplied by a macro.
        const vis: Vis = if (c.options.edition == .blaze2027 and node != .item_use)
            .public
        else if (parent.kind == .enum_ or parent.kind == .trait or parent.kind == .variant)
            parent.vis
        else
            try walk.visibility(ctx, item_place, vis_node);
        const kind: defs.Kind = switch (node) {
            .item_mod => .module,
            .item_struct => .struct_,
            .item_enum => .enum_,
            .item_union => .union_,
            .item_trait => .trait,
            .item_trait_alias => .trait_alias,
            .item_impl => .impl,
            .item_foreign_mod => .foreign_mod,
            .item_static => .static,
            .item_extern_crate => .extern_crate,
            .item_use => .use,
            .item_global_asm => .global_asm,
            .item_macro_rules, .item_macro => .macro,
            .item_fn => if (assoc) .assoc_fn else .fn_,
            .item_const => if (assoc) .assoc_const else .const_,
            .item_type => if (assoc) .assoc_type else if (parent.kind == .foreign_mod) .foreign_type else .type_alias,
            .variant => .variant,
            .field => .field,
            .param_lifetime => .param_lifetime,
            .param_const => .param_const,
            .param_type => .param_type,
            inline .item_macro_call, .stmt_macro => |x| {
                if (try walk.tooDeep(ctx, item_place)) return;
                if (c.output(item_place)) |out| if (walk.statement(ctx)) return walk.expanded(ctx, out);
                if (c.proc(item_place)) |tokens| return walk.output(ctx, item_place, tokens);
                // It failed before this walk, and that is reported.
                if (walk.statement(ctx) and c.path(.{ .buffer = item_place.buffer, .node = x.path }) != null) return;
                const path = c.ast(item_place.buffer).as(.path, x.path);
                if (path.segments.len == 0) return c.fault(item_place, .syntax, "empty macro path");
                const seg = c.segments(
                    .{ .buffer = item_place.buffer, .node = x.path },
                    try c.work.alloc(Symbol, path.segments.len),
                );
                var call: Pending = .{
                    .snapshot = c.current,
                    .ctx = ctx,
                    .place = item_place,
                    .segments = seg,
                    .start = c.start(.{ .buffer = item_place.buffer, .node = x.path }),
                    .order = order orelse try walk.childOrder(ctx.order),
                };
                if (seg.len == 1 and call.start == .scope and !isOpaque(c, item_place, x.path)) {
                    call.target = walk.lookup(seg[0]) orelse
                        (if (walk.around) |body| body.localMacro(item_place, x.path) else null) orelse
                        // A late block starts after the module's textual scope closed.
                        if (walk.boundary != Def.none) c.textual(walk.boundary, seg[0]) else null;
                    if (ctx.depth >= deep) {
                        call.ctx.depth = 0;
                    } else if (call.target) |item_def| {
                        if (try walk.expand(call, item_def)) return;
                    }
                }
                c.current.end += 1;
                return walk.pending.append(c.work, call);
            },
            else => return c.fault(item_place, .gap, @tagName(node)),
        };
        var sub = ctx;
        if (order) |own| sub.order = own;
        var module_buf = item_place.buffer;
        var module_items: tree.List = .{};
        var module_root: ?Place = null;
        if (node == .item_mod) {
            const x = node.item_mod;
            if (x.inline_ == .inline_) {
                // Other threads read what the modules in it lie in. An edited body names no file, and has no `files`.
                const names = if (c.splice == null) c.files.texts.allocator() else c.work;
                const child = ctx.dir.child(c.a, names, c.text(name), item_attrs.path, true, c.options.read) catch |err|
                    return c.fault(item_place, .missing_file, @errorName(err));
                sub.dir = child.dir;
                module_items = x.items;
            } else {
                // The file is no part of what was edited.
                if (c.splice != null) return error.NotSpliced;
                const loaded = c.files.take(c.scratch, ctx.dir, c.text(name), item_attrs.path) catch |err|
                    return if (reach.why(err)) |why|
                        c.fault(item_place, .refused_file, why)
                    else
                        c.fault(
                            item_place,
                            if (err == error.AmbiguousModuleFile) .ambiguous else .missing_file,
                            @errorName(err),
                        );
                sub.dir = loaded.child.dir;
                const file = try c.source(loaded.parsed catch |err|
                    return c.fault(item_place, .syntax, @errorName(err)), .{ .file = loaded.child.file.? });
                const root = c.ast(file.buffer).as(.root, file.node);
                const inner = try attrs.read(c, file, root.attrs) orelse return c.inactive.put(c.work, item_place, {});
                item_attrs.macro_use = item_attrs.macro_use or inner.macro_use;
                item_attrs.no_implicit_prelude = item_attrs.no_implicit_prelude or inner.no_implicit_prelude;
                if (inner.stability != .inherited) item_attrs.stability = inner.stability;
                if (inner.places.len != 0) {
                    item_attrs.places = try mem.concat(c.a, defs.Place, &.{ item_attrs.places, inner.places });
                }
                module_root = file;
                module_buf = file.buffer;
                module_items = root.items;
            }
        }

        const item_def = try c.add(
            .{ .kind = kind, .name = name, .parent = ctx.parent, .place = item_place, .vis = vis },
            item_attrs,
        );
        if (kind == .struct_ or kind == .enum_ or kind == .union_) {
            try walk.item_orders.put(c.work, item_def, order orelse try walk.childOrder(ctx.order));
        }
        // Also the root of its file, as for the crate itself.
        if (module_root) |file| try c.owners.put(c.work, file, c.ast(file.buffer).len(), item_def);
        sub.parent = item_def;
        sub.depth += 1;
        const scope = if (parent.kind == .enum_ or parent.kind == .trait) ctx.parent else ctx.scope;
        const bound = if (name_token) |tok| try c.hygienic(scope, item_place, tok) else name;
        switch (kind) {
            .module, .trait, .enum_ => {
                try c.table.module(item_def, ctx.scope);
                if (kind != .module) {
                    c.table.associated(item_def);
                } else {
                    c.table.modules.getPtr(item_def).?.bare = item_attrs.no_implicit_prelude;
                }
                try walk.define(scope, .types, bound, item_def, vis, item_place);
            },
            .struct_, .union_, .variant, .type_alias, .trait_alias, .foreign_type => try walk.define(
                scope,
                .types,
                bound,
                item_def,
                vis,
                item_place,
            ),
            .fn_, .static, .const_ => {
                try walk.define(scope, .values, bound, item_def, vis, item_place);
                // Other crates import and call it by this name. What a call becomes is not known here.
                if (kind == .fn_) {
                    if (item_attrs.procedural) |as| {
                        if (try c.macroRefused(
                            item_place,
                            c.view(item_place.buffer),
                            @backingInt(name_token.?),
                            null,
                            false,
                        ))
                            c.macros.refused_proc = true;
                        try c.table.sorts.put(c.table.a, item_def, if (as == .function) .call else .attribute);
                        try walk.define(
                            scope,
                            .macros,
                            if (as == .derive) as.derive.name else bound,
                            item_def,
                            vis,
                            item_place,
                        );
                    }
                }
            },
            .assoc_type, .assoc_fn, .assoc_const => {
                if (kind == .assoc_const and name == c.table.underscore) {
                    try c.fault(item_place, .syntax, "a constant in a trait or an impl needs a name");
                }
                if (parent.kind == .trait) {
                    const space: defs.Namespace = if (kind == .assoc_type) .types else .values;
                    try walk.define(scope, space, bound, item_def, vis, item_place);
                }
            },
            .param_lifetime, .param_const, .param_type => {
                if (kind == .param_lifetime and reserved(c.text(name))) {
                    try c.fault(item_place, .lifetime_name, c.text(name));
                }
                // The lifetimes of the item around are `late.Walk.unshadowed`'s.
                if (kind != .param_lifetime) switch (parent.kind) {
                    .assoc_fn, .assoc_type, .assoc_const => if (c.params.get(.{
                        .owner = parent.parent,
                        .name = name,
                    })) |around| {
                        if (oneName(c, around, item_place)) try c.fault(item_place, .duplicate, c.text(name));
                    },
                    else => {},
                };
                const slot = try c.params.getOrPut(c.work, .{ .owner = ctx.parent, .name = name });
                if (slot.found_existing and oneName(c, slot.value_ptr.*, item_place)) {
                    try c.fault(item_place, .duplicate, c.text(name));
                }
                slot.value_ptr.* = item_def;
            },
            .macro => {
                // Keep the binding for recovery, including when it shadows a prelude macro.
                _ = try c.macroRefused(item_place, c.view(item_place.buffer), @backingInt(name_token.?), null, false);
                if (item_attrs.builtin == null) {
                    const attr = node == .item_macro_rules and
                        lexical.hasAttribute(c.view(item_place.buffer), node.item_macro_rules.body);
                    if (attr) try lexical.requireAttribute(c, item_place);
                    try c.table.sorts.put(c.table.a, item_def, if (attr) .both else .call);
                }
                if (node == .item_macro) try walk.define(scope, .macros, bound, item_def, vis, item_place) else {
                    try walk.changes.append(c.work, .{ .name = name, .previous = walk.lookup(name) });
                    try c.mark(walk.boundary, name, item_def);
                    if (c.current.parent != null) {
                        const mark = c.view(item_place.buffer).tokens.context(@backingInt(node.item_macro_rules.name));
                        if (!opaqueMark(c, definition(c, mark))) try c.emitted.add(c, ctx.scope, name, item_def);
                    }
                    if (item_attrs.macro_export) {
                        try walk.define(c.table.root, .macros, name, item_def, .public, item_place);
                    }
                }
            },
            .impl, .use, .extern_crate, .field, .foreign_mod, .global_asm => {},
            .param_impl, .closure, .anon_const, .opaque_type, .constructor => unreachable,
        }
        if (generics != .none) {
            try walk.list(sub, item_place.buffer, c.ast(item_place.buffer).as(.generics, generics).params);
        }
        switch (node) {
            .item_use => |x| {
                const at: Place = .{ .buffer = item_place.buffer, .node = x.tree };
                if (item_attrs.prelude_import) walk.prelude = at;
                try walk.useTree(ctx.scope, at, vis, c.table.root, &.{}, .scope, 0, item_def);
            },
            .item_extern_crate => |x| {
                const target = try c.externalCrate(name) orelse
                    return c.fault(item_place, .unresolved_import, c.text(name));
                const alias = if (x.rename.unwrap()) |tok| c.symbol(item_place, tok) else name;
                try walk.define(scope, .types, alias, target, vis, item_place);
                if (scope == c.table.root and alias != c.table.underscore) try c.table.external(alias, target);
                if ((item_attrs.macro_use or item_attrs.macro_names.items.len != 0) and scope != c.table.root)
                    return c.fault(item_place, .invalid_attribute, "macro_use");
                for (item_attrs.macro_names.items) |sym| {
                    const r = c.lookup(target, .macros, sym) orelse {
                        try c.fault(item_place, .unresolved_import, c.text(sym));
                        continue;
                    };
                    try c.table.macro_imports.put(c.work, sym, r.def);
                }
                if (item_attrs.macro_use) {
                    for (c.table.names(target)) |key| {
                        if (key.ns == .macros) {
                            if (c.lookup(target, .macros, key.name)) |r| {
                                try c.table.macro_imports.put(c.work, key.name, r.def);
                            }
                        }
                    }
                }
            },
            .item_mod => {
                sub.scope = item_def;
                const mark = walk.changes.items.len;
                try walk.list(sub, module_buf, module_items);
                if (c.options.again) try c.ends.put(c.a, item_def, c.current);
                if (!item_attrs.macro_use) {
                    while (walk.changes.items.len > mark) {
                        const change = walk.changes.pop().?;
                        try c.mark(walk.boundary, change.name, change.previous);
                    }
                }
            },
            .item_impl => |x| {
                try walk.list(sub, item_place.buffer, x.items);
                if (c.options.again) try c.ends.put(c.a, item_def, c.current);
            },
            inline .item_trait, .item_foreign_mod => |x| try walk.list(sub, item_place.buffer, x.items),
            .item_enum => |x| try walk.list(sub, item_place.buffer, x.variants),
            inline .item_struct, .item_union, .variant => |x| {
                const data = c.ast(item_place.buffer).get(x.data);
                const ctor: ?Def = if (data == .data_unit or data == .data_tuple)
                    try c.add(
                        .{ .kind = .constructor, .name = name, .parent = item_def, .place = item_place, .vis = vis },
                        .{},
                    )
                else
                    null;
                switch (data) {
                    inline .data_record, .data_tuple => |f| try walk.list(sub, item_place.buffer, f.fields),
                    .data_unit => {},
                    else => try c.fault(item_place, .syntax, "invalid fields"),
                }
                if (ctor) |f| {
                    if (node == .item_struct and node.item_struct.sealed == .yes)
                        try c.table.sealed_ctors.put(c.table.a, f, {});
                    try walk.define(scope, .values, bound, f, walk.constructorVisibility(f), item_place);
                }
            },
            else => {},
        }
    }

    /// Gives the item at `p` its name, unless another one of the scope has it.
    fn define(w: *Walk, scope: Def, ns: defs.Namespace, name: Symbol, def: Def, vis: Vis, p: Place) !void {
        const c = w.c;
        const runners = &c.builtins.attributes.runners;
        const tests = ns == .values and c.builtins.tests.items.len != 0;
        const declared = if (tests) runners.get(.{ .scope = scope, .name = name }) else null;
        const first = declared orelse c.table.taken(scope, ns, name) orelse {
            if (tests and c.ast(p.buffer).tag(p.node) == .item_fn and c.ast(p.buffer).as(.item_fn, p.node).flags.runner)
                return runners.put(c.a, .{ .scope = scope, .name = name }, def);
            return c.table.define(scope, ns, name, def, vis);
        };
        try c.fault(p, .duplicate, c.text(name));
        // Of another crate where an `extern crate` gave the name.
        if (first.owner() == c.options.id) c.issues.items[c.issues.items.len - 1].first = first;
    }

    fn useTree(
        w: *Walk,
        scope: Def,
        p: Place,
        vis: Vis,
        above: Def,
        prefix: []const Symbol,
        begin: imports.Start,
        depth: u32,
        owner: Def,
    ) anyerror!void {
        const c = w.c;
        if (depth >= 128) return c.fault(p, .recursion_limit, "nested import");
        const t = c.ast(p.buffer);
        const u = t.as(.use_tree, p.node);
        var path = prefix;
        var root = above;
        var start = begin;
        if (u.prefix != .none) {
            const q = t.as(.path, u.prefix);
            const buf = try c.a.alloc(Symbol, prefix.len + q.segments.len);
            @memcpy(buf[0..prefix.len], prefix);
            _ = c.segments(.{ .buffer = p.buffer, .node = u.prefix }, buf[prefix.len..]);
            path = buf;
            if (prefix.len == 0 and buf.len != 0) {
                if (lexical.macroMark(c, p, u.prefix)) |d| root = c.home(d).table.root;
            }
            if (prefix.len == 0 and start == .scope) start = c.useStart(.{ .buffer = p.buffer, .node = u.prefix });
        }
        if (u.kind == .nested) {
            for (t.list(u.children)) |n| {
                try w.useTree(scope, .{ .buffer = p.buffer, .node = n }, vis, root, path, start, depth + 1, owner);
            }
        } else {
            var request: imports.Use = .{
                .scope = scope,
                .root = root,
                .path = path,
                .start = start,
                .glob = u.kind == .glob,
                .alias = if (u.rename.unwrap()) |tok| try c.hygienic(scope, p, tok) else try w.imported(scope, p, u),
                .vis = vis,
                .place = p,
                .token = t.token(p.node),
            };
            if (start == .scope and !request.glob and path.len == 1) {
                const textual = w.lookup(path[0]);
                if (textual) |d| request.textual = exported(c, d);
                try w.reexports.append(c.work, .{
                    .snapshot = c.current,
                    .scope = scope,
                    .name = path[0],
                    .use = @intCast(c.table.uses.items.len),
                    .textual = textual,
                });
            }
            request.declaration = owner;
            if (c.options.rust_version != null) request.route = try c.work.alloc(Def, path.len);
            try c.table.add(request);
        }
    }

    fn exported(c: *const Crate, d: Def) imports.Binding {
        return .{
            .def = d,
            .vis = if (c.metadata.items[d.index].macro_export) .public else .{ .restricted = c.table.root },
        };
    }

    /// Gives the imports the macros that calls made since the last look.
    fn reexport(w: *Walk) !void {
        const c = w.c;
        if (w.seen == c.emitted.added) return;
        w.seen = c.emitted.added;
        for (w.reexports.items) |*r| {
            const d = c.emitted.lookup(c, r.scope, r.name, r.snapshot, r.textual) orelse continue;
            if (r.textual == d) continue;
            r.textual = d;
            try c.table.emitted(r.use, exported(c, d));
        }
    }

    /// What an import without `as` binds, where that is not its last word.
    fn imported(w: *Walk, scope: Def, p: Place, u: @FieldType(tree.Node, "use_tree")) !?Symbol {
        if (u.kind == .glob or u.prefix == .none) return null;
        const t = w.c.ast(p.buffer);
        const segments = t.list(t.as(.path, u.prefix).segments);
        if (segments.len == 0) return null;
        const last = t.token(segments[segments.len - 1]);
        const marked = try w.c.hygienic(scope, p, last);
        return if (marked == w.c.symbol(p, last)) null else marked;
    }

    pub fn derived(w: *Walk, scope: Def, at: Place, tokens: @import("../syntax/tokens.zig").Tokens) !void {
        try w.output(.{ .parent = scope, .scope = scope, .dir = Dir.root(w.c.options.file) }, at, tokens);
    }

    /// Whether the call at `p` is beyond the recursion limit, which is reported. To ask before the call is queued or
    /// expanded: a procedural macro runs code of the user, and a builtin one keeps what it knows under the number of
    /// the buffer that its tokens will make.
    fn tooDeep(w: *Walk, ctx: Context, p: Place) !bool {
        if (ctx.macro_depth < recursion.ofCrate(w.c)) return false;
        // The body walk counts the same calls and reports the limit.
        if (!w.statementCall(ctx, p)) try w.c.fault(p, .recursion_limit, "item macro call");
        return true;
    }

    fn statementCall(w: *const Walk, ctx: Context, p: Place) bool {
        const tag = w.c.ast(p.buffer).tag(p.node);
        return w.statement(ctx) and (tag == .stmt_macro or tag == .item_macro_call);
    }

    fn output(w: *Walk, ctx: Context, p: Place, tokens: @import("../syntax/tokens.zig").Tokens) anyerror!void {
        const c = w.c;
        // `derived` starts at depth 0 and does not ask `tooDeep`: what the compiler derives is no call of the user.
        assert(ctx.macro_depth == 0 or ctx.macro_depth < recursion.ofCrate(c));
        const v = tt.index(c.work, c.symbols, tokens, @fromBackingInt(0)) catch |err|
            return c.fault(p, .syntax, @errorName(err));
        if (w.statementCall(ctx, p))
            return w.expanded(ctx, try c.parse(v, "", .{ .call = p }, .stmts));
        const kind = c.column(ctx.parent, .kind);
        const out = try c.parse(v, "", .{ .call = p }, switch (kind) {
            .trait => .trait_items,
            .impl => .impl_items,
            .foreign_mod => .foreign_items,
            else => .items,
        });
        const t = c.ast(out.buffer);
        if (t.tag(out.node) != .root) return c.fault(p, .gap, "item expansion root");
        try w.list(made(c, ctx, out.buffer), out.buffer, t.as(.root, out.node).items);
    }

    /// For the items that a call makes. The modules of an included file are beside it.
    fn made(c: *const Crate, ctx: Context, buffer: ids.Buffer) Context {
        var sub = ctx;
        sub.depth += 1;
        sub.macro_depth += 1;
        if (c.texts.get(buffer)) |file| sub.dir = Dir.root(file.file);
        return sub;
    }

    fn expanded(w: *Walk, ctx: Context, out: Place) anyerror!void {
        const c = w.c;
        if (c.ast(out.buffer).tag(out.node) != .block) return;
        try w.statements(made(c, ctx, out.buffer), out.buffer, c.ast(out.buffer).as(.block, out.node).stmts);
    }

    /// False if the input names a macro that is not known yet.
    fn expand(w: *Walk, call: Pending, d: Def) anyerror!bool {
        const c = w.c;
        const p = call.place;
        const x = bang(c, p);
        try c.record(.{ .buffer = p.buffer, .node = x.path }, .{ .res = .{ .def = d } });
        if (try c.macroPathRefused(p, x.path, d, false)) return true;
        if (c.expansion_only.expander != null and proc.of(c, d, .function)) {
            try w.calls.append(c.work, .{
                .snapshot = call.snapshot,
                .ctx = call.ctx,
                .call = try proc.function(c, d, p, x.args),
                .order = call.order,
            });
            return true;
        }
        const tokens = blk: {
            const previous = c.eager_discovery;
            c.eager_discovery = call.eager_discovery;
            defer c.eager_discovery = previous;
            break :blk invoke(c, d, p, x.args, call.ctx.scope) catch |err| {
                if (err == error.UnresolvedEagerMacro) return false;
                try rejected(c, d, p, err);
                return true;
            };
        };
        if (call.eager_discovery and w.boundary == Def.none) c.invalidateFound();
        var out_ctx = call.ctx;
        out_ctx.order = call.order;
        try w.output(out_ctx, p, tokens);
        return true;
    }

    /// Whether `macro` is a procedural derive that this build can run.
    pub fn derive(w: *Walk, d: Def, at: Place, macro: Def, site: @import("../syntax/tokens.zig").Tokens.Origin) !bool {
        try proc.claim(w.c, d, proc.helpersOf(w.c, macro) orelse return false);
        try w.queueDerive(d, at, macro, site);
        return true;
    }

    /// The call holds all it needs of `d`.
    pub fn queueDerive(
        w: *Walk,
        d: Def,
        at: Place,
        macro: Def,
        site: @import("../syntax/tokens.zig").Tokens.Origin,
    ) !void {
        const c = w.c;
        const scope = c.scope(d);
        const from = written(c, at.buffer);
        const ctx: Context = .{
            .parent = scope,
            .scope = scope,
            .dir = Dir.root(from.file),
            .macro_depth = from.depth,
        };
        if (try w.tooDeep(ctx, at)) return;
        const input = proc.deriveInput(c, d, at) catch |err| {
            if (err == error.OutOfMemory) return err;
            return c.fault(
                at,
                if (err == error.InvalidDeriveTarget) .invalid_attribute else .gap,
                try std.fmt.allocPrint(c.a, "{s}: {s}", .{ c.text(c.column(macro, .name)), @errorName(err) }),
            );
        };
        const parent = if (w.derive_order != 0) w.derive_order else w.item_orders.get(d) orelse 0;
        try w.calls.append(c.work, .{
            .snapshot = c.sites.items[d.index],
            .ctx = ctx,
            .call = .{
                .macro = macro,
                .kind = .derive,
                .at = at,
                .site = site,
                .context = try proc.mark(c, macro),
                .input = input,
            },
            .order = try w.childOrder(parent),
        });
    }

    fn batch(w: *Walk) anyerror!void {
        const c = w.c;
        const x = c.expansion_only.expander.?;
        const queued = w.calls.items;
        assert(queued.len != 0);
        w.calls = .empty;
        // Restore AST encounter order when imported or function-like calls resolved after immediate attributes.
        mem.sort(Queued, queued, w.orders.items, struct {
            fn less(orders: []const OrderNode, a: Queued, b: Queued) bool {
                return orderLess(orders, a.order, b.order);
            }
        }.less);
        for (queued[1..], queued[0 .. queued.len - 1]) |cur, prev| {
            assert(orderLess(w.orders.items, prev.order, cur.order));
        }
        const calls = try c.work.alloc(proc.Call, queued.len);
        for (calls, queued) |*call, q| call.* = q.call;
        const answers = try c.work.alloc(proc.Answer, queued.len);
        try x.run(x.context, c, calls, answers);
        for (queued, answers) |q, answer| {
            const tokens = try proc.accept(c, q.call, answer) orelse continue;
            const saved = c.current.parent;
            defer c.current.parent = saved;
            try c.reopen(q.snapshot);
            var out_ctx = q.ctx;
            out_ctx.order = q.order;
            try w.output(out_ctx, q.call.at, tokens);
        }
    }
};

fn checked(c: *Crate, d: Def, p: Place, args: tree.Range, scope: Def) !?@import("../syntax/tokens.zig").Tokens {
    if (c.expansion_only.expander) |x| if (proc.of(c, d, .function)) return proc.single(c, x, d, p, args);
    return invoke(c, d, p, args, scope) catch |err| {
        try rejected(c, d, p, err);
        return null;
    };
}

fn rejected(c: *Crate, d: Def, p: Place, err: anyerror) !void {
    if (err == error.OutOfMemory) return err;
    if (err == error.BuiltinReported) return;
    try c.fault(p, switch (err) {
        error.Ambiguous => .ambiguous,
        error.NoRuleMatched => .no_rule_matched,
        error.InvalidCfg => .malformed_attribute,
        error.CfgArguments => .attribute_arguments,
        error.CfgCount => .attribute_count,
        else => .gap,
    }, try std.fmt.allocPrint(c.a, "{s}: {s}", .{ c.text(c.column(d, .name)), @errorName(err) }));
}

const invoke = lexical.invoke;
pub const declarative = lexical.declarative;
const lexical = @import("builtin/scope.zig");
pub const definition = lexical.definition;
const isOpaque = lexical.isOpaque;
pub const transparency = lexical.transparency;
pub const opaqueMark = lexical.opaqueMark;
const macroPath = lexical.macroPath;
pub const bangPath = lexical.bangPath;
pub const markedPath = lexical.markedPath;

/// No parameter has this name.
pub fn reserved(lifetime: []const u8) bool {
    return mem.eql(u8, lifetime, "'static") or mem.eql(u8, lifetime, "'_");
}

/// Whether the generic parameter at `p` has the name of `other` to its writer too: an opaque macro's own names are
/// apart.
fn oneName(c: *Crate, other: Def, p: Place) bool {
    var marks: [2]?Def = undefined;
    for (&marks, [_]Place{ c.row(other).place, p }) |*mark, at| {
        const t = c.ast(at.buffer);
        const token = switch (t.get(at.node)) {
            inline .param_lifetime, .param_type, .param_const => |x| x.name,
            else => unreachable,
        };
        const from = definition(c, c.view(at.buffer).tokens.context(@backingInt(token)));
        mark.* = if (opaqueMark(c, from)) from else null;
    }
    return marks[0] == marks[1];
}

pub fn expandBody(
    c: *Crate,
    owner: Def,
    local: ?Def,
    p: Place,
    n: tree.Index,
    args: tree.Range,
    kind: @import("../syntax/entry.zig").Entry,
) !void {
    const t = c.ast(p.buffer);
    const path = Place{ .buffer = p.buffer, .node = n };
    const q = t.as(.path, n);
    if (q.segments.len == 0) return c.fault(p, .syntax, "empty macro path");
    var small: [16]Symbol = undefined;
    const seg = c.segments(path, if (q.segments.len <= small.len) &small else try c.a.alloc(Symbol, q.segments.len));
    const tokens = c.proc(p) orelse blk: {
        var target: ?Def = if (seg.len == 1 and q.global == .no and !isOpaque(c, p, n))
            local orelse c.textual(owner, seg[0])
        else
            null;
        if (target == null) {
            if (macroPath(c, c.scope(owner), p, n, seg, c.start(path))) |r| {
                if (r.unresolved == 0) target = r.res.def;
            } else if (c.options.edition == .blaze2027 and c.start(path) == .scope and !isOpaque(c, p, n)) {
                if (try c.foundMacro(c.scope(owner), seg, p, .call)) |r| {
                    if (r == .err) return c.record(path, .{ .res = .err });
                    target = r.def;
                }
            }
        }
        const d = target orelse {
            try c.record(path, .{ .res = .err });
            return c.fault(p, .unresolved_macro, c.text(seg[seg.len - 1]));
        };
        try c.record(path, .{ .res = .{ .def = d } });
        if (try c.macroPathRefused(p, n, d, false)) return;
        break :blk try checked(c, d, p, args, owner) orelse return;
    };
    const v = tt.index(c.work, c.symbols, tokens, @fromBackingInt(0)) catch |err|
        return c.fault(p, .syntax, @errorName(err));
    _ = try c.parse(v, "", .{ .call = p }, kind);
}

test "rust.names a call beyond the recursion limit leaves nothing to the next one" {
    const t = std.testing;
    const names = @import("crate.zig");
    const Str = []const u8;
    const fixture = struct {
        threadlocal var source: Str = "";

        fn read(_: mem.Allocator, file: Str) !Str {
            return if (mem.eql(u8, file, "lib.rs")) source else "include!(\"again.rs\");";
        }
    };
    const include =
        \\#![no_core] #![recursion_limit="4"] #[rustc_builtin_macro] macro_rules! include {()=>{}}
        \\include!("again.rs");
        \\
    ;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    for ([_]struct { Str, []const defs.Code }{
        .{ include, &.{.recursion_limit} },
        .{ include ++ "macro_rules! item { () => { pub fn f() {} } } item!();", &.{.recursion_limit} },
        .{
            \\#![no_core] #![recursion_limit="4"]
            \\#[lang="Option"] pub enum Option<T> { #[lang="None"] None, #[lang="Some"] Some(T) }
            \\#[rustc_builtin_macro] macro_rules! option_env {()=>{}} macro_rules! last { () => { option_env!("X"); } }
            \\macro_rules! a { () => { b!(); } } macro_rules! b { () => { c!(); } } macro_rules! c { () => { last!(); } }
            \\macro_rules! next { () => { absent } }
            \\a!(); pub fn f() { let _ = next!(); }
            ,
            &.{ .recursion_limit, .unresolved_path },
        },
    }) |case| {
        fixture.source, const codes = case;
        errdefer std.debug.print("{s}\n", .{fixture.source});
        const symbols = try a.create(names.Symbols);
        try symbols.init(a);
        const c = try names.build(a, .{
            .symbols = symbols,
            .id = @fromBackingInt(0),
            .name = "demo",
            .file = "lib.rs",
            .read = fixture.read,
            .edition = .rust2024,
        });
        try t.expectEqual(codes.len, c.faults().len);
        for (codes, c.faults()) |code, fault| try t.expectEqual(code, fault.code);
        var texts = c.texts.keyIterator();
        while (texts.next()) |buffer| try t.expect(c.sources()[@backingInt(buffer.*)].tokens.starts != null);
    }
}

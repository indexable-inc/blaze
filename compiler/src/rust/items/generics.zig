//! Generic parameter numbering and function lifetime classification.
const std = @import("std");
const IdMap = @import("../map.zig").Map;
const ids = @import("../ids.zig");
const tree = @import("../syntax/tree.zig");
const ty = @import("../types/ty.zig");
const query = @import("../types/query.zig");
const lowering = @import("lower.zig");
const Context = @import("context.zig").Context;
const G = query.Generics;
const E = query.Error;
const Def = ids.Def;
const testing = std.testing;
const ArrayList = std.ArrayList;

fn inherits(q: anytype, d: Def) bool {
    return switch (q.kind(d)) {
        .assoc_fn,
        .assoc_type,
        .assoc_const,
        .field,
        .constructor,
        .variant,
        .opaque_type,
        .closure,
        .param_impl,
        .param_lifetime,
        .param_const,
        .param_type,
        => true,
        // A discriminant can name no parameter: each variant has one number for all arguments of the enum.
        .anon_const => if (q.parent(d)) |p| q.kind(p) != .variant else true,
        .module,
        .struct_,
        .union_,
        .enum_,
        .trait,
        .trait_alias,
        .type_alias,
        .foreign_type,
        .impl,
        .fn_,
        .const_,
        .static,
        .use,
        .extern_crate,
        .foreign_mod,
        .global_asm,
        .macro,
        => false,
    };
}

/// The parameters that a constant in the default of `d` can name.
fn before(q: anytype, d: Def) E!G {
    const all = try q.generics(q.parent(d) orelse return q.fail(d, "generic owner"));
    return .{
        .parent = all.parent,
        .start = all.start,
        .own = all.own[0 .. indexOf(all, d) orelse return q.fail(d, "generic parameter")],
        .has_self = all.has_self,
        .late_regions = 0,
    };
}

pub fn generics(q: anytype, d: Def) E!G {
    // The parameter's own bounds can name each parameter. Only its default cannot.
    if (q.kind(d) == .anon_const) {
        if (q.parent(d)) |p| if (q.kind(p) == .param_type or q.kind(p) == .param_const) return before(q, p);
    }
    const parent = if (inherits(q, d)) try q.generics(q.parent(d) orelse return q.fail(d, "generic owner")) else null;
    const has_self = q.kind(d) == .trait or q.kind(d) == .trait_alias;
    var g: G = .{
        .parent = parent,
        .start = if (parent) |p| p.count() else 0,
        .has_self = has_self or (parent != null and parent.?.has_self),
        .late_regions = 0,
        .own = &.{},
    };
    // Inherited definitions can share their parent's syntax node, e.g. constructors.
    const fun = q.kind(d) == .fn_ or q.kind(d) == .assoc_fn;
    switch (q.kind(d)) {
        .trait,
        .trait_alias,
        .fn_,
        .assoc_fn,
        .assoc_type,
        .assoc_const,
        .const_,
        .impl,
        .type_alias,
        .struct_,
        .union_,
        .enum_,
        => {},
        else => return g,
    }
    var count: usize = @intFromBool(has_self);
    var lifetimes: u32 = 0;
    for (q.children(d)) |child| switch (q.kind(child)) {
        .param_type, .param_const, .param_impl => count += 1,
        .param_lifetime => {
            count += 1;
            lifetimes += 1;
        },
        else => {},
    };
    var starts: ArrayList(u32) = .empty;
    defer starts.deinit(q.a);
    const elided: u32 = if (q.kind(d) == .impl)
        try implRegions(q, d)
    else if (fun and q.node(d).item_fn.flags.suspends())
        try argumentRegions(q, d, &starts)
    else
        @intFromBool(lifetimes == 0 and fieldElision(q, d));
    count += elided;
    var holes = Uses(@TypeOf(q)).init(q, d);
    defer holes.anonymous.deinit(q.a);
    defer holes.dependent.deinit(q.a);
    if ((fun or q.kind(d) == .impl) and try q.anonParams(d)) {
        try holes.header(.anonymous);
        count += holes.anonymous.items.len;
    }
    if (count == 0) return g;
    var uses: Uses(@TypeOf(q)) = .{ .worker = q, .owner = d };
    defer uses.spill.deinit(q.a);
    if (fun and lifetimes != 0) try uses.classify(q, d, lifetimes);
    const params = try q.a.alloc(G.Param, count);
    // An impl has no signature binder, and the bounds of an async fn's `impl Trait`
    // arguments are outside it. Each elision instead introduces
    // a distinct early parameter. Fields share one such parameter.
    @memset(params[0..elided], .{ .name = .empty, .def = d, .sort = .region, .synthetic = true });
    var len: usize = elided;
    if (has_self) {
        params[0] = .{ .name = try q.symbol("Self"), .def = d, .sort = .ty };
        len = 1;
    }
    var defaults = false;
    var argument_starts: []const u32 = if (elided != 0) starts.items else &.{};
    for (q.children(d)) |child| {
        const kind = q.kind(child);
        const sort: ty.Sort = switch (kind) {
            .param_lifetime => blk: {
                if (fun and (uses.get(q.name(child)) orelse return q.fail(child, "unclassified lifetime")).late()) {
                    g.late_regions += 1;
                    continue;
                }
                break :blk .region;
            },
            .param_type => blk: {
                defaults = defaults or q.node(child).param_type.default != .none;
                break :blk .ty;
            },
            .param_const => blk: {
                defaults = defaults or q.node(child).param_const.default != .none;
                break :blk .const_;
            },
            .param_impl => .ty,
            else => continue,
        };
        params[len] = .{ .name = q.name(child), .def = child, .sort = sort, .synthetic = kind == .param_impl };
        if (kind == .param_impl and argument_starts.len != 0) {
            params[len].region_start = argument_starts[0];
            argument_starts = argument_starts[1..];
        }
        len += 1;
    }
    std.debug.assert(argument_starts.len == 0);
    if (defaults) {
        // A default can reference the prefix without asking for its own unfinished query.
        var c: Context = .{ .generics = &g, .named = true };
        for (params[0..len], 0..) |*p, i| {
            g.own = params[0..i];
            switch (q.node(p.def)) {
                .param_type => |x| if (x.default.unwrap()) |n| {
                    p.default = .of(.ty, try lowering.lower(q, d, &c, n));
                },
                .param_const => |x| if (x.default.unwrap()) |n| {
                    const expected = try lowering.lower(q, d, &c, x.ty);
                    p.default = .of(.const_, try lowering.constant(q, d, &c, n, expected));
                },
                else => {},
            }
        }
    }
    @memcpy(params[len..][0..holes.anonymous.items.len], holes.anonymous.items);
    g.own = params[0 .. len + holes.anonymous.items.len];
    // The type of a const slot can name an earlier placeholder. Number
    // them all before instantiating that type in the receiving header.
    for (holes.dependent.items) |dep| {
        const p = &params[len + dep.index];
        const saved = q.expansion;
        defer q.expansion = saved;
        q.expansion = .{ .owner = d, .depth = q.stack.items.len, .buffer = p.hole.?.buffer };
        var ctx: Context = .{ .generics = &g, .input = fun, .regions = g.late_regions };
        const paths = @import("paths.zig");
        const target = try q.generics(dep.target);
        const prefix = if (target.has_self)
            try q.types.list(&.{.of(.ty, if (fun) .err else try lowering.lower(q, d, &ctx, q.node(d).item_impl.self))})
        else
            ty.Term.no_args;
        const actual = try paths.args(q, d, &ctx, dep.target, dep.args, prefix);
        p.const_ty = try paths.subst(q, d, p.const_ty.?, actual);
        if (q.types.flags(p.const_ty.?).has_err) return q.fail(d, "E0770");
    }
    return g;
}

pub fn identity(q: anytype, d: Def) E!ty.List {
    return parameters(q, try q.generics(d));
}

pub fn parameters(q: anytype, own: *const G) E!ty.List {
    var g = own;
    const count = g.count();
    if (count == 0) return .no_args;
    var buf: [16]ty.Arg = undefined;
    const args = if (count <= buf.len) buf[0..count] else try q.a.alloc(ty.Arg, count);
    defer if (count > buf.len) q.a.free(args);
    while (true) {
        for (g.own, g.start..) |p, i| args[i] = .of(p.sort, try p.term(q.types, @intCast(i)));
        g = g.parent orelse break;
    }
    return q.types.list(args);
}

// Parents precede children and children are in definition order.
fn indexOf(g: *const G, d: Def) ?u32 {
    var lo: usize = 0;
    var hi = g.own.len;
    while (lo < hi) {
        const mid = lo + (hi - lo) / 2;
        const id = g.own[mid].def;
        if (g.own[mid].hole != null) {
            hi = mid;
        } else if (id == d) return @intCast(mid) else if (id.raw() < d.raw()) lo = mid + 1 else hi = mid;
    }
    return null;
}

pub fn lookup(q: anytype, start: *const G, d: Def) E!?ty.Term {
    var g = start;
    while (true) {
        if (indexOf(g, d)) |i| return try g.own[i].term(q.types, g.start + i);
        g = g.parent orelse return null;
    }
}

pub fn lateIndex(q: anytype, d: Def, name: ids.Symbol) E!?u32 {
    const g = try q.generics(d);
    if (g.late_regions == 0) return null;
    var index: u32 = 0;
    for (q.children(d)) |child| {
        if (q.kind(child) != .param_lifetime or indexOf(g, child) != null) continue;
        if (q.name(child) == name) return index;
        index += 1;
    }
    return null;
}

pub fn param(q: anytype, d: Def) E!ty.Term {
    const owner = switch (q.kind(d)) {
        // Self is available even while lowering the trait's own defaults.
        .trait, .trait_alias => return q.types.make(.{ .param = .{ .index = 0, .name = try q.symbol("Self") } }),
        else => q.parent(d) orelse return q.fail(d, "orphan generic parameter"),
    };
    if (try lookup(q, try q.generics(owner), d)) |t| return t;
    if (q.kind(d) == .param_lifetime) {
        if (try lateIndex(q, owner, q.name(d))) |i| return q.types.make(.{ .re_bound = .{ .depth = 0, .index = i } });
    }
    return q.fail(d, "unknown generic parameter");
}

const Use = struct {
    input: bool = false,
    output: bool = false,
    predicate: bool = false,

    fn late(self: Use) bool {
        return !self.predicate and (self.input or !self.output);
    }
};

pub fn implSelfRegions(q: anytype, d: Def) u32 {
    var uses = Uses(@TypeOf(q)).init(q, d);
    uses.walk(q.node(d).item_impl.self, .header);
    return uses.elided;
}

fn argumentRegions(q: anytype, d: Def, starts: *ArrayList(u32)) E!u32 {
    var elided: u32 = 0;
    for (q.children(d)) |child| {
        if (q.kind(child) != .param_impl) continue;
        try starts.append(q.a, elided);
        var uses = Uses(@TypeOf(q)).init(q, child);
        uses.list(q.node(child).ty_impl.bounds, .header);
        elided +|= uses.elided;
        if (elided > 1 << 21) return q.fail(d, "argument lifetime count");
    }
    return elided;
}

fn implRegions(q: anytype, d: Def) E!u32 {
    var uses = Uses(@TypeOf(q)).init(q, d);
    const header = q.node(d).item_impl;
    uses.walk(header.self, .header);
    uses.walk(header.trait, .header);
    if (uses.elided > 1 << 21) return q.fail(d, "impl lifetime count");
    return uses.elided;
}

/// A result counts omitted path arguments too. A field must show its borrow
/// locally: probing the target here would recurse for mutually recursive types.
pub fn leavesOut(q: anytype, d: Def, n: tree.Index) bool {
    var uses = Uses(@TypeOf(q)).init(q, d);
    uses.walk(n, .result);
    return uses.elided != 0;
}

pub fn modes(q: anytype, d: Def) bool {
    const place = q.column(d, .place);
    const src = q.src(d, place);
    return @import("../edition.zig").enabled(.modes, src.tokens.editionAt(@backingInt(src.tree.token(place.node))));
}

pub fn fieldOwner(q: anytype, field: Def) E!?Def {
    const parent = q.parent(field) orelse return q.fail(field, "field without parent");
    const owner = if (q.kind(parent) == .variant)
        q.parent(parent) orelse return q.fail(field, "variant without parent")
    else
        parent;
    return if (modes(q, owner)) owner else null;
}

fn fieldElision(q: anytype, d: Def) bool {
    const k = q.kind(d);
    if (k != .struct_ and k != .union_ and k != .enum_) return false;
    if (!modes(q, d)) return false;
    if (k != .enum_) return fieldsLeaveOut(q, d);
    for (q.children(d)) |child| {
        if (q.kind(child) == .variant and fieldsLeaveOut(q, child)) return true;
    }
    return false;
}

fn fieldsLeaveOut(q: anytype, d: Def) bool {
    for (q.children(d)) |child| {
        if (q.kind(child) != .field) continue;
        var uses = Uses(@TypeOf(q)).init(q, child);
        uses.walk(q.node(child).field.ty, .storage);
        if (uses.elided != 0) return true;
    }
    return false;
}

/// How many lifetimes a path leaves out: every one or none. Reads only the declared
/// prefix to avoid a query cycle through the target's type defaults.
pub fn omitted(q: anytype, d: Def, n: tree.Index) u32 {
    const t = &q.source(d).tree;
    const segments = t.list(t.as(.path, n).segments);
    const r = q.path(d, n) orelse return 0;
    if (r.res != .def or r.unresolved >= segments.len) return 0;
    const target = r.res.def;
    switch (q.kind(target)) {
        .struct_, .union_, .enum_, .type_alias, .trait, .trait_alias, .assoc_type => {},
        else => return 0,
    }
    const args = t.as(.segment, segments[segments.len - r.unresolved - 1]).args;
    if (args != .none) {
        if (t.tag(args) != .angle_args) return 0;
        const supplied = t.list(t.as(.angle_args, args).args);
        if (supplied.len != 0 and t.tag(supplied[0]) == .lifetime) return 0;
    }
    var count: u32 = 0;
    for (q.children(target)) |child| {
        if (q.kind(child) != .param_lifetime) break;
        count +|= 1;
    }
    return if (count == 0 and fieldElision(q, target)) 1 else count;
}

pub fn projectionSources(q: anytype, d: Def, search: *@import("paths.zig").Search, subject: ty.Term) E!void {
    const k = q.kind(d);
    if (k != .fn_ and k != .assoc_fn and k != .impl and k != .trait and k != .trait_alias) return;
    var uses = Uses(@TypeOf(q)).init(q, d);
    uses.search = search;
    uses.subject = subject;
    try uses.header(.projection);
}

const Position = enum {
    projection,
    anonymous,
    input,
    output,
    predicate,
    header,
    storage,
    result,

    fn counting(pos: Position) bool {
        return pos == .header or pos == .result or pos == .storage;
    }
};

fn Uses(comptime Q: type) type {
    return struct {
        const Self = @This();
        worker: Q,
        owner: Def,
        elided: u32 = 0,
        anonymous: ArrayList(G.Param) = .empty,
        dependent: ArrayList(struct { index: usize, target: Def, args: tree.Index }) = .empty,
        search: ?*@import("paths.zig").Search = null,
        subject: ty.Term = .err,
        failure: ?E = null,
        small: [8]struct { name: ids.Symbol, value: Use } = undefined,
        len: usize = 0,
        spill: IdMap(ids.Symbol, Use) = .empty,
        text: @import("../syntax/tokens.zig").Tokens.Words = undefined,
        t: *const tree.Tree = undefined,

        fn init(q: Q, d: Def) Self {
            const src = q.source(d);
            return .{ .worker = q, .owner = d, .text = src.tokens.text, .t = &src.tree };
        }

        fn get(self: *Self, name: ids.Symbol) ?*Use {
            for (self.small[0..self.len]) |*slot| if (slot.name == name) return &slot.value;
            return self.spill.getPtr(name);
        }

        fn mark(self: *Self, tok: tree.Token, pos: Position) void {
            if (pos.counting()) {
                if (self.text.at(@backingInt(tok)) == @import("../symbols.zig").known("'_")) self.elided +|= 1;
                return;
            }
            const value = self.get(self.text.at(@backingInt(tok))) orelse return;
            switch (pos) {
                .input => value.input = true,
                .output => value.output = true,
                .predicate => value.predicate = true,
                .header, .result, .storage, .anonymous, .projection => return,
            }
        }

        fn classify(self: *Self, q: anytype, d: Def, count: u32) E!void {
            self.text = q.source(d).tokens.text;
            self.t = &q.source(d).tree;
            if (count > self.small.len) try self.spill.ensureTotalCapacity(q.a, count);
            for (q.children(d)) |child| {
                if (q.kind(child) != .param_lifetime) continue;
                const name = q.name(child);
                // Reading the names has refused a second one.
                if (self.get(name) != null) continue;
                if (count > self.small.len) self.spill.putAssumeCapacity(name, .{}) else {
                    self.small[self.len] = .{ .name = name, .value = .{} };
                    self.len += 1;
                }
            }
            const f = q.node(d).item_fn;
            self.walk(f.generics, .predicate);
            for (try q.active(d, f.params)) |n| self.walk(n, .input);
            self.walk(f.ret, .output);
            if (f.flags.suspends()) self.everyOutput();
        }

        /// The result captures each lifetime, so one that no input names is chosen by the caller.
        fn everyOutput(self: *Self) void {
            for (self.small[0..self.len]) |*slot| slot.value.output = true;
            var it = self.spill.iterator();
            while (it.next()) |slot| slot.value_ptr.output = true;
        }

        fn list(self: *Self, nodes: tree.List, pos: Position) void {
            for (self.t.list(nodes)) |n| self.walk(n, pos);
        }

        fn header(self: *Self, pos: Position) E!void {
            const q = self.worker;
            const d = self.owner;
            const item = q.node(d);
            if (item == .item_fn) {
                for (try q.active(d, item.item_fn.params)) |n| self.walk(n, pos);
                if (pos == .projection) self.walk(item.item_fn.ret, pos);
            } else if (item == .item_impl) {
                self.walk(item.item_impl.trait, pos);
                self.walk(item.item_impl.self, pos);
            } else {
                self.list(try @import("bounds.zig").traitBounds(q, d), pos);
            }
            if (self.failure) |err| return err;
        }

        fn expansion(self: *Self, n: tree.Index, pos: Position) void {
            const q = self.worker;
            const out = q.fact(self.owner, .shell).output(.{ .buffer = q.bufferOf(self.owner), .node = n }) orelse
                return;
            const saved = .{ q.expansion, self.text, self.t };
            defer q.expansion, self.text, self.t = saved;
            q.expansion = .{ .owner = self.owner, .depth = q.stack.items.len, .buffer = out.buffer };
            const src = q.source(self.owner);
            self.text = src.tokens.text;
            self.t = &src.tree;
            self.walk(out.node, pos);
        }

        fn addHole(self: *Self, n: tree.Index, expected: ?ty.Ty) void {
            const q = self.worker;
            self.anonymous.append(q.a, .{
                .name = @import("../symbols.zig").known("_"),
                .def = self.owner,
                .synthetic = true,
                .sort = if (expected == null) .ty else .const_,
                .const_ty = expected,
                .hole = .{ .buffer = q.bufferOf(self.owner), .node = n },
            }) catch |err| {
                self.failure = err;
            };
        }

        /// Read the declared slots only for a direct underscore. Asking for
        /// the full signature here would need the parameters being numbered.
        fn arguments(self: *Self, path: tree.Index, args: tree.Index) E!void {
            const q = self.worker;
            var slot: usize = 0;
            for (self.t.list(self.t.as(.angle_args, args).args)) |n| {
                if (self.t.tag(n) == .lifetime) continue;
                defer slot += 1;
                if (self.t.tag(n) != .ty_infer) {
                    self.walk(n, .anonymous);
                    continue;
                }
                var expected: ?ty.Ty = null;
                if (q.path(self.owner, path)) |r| {
                    if (r.res == .def) {
                        var index: usize = 0;
                        for (q.children(r.res.def)) |child| {
                            const k = q.kind(child);
                            if (k != .param_type and k != .param_const) continue;
                            if (index == slot) {
                                if (k == .param_const) {
                                    const declared = try q.typeOf(child);
                                    if (q.types.flags(declared).has_param) {
                                        try self.dependent.append(q.a, .{
                                            .index = self.anonymous.items.len,
                                            .target = r.res.def,
                                            .args = args,
                                        });
                                    }
                                    expected = declared;
                                }
                                break;
                            }
                            index += 1;
                        }
                    }
                }
                self.addHole(n, expected);
            }
        }

        fn walk(self: *Self, n: tree.Index, pos: Position) void {
            if (n == .none or self.failure != null) return;
            switch (self.t.get(n)) {
                .generics => |x| {
                    self.list(x.params, pos);
                    self.list(x.where_, pos);
                },
                .param_lifetime => |x| {
                    if (x.bounds.len != 0) self.mark(x.name, pos);
                    self.list(x.bounds, pos);
                },
                .param_type => |x| self.list(x.bounds, pos),
                .param_const => |x| self.walk(x.ty, pos),
                .where_bound => |x| {
                    self.walk(if (self.t.fieldBinder(x)) |field| field.container else x.ty, pos);
                    self.list(x.bounds, pos);
                },
                .where_outlives => |x| {
                    self.mark(x.lifetime, pos);
                    self.list(x.bounds, pos);
                },
                .bound_outlives => |x| self.mark(x.lifetime, pos),
                .bound_trait => |x| self.walk(x.path, pos),
                .bound_use => |x| self.list(x.args, pos),
                .lifetime => self.mark(self.t.token(n), pos),
                inline .field, .param => |x| self.walk(x.ty, pos),
                inline .param_self, .ty_ref => |x| {
                    if (x.lifetime.unwrap()) |tok| self.mark(tok, pos) else if (pos.counting()) {
                        self.elided +|= 1;
                    }
                    self.walk(x.ty, pos);
                },
                inline .ty_unsafe_binder, .ty_pattern, .ty_ptr, .ty_paren, .ty_maybe => |x| self.walk(x.ty, pos),
                .ty_infer => if (pos == .anonymous) self.addHole(n, null),
                .ty_slice => |x| self.walk(x.elem, pos),
                .ty_array => |x| {
                    self.walk(x.elem, pos);
                    if (pos == .anonymous and self.t.tag(x.len) == .expr_infer) self.addHole(x.len, .usize);
                },
                inline .ty_record, .ty_union, .ty_tuple => |x| self.list(x.elems, pos),
                .ty_fails => |x| {
                    self.walk(x.ok, pos);
                    self.walk(x.err, pos);
                },
                .ty_dyn => |x| self.list(x.bounds, pos),
                .ty_impl => |x| switch (pos) {
                    .result, .storage => self.list(x.bounds, pos),
                    .header, .anonymous, .projection => {}, // an argument of its own
                    .input => self.list(x.bounds, .predicate),
                    .predicate => self.list(x.bounds, pos),
                    .output => {
                        self.list(x.bounds, pos);
                        for (self.t.list(x.bounds)) |b| {
                            if (self.t.tag(b) == .bound_use) break;
                        } else if (lowering.capturesAll(self.worker, self.owner, self.worker.source(self.owner), n)) {
                            self.everyOutput();
                        }
                    },
                },
                .ty_macro => self.expansion(n, pos),
                .ty_path => |x| self.walk(x.path, pos),
                .path => |x| {
                    if (self.search) |s| s.source(self.worker, self.owner, n, self.subject) catch |err| {
                        self.failure = err;
                        return;
                    };
                    // A projection in an input type, `Self::Item<'a>` too, cannot constrain its arguments.
                    if (pos == .input and
                        (x.qself != .none or (if (self.worker.path(self.owner, n)) |r| r.unresolved != 0 else false)))
                    {
                        return;
                    }
                    self.walk(x.qself, pos);
                    const segments = self.t.list(x.segments);
                    if (pos == .anonymous) {
                        for (segments) |seg| {
                            const a = self.t.as(.segment, seg).args;
                            if (a == .none) continue;
                            if (self.t.tag(a) == .angle_args) {
                                self.arguments(n, a) catch |err| {
                                    self.failure = err;
                                };
                            } else self.walk(a, pos);
                        }
                        return;
                    }
                    if (pos == .header or pos == .result) self.elided +|= omitted(self.worker, self.owner, n);
                    if (pos == .input and segments.len != 0) {
                        self.walk(segments[segments.len - 1], pos);
                    } else {
                        self.list(x.segments, pos);
                    }
                },
                .segment => |x| self.walk(x.args, pos),
                .angle_args => |x| self.list(x.args, pos),
                .assoc_eq => |x| {
                    self.walk(x.args, pos);
                    self.walk(x.value, pos);
                },
                .assoc_bound => |x| {
                    self.walk(x.args, pos);
                    self.list(x.bounds, pos);
                },
                .paren_args => |x| {
                    if (pos.counting()) return;
                    self.list(x.inputs, pos);
                    self.walk(x.output, pos);
                },
                .ty_fn => |x| {
                    if (pos.counting()) return;
                    self.list(x.params, pos);
                    self.walk(x.ret, pos);
                },
                else => {},
            }
        }
    };
}

test "rust.items slots of unnamed lifetimes in nested impl paths" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const fixture = @import("fixture.zig");
    const symbols = try a.create(@import("../symbols.zig").Symbols);
    try symbols.init(a);
    const global = try a.create(ty.Global);
    try global.init(a);
    const crate = try fixture.parse(a, symbols,
        \\trait A<T> {}
        \\struct S<'a, 'b, T>(&'a T, &'b T);
        \\impl A<S<'_, '_, u8>> for S<'_, '_, &u8> {}
    );
    var db = try @import("mod.zig").Database(fixture.Crate).init(
        a,
        symbols,
        global,
        &.{&crate},
        &.{crate.count()},
        1,
        null,
    );
    var q = db.worker(a, 0);
    const d = crate.first(.impl);
    const g = try q.generics(d);
    try testing.expectEqual(5, g.count());
    const header = try q.impl(d);
    const self = q.types.items(q.types.field(header.self, .adt, .args));
    const tr = q.types.items(header.trait.?.args)[1].term();
    const args = q.types.items(q.types.field(tr, .adt, .args));
    try testing.expectEqual(0, q.types.field(self[0].term(), .re_param, .index));
    try testing.expectEqual(2, q.types.field(q.types.field(self[2].term(), .ref, .region), .re_param, .index));
    try testing.expectEqual(4, q.types.field(args[1].term(), .re_param, .index));
}

test "rust.items a lifetime that only a projection has is early, however the projection is written" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const fixture = @import("fixture.zig");
    const symbols = try a.create(@import("../symbols.zig").Symbols);
    try symbols.init(a);
    const global = try a.create(ty.Global);
    try global.init(a);
    const crate = try fixture.parse(a, symbols,
        \\trait F { type Out<'a>; fn short<'a>(x: Self::Out<'a>) -> Self::Out<'a>; fn long<'a>(x: <Self as F>::Out<'a>) -> &'a u8; fn plain<'a>(x: &'a u8, y: Self::Out<'a>) -> &'a u8; }
    );
    var db = try @import("mod.zig").Database(fixture.Crate).init(
        a,
        symbols,
        global,
        &.{&crate},
        &.{crate.count()},
        1,
        null,
    );
    var q = db.worker(a, 0);
    for ([_][]const u8{ "short", "long", "plain" }, [_]usize{ 1, 1, 0 }) |name, early| {
        const g = try q.generics(crate.named(name));
        try testing.expectEqual(early, g.own.len);
        try testing.expectEqual(1 - early, g.late_regions);
    }
}

test "rust.items hidden region precedes T even when the impl was written by a Rust macro" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const fixture = @import("fixture.zig");
    const symbols = try a.create(@import("../symbols.zig").Symbols);
    try symbols.init(a);
    const global = try a.create(ty.Global);
    try global.init(a);
    var crate = try fixture.parse(a, symbols,
        \\struct P<T>(&T);
        \\trait Tr {}
        \\impl Tr for P<u8> {}
    );
    const p = crate.named("P");
    const origins = try a.alloc(@import("../syntax/tokens.zig").Tokens.Origin, crate.source.tokens.tags.len);
    for (origins, 0..) |*origin, i| origin.* = .{
        .context = .root,
        .span = .{ .buffer = @fromBackingInt(0), .token = @intCast(i) },
        .edition = .rust2024,
    };
    origins[@backingInt(crate.source.tree.token(crate.row(p).place.node))].edition = .blaze2027;
    crate.source.tokens.origin = .{ .loose = origins };
    var db = try @import("mod.zig").Database(fixture.Crate).init(
        a,
        symbols,
        global,
        &.{&crate},
        &.{crate.count()},
        1,
        null,
    );
    var q = db.worker(a, 0);
    const g = try q.generics(p);
    try testing.expectEqual(2, g.count());
    try testing.expect(g.at(0).synthetic and g.at(0).sort == .region);
    const args = q.types.items(try q.identity(p));
    const ctor = try q.signature(crate.first(.constructor));
    const terms = q.types.items(q.types.field(ctor.sig, .sig, .tys));
    try testing.expectEqual(args[0].term(), q.types.field(terms[0].term(), .ref, .region));
    try testing.expectEqual(args[1].term(), q.types.field(terms[0].term(), .ref, .ty));
    try testing.expectEqual(try q.typeOf(p), terms[1].term());
    const ways = try @import("../types/variance.zig").of(a, q.types, &q, try q.memory(), p);
    try testing.expect(ways.at(0) == .co and ways.at(1) == .co);
    const bounds = try q.inferredOutlives(p);
    try testing.expectEqual(1, bounds.len);
    try testing.expectEqual(
        try @import("../types/outlives.zig").predicate(q.types, args[1].term(), args[0].term()),
        bounds[0],
    );
    const header = try q.impl(crate.first(.impl));
    const actual = q.types.items(q.types.field(header.self, .adt, .args));
    try testing.expectEqual(args[0].term(), actual[0].term());
}

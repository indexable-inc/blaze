//! What each body of a crate says by itself: the types that its source leaves out, what it moves and ends and where,
//! its unsafe parts and the foreign functions it names. It also finds the items whose names only types explain.
const table = @import("fact.zig");
const std = @import("std");
const ids = @import("../ids.zig");
const ty = @import("../types/ty.zig");
const types = @import("../types/mod.zig");
const g = @import("../flow/graph.zig");
const flows = @import("../flow/mod.zig");
const hir = @import("../body/hir.zig");
const typed = @import("../body/typed.zig");
const stored = @import("../body/stored.zig");
pub const hasBody = @import("../check.zig").hasBody;
const outline = @import("outline.zig");
const Uses = @import("uses.zig").Uses;
const effects = @import("../mono/effects/reach.zig");
const editions = @import("../body/written.zig");
const Certain = @import("../mono/effects/certain.zig").Certain;
const lifetimes = @import("lifetimes.zig");
const symbols = @import("../mono/effects/symbols.zig");
const glue = @import("../mono/glue.zig");
const id = @import("id.zig");
const keep = @import("keep.zig");
const Keep = keep.Keep;
const Item = keep.Item;
const Node = effects.Node;
const Database = @import("../session.zig").Database;
const Def = ids.Def;
const A = std.mem.Allocator;
const S = []const u8;
const ArrayList = std.ArrayList;
const fmt = std.fmt;

pub const Claim = struct {
    pub const Kind = enum { requires, ensures, law, no_overflow, no_panic, ends, no_allocation, touches_only, sound };
    kind: Kind,
    at: ?[2]u32 = null,
    clause: ?u32 = null,
    assumes: ?[]const u32 = null,
    allowed: ?[]const S = null,
    site: ?S = null,
    declaration: ?S = null,
    state: flows.contracts.Finding.State = .open,
    rank: ?usize = null,
    dependents: ?usize = null,
    proof: ?S = null,
    samples: ?u32 = null,
    seed: ?u32 = null,
    call: ?S = null,

    fn decide(c: *Claim, f: flows.contracts.Finding, assumptions: []const u32) void {
        c.state = f.state();
        if (assumptions.len != 0) c.assumes = assumptions;
        if (f.proof) |method| c.proof = @tagName(method);
        if (c.state == .tested) {
            c.samples = f.tried;
            c.seed = f.seed;
        }
        if (c.state == .broken) c.call = f.call;
    }
};

pub const Name = enum {
    type,
    move,
    drop,
    foreign,
    unsafe,
    panics,
    allocates,
    blocks,
    reaches,
    lifetime,
    named_arguments,
    /// The harness runs it. Only in a crate that has one.
    @"test",

    /// The kinds of which a fact that is not there says something.
    pub fn known(harness: bool) []const Name {
        const all = std.enums.values(Name);
        return if (harness) all else all[0 .. all.len - 1];
    }
};

pub const Fact = struct {
    owner: u32,
    name: Name,
    at: ?[2]u32,
    value: S,
    /// The item that is the reason, or a short cause.
    why: S = "",
    /// Whether it is derived. Else it could be so.
    known: bool = true,
    /// Facts at one place keep the order in which the program meets them.
    turn: u32,

    pub fn before(_: void, x: Fact, y: Fact) bool {
        if (x.owner != y.owner) return x.owner < y.owner;
        const l = if (x.at) |p| p[0] else 0;
        const r = if (y.at) |p| p[0] else 0;
        return if (l != r) l < r else x.turn < y.turn;
    }
};

/// What a fact says, or the item whose name says it.
const Text = union(enum) { text: S, item: Def };
const nothing: Text = .{ .text = "" };

/// What a body adds to the records. A token counts from the first of its item.
const Row = union(enum) {
    fact: struct {
        owner: Item,
        name: Name,
        token: ?u32,
        value: Text,
        why: Text = nothing,
        known: bool = true,
        /// One place can be on several ways through a body.
        once: bool = false,
    },
    /// What a body calls at a place, or ends there. Without a function nobody knows what it is.
    call: struct { owner: Item, token: ?u32, site: ?table.Place = null, node: ?Node, why: Text },
    uses: struct { owner: Item, hidden: bool, target: Def },
    word: struct { owner: Item, token: u32, means: Def, shorthand: bool },
    unread: struct { owner: Item, why: S },
    automatic: struct { owner: Item, total: bool, allowed: []const S },
    detail: struct { owner: Item, place: table.Place, value: table.Value },
};

pub const Bodies = struct {
    const Call = struct { owner: u32, at: ?[2]u32, site: ?table.Place, node: ?u32, why: S };

    a: A,
    o: *outline.Outline,
    uses: *Uses,
    q: *Database.Worker,
    ts: ty.Types,
    effects: effects.Effects,
    calls: ArrayList(Call) = .empty,
    facts: ArrayList(Fact) = .empty,
    claims: []ArrayList(Claim),
    keep: ?*Keep,
    request: ?table.Request,
    result: *ArrayList(table.Row),
    ordinals: std.AutoHashMapUnmanaged(struct { owner: u32, place: table.Place, kind: table.Kind }, u32) = .empty,
    /// Of what is read now.
    rows: ArrayList(Row) = .empty,
    /// It has a place that only this run knows.
    loose: bool = false,
    said: @import("../map.zig").Map(u128, void) = .empty,

    /// Reads every body of the crate, one after the other, but for those that an earlier run says the same of. `a`
    /// keeps the facts.
    pub fn of(
        a: A,
        backing: A,
        db: *Database,
        uses: *Uses,
        kept: ?*Keep,
        claims: []ArrayList(Claim),
        request: ?table.Request,
        result: *ArrayList(table.Row),
    ) ![]Fact {
        const o = uses.o;
        const c = o.c;
        var q = db.worker(a, 0);
        q.query_scratch = backing;
        defer stored.release(&q);
        var local: ty.Types.Local = undefined;
        try local.init(backing);
        defer local.deinit();
        var scratch: std.heap.ArenaAllocator = .init(backing);
        defer scratch.deinit();
        var cache: flows.Cache = .{};
        const ts: ty.Types = .{ .global = db.types.global, .local = &local };
        if (kept) |k| {
            cache.sources = try .create(a, .small);
            k.ts = ts;
            k.walk.ts = ts;
            q.reads = k.reads;
        }
        var b: Bodies = .{
            .a = a,
            .claims = claims,
            .o = o,
            .uses = uses,
            .q = &q,
            .ts = ts,
            .keep = kept,
            .request = request,
            .result = result,
            .effects = .{ .a = a, .q = &q, .ts = ts, .cache = &cache, .keep = if (kept) |k| k.memo() else null },
        };
        q.current = c.options.id;
        q.buildWholeIndex() catch |err| switch (err) {
            error.OutOfMemory => return err,
            // Each body that needs what is missing says so.
            else => {},
        };
        if (request == null) try @import("associated.zig").all(&q, uses);
        for (c.rows.items(.kind), 0..) |kind, i| {
            const d = try Def.init(c.options.id, @intCast(i));
            _ = scratch.reset(.{ .retain_with_limit = @import("../../fast/arena.zig").scratch_kept });
            if (request) |r| {
                if (r.kind != null and r.machine()) break;
                if (!hasBody(c, d, kind)) continue;
                if (r.definition) |name| if (!std.mem.eql(u8, name, o.definitions[o.index(d)].id)) continue;
                try b.ask(.body, scratch.allocator(), &cache, d);
                continue;
            }
            switch (kind) {
                .struct_, .union_, .enum_ => if (o.by_def.contains(d) and @import("../items/generics.zig").modes(&q, d))
                    try b.ask(.head, scratch.allocator(), &cache, d),
                .fn_,
                .assoc_fn,
                .impl,
                .const_,
                .assoc_const,
                .static,
                .trait,
                .foreign_mod,
                => if (o.by_def.contains(d)) try b.ask(
                    .head,
                    scratch.allocator(),
                    &cache,
                    d,
                ),
                else => {},
            }
            if (hasBody(c, d, kind)) try b.ask(.body, scratch.allocator(), &cache, d);
        }
        try b.reach(try b.effects.finish(backing));
        if (request != null) return b.facts.items;
        for (c.tests) |d| {
            const ignored = @import("../names/stability.zig").attribute(c, d, "ignore") != null;
            try b.facts.append(a, .{
                .owner = o.index(d),
                .name = .@"test",
                .at = null,
                .value = if (ignored) "ignore" else "",
                .turn = @intCast(b.facts.items.len),
            });
        }
        std.mem.sort(Fact, b.facts.items, {}, Fact.before);
        return b.facts.items;
    }

    fn ask(b: *Bodies, comptime what: keep.What, scratch: A, cache: *flows.Cache, d: Def) !void {
        const k = b.keep orelse {
            b.rows = .empty;
            try b.make(what, scratch, cache, d);
            return b.apply(b.rows.items);
        };
        const owner = b.o.index(d);
        // Where a macro gave it, what a person wrote is in the call.
        const outer = b.o.homes[@backingInt(b.o.c.column(d, .place).buffer)].outer;
        const around = [_]u32{
            owner,
            if (outer) |x| b.o.owner(x.buffer, @backingInt(b.o.c.ast(x.buffer).token(x.node))) else owner,
        };
        const list = around[0..if (around[0] == around[1]) 1 else 2];
        const name = k.key(what, d, b.request);
        if (try k.take([]const Row, name, list, &b.effects)) |rows| return b.apply(rows);
        b.rows = .empty;
        b.loose = false;
        k.reads.open();
        const failed = b.make(what, scratch, cache, d);
        const from = k.reads.close();
        try failed;
        const rows: []const Row = b.rows.items;
        try k.put([]const Row, what, name, if (b.loose) .faulty else from, list, b.effects.names.items, null, &rows);
        try b.apply(rows);
    }

    fn make(b: *Bodies, comptime what: keep.What, scratch: A, cache: *flows.Cache, d: Def) !void {
        switch (what) {
            .head => {
                const owner = b.o.by_def.get(d).?;
                lifetimes.of(b, owner, d) catch |err| switch (err) {
                    error.OutOfMemory => return error.OutOfMemory,
                    else => try b.unread(d, "head", @errorName(err)),
                };
                try b.hazard(owner, d);
                if (b.q.kind(d) == .impl) b.implementation(scratch, owner, d) catch |err| switch (err) {
                    error.OutOfMemory => return error.OutOfMemory,
                    else => try b.unread(d, "laws", @errorName(err)),
                };
            },
            .body => b.one(scratch, cache, d) catch |err| switch (err) {
                error.OutOfMemory => return error.OutOfMemory,
                else => try b.lost(d, @errorName(err)),
            },
            .call => comptime unreachable,
        }
    }

    /// Puts what a body says where it stands in this run.
    fn apply(b: *Bodies, rows: []const Row) !void {
        const o = b.o;
        for (rows) |*row| switch (row.*) {
            .fact => |x| {
                // A call supplies the evidence, the declaration owns the lint.
                if (x.name == .named_arguments) {
                    const callee_index = o.index(x.value.item);
                    const declaration = o.definitions[callee_index];
                    if (!o.isSource(declaration.place.buffer)) continue;
                    const token = declaration.extent.name.unwrap() orelse continue;
                    const key = (@as(u128, callee_index) << 64) | @backingInt(Name.named_arguments);
                    if ((try b.said.getOrPut(b.a, key)).found_existing) continue;
                    try b.facts.append(b.a, .{
                        .owner = callee_index,
                        .name = x.name,
                        .at = b.bytes(callee_index, @backingInt(token) - declaration.extent.first),
                        .value = "use named parameters",
                        .why = "a call passes a boolean or repeated literal type",
                        .turn = @intCast(b.facts.items.len),
                    });
                    continue;
                }
                const owner = @backingInt(x.owner);
                const value_text = try b.shown(x.value);
                const f: Fact = .{
                    .owner = owner,
                    .name = x.name,
                    .at = b.bytes(owner, x.token),
                    .value = value_text,
                    .why = try b.shown(x.why),
                    .known = x.known,
                    .turn = @intCast(b.facts.items.len),
                };
                if (x.once) {
                    var h: @import("../types/digest.zig").Quick = .{};
                    h.word(owner);
                    h.word(@backingInt(x.name));
                    h.word(x.token orelse std.math.maxInt(u32));
                    h.bytes(value_text);
                    if ((try b.said.getOrPut(b.a, h.end())).found_existing) continue;
                }
                try b.facts.append(b.a, f);
                if (f.name == .unsafe) {
                    try b.claims[owner].append(b.a, .{ .kind = .sound, .at = f.at, .site = f.value });
                }
            },
            .automatic => |x| {
                const list = &b.claims[@backingInt(x.owner)];
                for ([_]Claim.Kind{ .no_overflow, .no_panic, .ends, .no_allocation, .touches_only }) |kind| {
                    try list.append(b.a, .{
                        .kind = kind,
                        .allowed = if (kind == .touches_only) x.allowed else null,
                        .state = if (x.total) .proven else .open,
                        .proof = if (x.total) "total_scalar_term" else null,
                    });
                }
            },
            .call => |x| try b.calls.append(b.a, .{
                .owner = @backingInt(x.owner),
                .at = b.bytes(@backingInt(x.owner), x.token),
                .site = x.site,
                .node = if (x.node) |n| @backingInt(n) else null,
                .why = try b.shown(x.why),
            }),
            .uses => |x| try b.uses.add(@backingInt(x.owner), x.hidden, x.target),
            .word => |x| {
                const at = &o.definitions[@backingInt(x.owner)];
                const span: ids.Span = .{ .buffer = at.place.buffer, .token = at.extent.first + x.token };
                try b.uses.mark(span, if (x.means == Def.none) null else x.means, x.shorthand);
            },
            .detail => |x| try b.publish(@backingInt(x.owner), x.place, x.value),
            .unread => |x| try o.unread.append(b.a, .{ .id = o.definitions[@backingInt(x.owner)].id, .why = x.why }),
        };
    }

    fn publish(b: *Bodies, owner: u32, place: table.Place, v: table.Value) !void {
        const count = try b.ordinals.getOrPut(b.a, .{ .owner = owner, .place = place, .kind = v });
        if (!count.found_existing) count.value_ptr.* = 0;
        try b.result.append(b.a, .{
            .definition = b.o.definitions[owner].id,
            .place = place,
            .value = v,
            .ordinal = count.value_ptr.*,
        });
        count.value_ptr.* += 1;
    }

    fn site(b: *const Bodies, owner: u32, at: hir.Origin) table.Place {
        const root = b.o.definitions[owner].place;
        const node = if (root.buffer == at.place.buffer)
            at.place.node
        else
            (b.o.homes[@backingInt(at.place.buffer)].outer orelse return .{}).node;
        return .{
            .node = @as(i64, @backingInt(node)) - @backingInt(root.node),
            .token = b.position(owner, at.place.buffer, @backingInt(at.token)),
        };
    }

    fn detail(b: *Bodies, owner: u32, at: hir.Origin, v: table.Value) !void {
        try b.rows.append(b.a, .{ .detail = .{
            .owner = @fromBackingInt(owner),
            .place = b.site(owner, at),
            .value = v,
        } });
    }

    fn shown(b: *Bodies, x: Text) !S {
        return switch (x) {
            .text => |s| s,
            .item => |d| b.o.names.get(id.itemOf(b.o.c, d)),
        };
    }

    fn lost(b: *Bodies, d: Def, why: S) !void {
        return b.unread(d, "body", why);
    }

    fn unread(b: *Bodies, d: Def, part: S, why: S) !void {
        try b.rows.append(b.a, .{ .unread = .{
            .owner = @fromBackingInt(b.o.index(d)),
            .why = try fmt.allocPrint(b.a, "{s}: {s}", .{ part, why }),
        } });
    }

    /// The item around a token uses the one that `d` is a part of.
    fn target(b: *Bodies, buffer: ids.Buffer, token: u32, d: Def) !void {
        try b.rows.append(b.a, .{ .uses = .{
            .owner = @fromBackingInt(b.o.owner(buffer, token)),
            .hidden = b.o.hidden(buffer, token),
            .target = d,
        } });
    }

    fn meant(b: *Bodies, buffer: ids.Buffer, token: u32, d: ?Def, shorthand: bool) !void {
        const at = b.uses.identifier(buffer, token) orelse return;
        const owner = b.o.owner(at.buffer, at.token);
        const x = &b.o.definitions[owner];
        // In the file of a module that is declared in another one.
        if (x.place.buffer != at.buffer) {
            b.loose = true;
            return b.uses.mark(at, d, shorthand);
        }
        try b.rows.append(b.a, .{ .word = .{
            .owner = @fromBackingInt(owner),
            .token = at.token - x.extent.first,
            .means = d orelse .none,
            .shorthand = shorthand,
        } });
    }

    fn one(b: *Bodies, scratch: A, cache: *flows.Cache, d: Def) !void {
        const q = b.q;
        const kept = switch ((try stored.checked(q, d)).*) {
            .body => |*x| x,
            .faults => |fs| return b.lost(d, @tagName(fs[0].code)),
            .refused => |r| return b.lost(d, @errorName(r.err)),
        };
        const x = try kept.take(scratch, q.db, .judge);
        const owner = b.o.index(d);
        if (b.request) |r| {
            if (r.wants(.type)) {
                for (x.h.expr_origins, x.t.expr_ty) |at, t| try b.typeAt(owner, at, t);
                for (x.h.pat_origins, x.t.pat_ty) |at, t| try b.typeAt(owner, at, t);
            }
            if (r.wants(.given)) {
                for (x.t.given) |input| {
                    const from = b.site(owner, x.h.expr_origins[@backingInt(input.value)]);
                    try b.detail(owner, x.h.expr_origins[@backingInt(input.call)], .{ .given = .{ .source = from } });
                }
            }
            if (r.kind == .type or r.kind == .given) return;
        } else {
            try b.words(&x.h, &x.t);
            try b.written(owner, &x.h, &x.t);
            if (x.h.contracts.len != 0) try b.clauses(owner, &x.h);
            if (q.kind(d) == .fn_ or q.kind(d) == .assoc_fn) {
                try b.rows.append(b.a, .{ .automatic = .{
                    .owner = @fromBackingInt(owner),
                    .total = try flows.contracts.totalScalar(scratch, b.ts, &x.h, &x.t),
                    .allowed = try flows.allowance(b.a, q, d),
                } });
            }
        }
        const output = switch (q.kind(d)) {
            .fn_, .assoc_fn => blk: {
                const parts = b.ts.items(b.ts.get((try q.signature(d)).sig).sig.tys);
                break :blk parts[parts.len - 1].term();
            },
            .global_asm => ty.Ty.never,
            else => try q.typeOf(d),
        };
        if (b.request) |r| {
            if (r.wants(.failure)) {
                if (stored.failure(q, b.ts, output)) |failure| {
                    try b.rows.append(b.a, .{ .detail = .{
                        .owner = @fromBackingInt(owner),
                        .place = .{},
                        .value = .{ .failure = .{ .name = try b.typeText(failure) } },
                    } });
                }
                for (x.h.exprs, x.h.expr_origins, x.t.expr_ty) |node, at, t| {
                    if (node != .call and node != .method) continue;
                    if (stored.failure(q, b.ts, t)) |failure| {
                        try b.detail(owner, at, .{ .failure = .{ .name = try b.typeText(failure) } });
                    }
                }
            }
            if (r.kind == .failure) return;
        }
        const follow = if (b.request) |r| r.wants(.target) or r.wants(.effect) else true;
        // The compiler runs a constant, not the program.
        const env: ?ty.Term = if (follow and (q.kind(d) == .fn_ or q.kind(d) == .assoc_fn))
            try b.effects.given(d)
        else
            null;
        var children: ArrayList(g.Body) = .empty;
        var seen: flows.Observations = .{
            .want_checks = if (b.request) |r| r.wants(.check) else false,
            .want_ranges = if (b.request) |r| r.wants(.range) else false,
        };
        switch (try flows.observed(
            scratch,
            b.ts,
            q,
            cache,
            &x.h,
            &x.t,
            try types.fold.erase(b.ts, output),
            q.db.crates.inReuseKey()[d.crate].options.edition,
            true,
            &children,
            .whole,
            if (seen.want_ranges or seen.want_checks) &seen else null,
        )) {
            .fault => |f| return b.lost(d, @tagName(f.code)),
            .body => |*body| try b.graph(scratch, owner, env, body),
        }
        for (seen.removed.items) |gone| try b.detail(owner, gone.at, .{ .check = .{
            .operation = gone.operation,
            .state = .gone,
            .reason = if (gone.unreachable_path)
                "unreachable path"
            else
                "range proof established the expected condition",
        } });
        for (seen.ranges.items) |x_range| {
            try b.detail(owner, x_range.at, .{ .range = .{ .min = x_range.lo, .max = x_range.hi } });
        }
        for (children.items) |*child| try b.graph(scratch, owner, env, child);
    }

    fn implementation(b: *Bodies, scratch: A, owner: u32, d: Def) !void {
        for (try flows.contracts.obligations(b.a, scratch, b.ts, b.q, d)) |o| {
            b.loose = true;
            var claim: Claim = .{
                .kind = .law,
                .declaration = try b.o.names.get(o.declaration),
                .clause = o.finding.index,
            };
            claim.decide(o.finding, o.assumes);
            try b.claims[owner].append(b.a, claim);
        }
    }

    /// Only flow saves the evidence. A restored world must ask it again,
    /// since a helper can change without changing this item's words.
    fn clauses(b: *Bodies, owner: u32, h: *const hir.Body) !void {
        b.loose = true;
        const premises = try flows.contracts.premises(b.a, h);
        const answer = try flows.contracts.ask(b.q, h.owner);
        for (h.contracts, 0..) |c, i| {
            const token = b.position(owner, c.origin.place.buffer, @backingInt(c.origin.token));
            var claim: Claim = .{
                .kind = if (c.law) .law else if (c.ensures) .ensures else .requires,
                .at = b.bytes(owner, token),
                .clause = @intCast(i),
            };
            for (answer.findings) |f| {
                if (f.index != i) continue;
                claim.decide(f, premises);
                break;
            }
            try b.claims[owner].append(b.a, claim);
        }
    }

    /// The items that methods, operators and the ends of paths turned out to be.
    fn words(b: *Bodies, h: *const hir.Body, t: *const typed.Typed) !void {
        for (h.exprs, h.expr_origins, t.resolution, 0..) |*node, at, means, i| switch (node.*) {
            .method => try b.word(at, .method, means),
            .field => |x| {
                if (means != .field or b.ts.flags(t.expr_ty[i]).has_err) continue;
                const d = try t.fieldDef(b.ts, b.q, i, x.value);
                if (d) |field| {
                    if (field.isMade()) continue;
                    try b.target(at.place.buffer, @backingInt(at.token), field);
                }
                const tree = b.o.c.ast(at.place.buffer);
                if (tree.tag(at.place.node) == .expr_field)
                    try b.meant(at.place.buffer, @backingInt(tree.as(.expr_field, at.place.node).name), d, false);
            },
            .member => {},
            .path => |p| if (!p.parameter_default) try b.word(at, .path, means),
            .struct_ => |x| {
                try b.word(at, .path, means);
                if (means != .item or means.item.def.isMade() or b.ts.flags(t.expr_ty[i]).has_err) continue;
                const fields = try @import("../items/data.zig").members(b.q, means.item.def, .fields);
                try b.labels(.expr_struct, at, fields, t.label_indices[x.fields.start..][0..x.fields.len]);
            },
            else => try b.word(at, .none, means),
        };
        for (h.pats, h.pat_origins, t.pat_resolution, t.pat_ty) |*node, at, means, record_type| {
            try b.word(at, .path, means);
            if (node.* != .struct_ or
                means != .variant or
                b.ts.tag(record_type) != .adt or
                b.ts.flags(record_type).has_err)
            {
                continue;
            }
            const d = b.ts.get(record_type).adt.def;
            if (d.isMade()) continue;
            const v = (try b.q.adt(d)).variants[means.variant];
            const range = node.struct_.fields;
            const indices = t.label_indices[h.field_inits.len + range.start ..][0..range.len];
            // Destructuring assignment lowers a literal to a pattern.
            if (b.o.c.ast(at.place.buffer).tag(at.place.node) == .expr_struct)
                try b.labels(.expr_struct, at, v.fields, indices)
            else
                try b.labels(.pat_struct, at, v.fields, indices);
        }
    }

    /// Lowering preserves active label order. Only the checker supplies a field index.
    fn labels(
        b: *Bodies,
        comptime tag: @import("../syntax/tree.zig").Tag,
        at: hir.Origin,
        fields: []const Def,
        indices: []const u32,
    ) !void {
        const buffer = at.place.buffer;
        const tree = b.o.c.ast(buffer);
        if (tree.tag(at.place.node) != tag) return;
        const nodes = tree.list(tree.as(tag, at.place.node).fields);
        var i: usize = 0;
        for (nodes) |node| {
            if (!b.o.c.active(.{ .buffer = buffer, .node = node })) continue;
            const index = indices[i];
            i += 1;
            if (index == std.math.maxInt(u32)) continue;
            const d = fields[index];
            if (d.isMade()) continue;
            const f = tree.as(if (tag == .expr_struct) .expr_struct_field else .pat_field, node);
            try b.target(buffer, @backingInt(f.name), d);
            try b.meant(buffer, @backingInt(f.name), d, f.shorthand == .yes);
        }
    }

    fn word(b: *Bodies, at: hir.Origin, what: enum { none, method, path }, means: typed.Resolution) !void {
        const buffer = at.place.buffer;
        const t = b.o.c.ast(buffer);
        const d: ?Def = switch (means) {
            .item => |x| if (x.def.isMade()) return else x.def,
            .builtin, .local, .field, .variant, .const_param, .offset => null,
        };
        if (d) |x| try b.target(buffer, @backingInt(at.token), x);
        const name: u32 = switch (t.get(at.place.node)) {
            .expr_method => |x| if (what == .method) @backingInt(x.name) else return,
            inline .expr_path, .expr_struct, .pat_path, .pat_tuple_struct, .pat_struct => |x| blk: {
                if (what != .path or t.tag(x.path) != .path) return;
                const place: @TypeOf(at.place) = .{ .buffer = buffer, .node = x.path };
                // Names already said what the others are.
                const r = b.o.c.path(place) orelse return;
                if (r.unresolved == 0) return;
                const segments = t.list(t.as(.path, x.path).segments);
                if (segments.len == 0) return;
                break :blk @backingInt(t.token(segments[segments.len - 1]));
            },
            else => return,
        };
        if (d == null and means != .variant) return;
        try b.meant(buffer, name, d, false);
    }

    /// What the head of `d` asks its users, or promises for its type, that no compiler checks.
    fn hazard(b: *Bodies, owner: u32, d: Def) !void {
        const place = b.o.c.column(d, .place);
        const first = b.q.source(d).tree.token(place.node);
        const token, const what: S = switch (b.q.node(d)) {
            .item_fn => |f| blk: {
                // A function of an `extern` block is unsafe unless it says `safe`.
                const foreign = if (b.q.parent(d)) |x| b.q.kind(x) == .foreign_mod else false;
                if (!f.flags.is_unsafe and !(foreign and !f.flags.is_safe)) return;
                break :blk .{ f.name, "unsafe fn" };
            },
            .item_trait => |x| if (x.flags.is_unsafe) .{ x.name, "unsafe trait" } else return,
            .item_impl => |x| if (x.flags.is_unsafe) .{ first, "unsafe impl" } else return,
            .item_foreign_mod => |x| if (x.flags.is_unsafe) .{ first, "unsafe extern" } else return,
            else => return,
        };
        try b.say(owner, .unsafe, .{ .place = place, .token = token }, what);
    }

    /// Whether the call writes a parameter's name before this argument.
    fn isNamed(b: *const Bodies, call: hir.Origin, arg: hir.Origin) bool {
        if (call.place.buffer != arg.place.buffer) return false;
        const tree = b.o.c.ast(call.place.buffer);
        const args = switch (tree.tag(call.place.node)) {
            .expr_call => tree.as(.expr_call, call.place.node).args,
            .expr_method => tree.as(.expr_method, call.place.node).args,
            else => return false,
        };
        for (tree.list(args)) |node| {
            if (tree.tag(node) == .expr_struct_field and tree.as(.expr_struct_field, node).value == arg.place.node) {
                return true;
            }
        }
        return false;
    }

    /// Whether the reader of a call cannot tell which parameter a literal is for.
    fn ambiguous(
        b: *const Bodies,
        h: *const hir.Body,
        t: *const typed.Typed,
        call: hir.Origin,
        args: hir.Range(hir.Expr),
    ) bool {
        const values = h.list(args);
        for (values, 0..) |arg, i| {
            const j = @backingInt(arg);
            if (h.exprs[j] != .lit or b.isNamed(call, h.expr_origins[j])) continue;
            if (h.exprs[j].lit == .bool) return true;
            for (values[0..i]) |prior| {
                const k = @backingInt(prior);
                if (h.exprs[k] == .lit and t.expr_ty[k] == t.expr_ty[j] and !b.isNamed(call, h.expr_origins[k])) {
                    return true;
                }
            }
        }
        return false;
    }

    /// What the text of a body says or leaves out.
    fn written(b: *Bodies, owner: u32, h: *const hir.Body, t: *const typed.Typed) !void {
        const q = b.q;
        for (h.stmts) |s| switch (s) {
            .let => |x| if (x.ty == .none) try b.pattern(owner, h, t, x.pat),
            .expr, .item => {},
        };
        for (h.exprs, h.expr_origins, t.resolution) |*node, at, means| {
            switch (node.*) {
                .block => |x| if (x.is_unsafe) try b.say(owner, .unsafe, at, "unsafe block"),
                .asm_ => try b.say(owner, .foreign, at, "assembly"),
                else => {},
            }
            if (means != .item or means.item.def.isMade()) continue;
            const d = means.item.def;
            if (d.crate == h.owner.crate and h.editionAt(at).isBlaze() and (node.* == .call or node.* == .method)) {
                const args = if (node.* == .call) node.call.args else node.method.args;
                if ((q.kind(d) == .fn_ or q.kind(d) == .assoc_fn) and b.ambiguous(h, t, at, args))
                    try b.fact(owner, .named_arguments, at, .{ .item = d });
            }
            const parent = q.parent(d) orelse continue;
            if (q.kind(parent) == .foreign_mod) try b.fact(owner, .foreign, at, .{ .item = d });
        }
    }

    /// The type of each name that a `let` without a type binds. A pattern without names has one for the whole.
    fn pattern(b: *Bodies, owner: u32, h: *const hir.Body, t: *const typed.Typed, p: hir.Pat) !void {
        if (try b.binds(owner, h, t, p)) return;
        const i = @backingInt(p);
        if (h.pats[i] == .err or
            b.uses.source(h.pat_origins[i].place.buffer, @backingInt(h.pat_origins[i].token)) == null)
        {
            return;
        }
        try b.say(owner, .type, h.pat_origins[i], try b.typeText(t.pat_ty[i]));
    }

    fn binds(b: *Bodies, owner: u32, h: *const hir.Body, t: *const typed.Typed, p: hir.Pat) !bool {
        const i = @backingInt(p);
        var any = false;
        switch (h.pats[i]) {
            .wild, .rest, .never, .path, .value, .range, .err => {},
            .bind => |x| {
                any = true;
                const at = h.pat_origins[i];
                const tree = b.o.c.ast(at.place.buffer);
                const token = if (tree.tag(at.place.node) == .pat_bind)
                    tree.as(.pat_bind, at.place.node).name
                else
                    at.token;
                // A name that a macro added is not in this crate's text.
                if (b.uses.source(at.place.buffer, @backingInt(token)) != null)
                    try b.say(
                        owner,
                        .type,
                        .{ .place = at.place, .token = token },
                        try b.typeText(t.local_ty[@backingInt(x.local)]),
                    );
                if (x.sub.unwrap()) |sub| _ = try b.binds(owner, h, t, sub);
            },
            .ref => |x| any = try b.binds(owner, h, t, x.pat),
            .deref, .box => |x| any = try b.binds(owner, h, t, x),
            .guard => |x| any = try b.binds(owner, h, t, x.pat),
            .tuple, .slice => |list| for (h.list(list)) |x| {
                any = try b.binds(owner, h, t, x) or any;
            },
            // Each side binds the same names; the first has the place.
            .or_ => |list| any = h.list(list).len != 0 and try b.binds(owner, h, t, h.list(list)[0]),
            .tuple_struct => |x| for (h.list(x.elems)) |y| {
                any = try b.binds(owner, h, t, y) or any;
            },
            .struct_ => |x| for (h.list(x.fields)) |f| {
                any = try b.binds(owner, h, t, f.pat) or any;
            },
        }
        return any;
    }

    fn argument(b: *Bodies, owner: u32, body: *const g.Body, at: hir.Origin, i: u32, op: g.Operand) !void {
        const t = try g.operandType(b.ts, body.locals, body.projections, op);
        const mode: table.Mode = if (b.ts.tag(t) == .ref)
            (if (b.ts.get(t).ref.mutability == .mut) .exclusive else .shared)
        else switch (op) {
            .copy => .copy,
            .move => .move,
            .constant => .constant,
        };
        try b.detail(owner, at, .{ .argument = .{ .index = i, .mode = mode } });
    }

    /// What one graph moves, ends and calls, in the order of a run without panics.
    fn graph(b: *Bodies, scratch: A, owner: u32, env: ?ty.Term, body: *const g.Body) !void {
        for (try effects.walk(scratch, body, null)) |n| {
            const block = body.blocks[n];
            const statements = block.statements;
            for (body.statements[statements.start..][0..statements.len], body.statement_origins[statements.start..][0..statements.len]) |*s, at| {
                switch (s.*) {
                    .assign => |x| try b.value(owner, body, x.value, at),
                    .copy_nonoverlapping => |x| for ([_]g.Operand{ x.from, x.to, x.count }) |y|
                        try b.operand(owner, body, y, at),
                    .assume => |x| try b.operand(owner, body, x, at),
                    .set_discriminant, .storage_live, .storage_dead, .fake_read, .ascribe, .mention => {},
                }
            }
            switch (block.terminator) {
                inline .call, .tail_call => |x| {
                    if (b.request) |r| {
                        if (r.wants(.allocation)) {
                            if (effects.direct(b.ts, x.callee)) |t| {
                                const d = b.ts.get(t).fn_def.def;
                                if (!d.isMade() and effects.allocator(b.q, d)) {
                                    try b.detail(owner, block.origin, .{ .allocation = .{} });
                                }
                            }
                        }
                    }
                    try b.operand(owner, body, x.callee, block.origin);
                    for (body.operands[x.args.start..][0..x.args.len], 0..) |y, i| {
                        if (b.request) |r| {
                            if (r.wants(.argument)) try b.argument(owner, body, block.origin, @intCast(i), y);
                        }
                        try b.operand(owner, body, y, block.origin);
                    }
                    if (env) |known| {
                        const callee = effects.direct(b.ts, x.callee);
                        const reason: Text = if (callee) |t| blk: {
                            const d = b.ts.get(t).fn_def.def;
                            break :blk if (d.isMade()) .{ .text = "made by the compiler" } else .{ .item = d };
                        } else .{ .text = if (x.callee == .constant) "assembly" else "a function pointer" };
                        try b.rows.append(b.a, .{ .call = .{
                            .owner = @fromBackingInt(owner),
                            .token = b.position(
                                owner,
                                block.origin.place.buffer,
                                @backingInt(b.operation(block.origin)),
                            ),
                            .site = b.site(owner, block.origin),
                            .node = if (callee) |t| try b.effects.node(t, known) else null,
                            .why = reason,
                        } });
                    }
                },
                .yield => |x| try b.operand(owner, body, x.value, block.origin),
                .drop => |x| {
                    const t = try g.placeType(b.ts, body.locals, body.projections, x.place);
                    const local = body.locals[@backingInt(x.place.local)];
                    const what = if (local.name == .empty)
                        try fmt.allocPrint(b.a, "temporary {s}", .{try b.typeText(t)})
                    else
                        try b.placeText(body, x.place);
                    // The end of a block is where its last brace is.
                    const v = b.o.c.view(block.origin.place.buffer);
                    const token = @backingInt(block.origin.token);
                    const end = if (v.tokens.tags[token] == .l_brace) v.mate(token) else token;
                    const at: hir.Origin = .{ .place = block.origin.place, .token = @fromBackingInt(end) };
                    if (b.request) |r| {
                        if (r.wants(.end)) try b.detail(owner, at, .{ .end = .{ .value = what } });
                    } else try b.say(owner, .drop, at, what);
                    if (env) |known| {
                        const node: ?Node = switch (try b.effects.ending(
                            scratch,
                            t,
                            known,
                            if (x.shell) glue.End.shell else .whole,
                        )) {
                            .nothing => continue,
                            .unknown => null,
                            .node => |i| i,
                        };
                        try b.rows.append(b.a, .{ .call = .{
                            .owner = @fromBackingInt(owner),
                            .token = b.position(owner, at.place.buffer, end),
                            .site = b.site(owner, at),
                            .node = node,
                            .why = .{ .text = try fmt.allocPrint(b.a, "the end of {s}", .{try b.typeText(t)}) },
                        } });
                    }
                },
                .assert => |x| {
                    if (b.request) |r| {
                        if (r.wants(.check)) try b.detail(owner, block.origin, .{ .check = .{
                            .operation = if (x.message == .overflow)
                                @tagName(x.message.overflow)
                            else
                                @tagName(x.message),
                            .state = .stays,
                            .reason = if (x.message == .bounds and
                                @hasDecl(@import("root"), "keep_bounds") and
                                @import("root").keep_bounds)
                                "audit build retains bounds checks"
                            else if (flows.proves(b.q, body.owner, b.o.c.options.edition))
                                "flow could not establish the condition"
                            else
                                "edition retains runtime checks",
                        } });
                        if (!r.wants(.effect)) continue;
                    }
                    if (env == null or try (Certain{ .q = b.q, .ts = b.ts, .body = body }).holds(n, x)) continue;
                    if (b.request != null) {
                        try b.detail(owner, block.origin, .{ .effect = .panics });
                        continue;
                    }
                    try b.say(
                        owner,
                        .panics,
                        .{ .place = block.origin.place, .token = b.operation(block.origin) },
                        switch (x.message) {
                            .bounds => "index out of bounds",
                            .overflow => |op| try fmt.allocPrint(b.a, "overflow of {t}{s}", .{
                                op,
                                if (editions.stops(b.q, body.owner)) "" else ", where checked",
                            }),
                            .overflow_neg => if (editions.stops(b.q, body.owner))
                                "overflow of neg"
                            else
                                "overflow of neg, where checked",
                            .div_by_zero => "division by zero",
                            .rem_by_zero => "remainder by zero",
                            .misaligned => "misaligned pointer",
                            .null_pointer => "null pointer",
                            .invalid_enum => "invalid enum value",
                            .resumed => "resumed after its end",
                        },
                    );
                },
                .goto,
                .switch_int,
                .return_,
                .unwind_resume,
                .unwind_terminate,
                .unreachable_,
                .canceled,
                .false_edge,
                .false_unwind,
                => {},
            }
        }
    }

    fn value(b: *Bodies, owner: u32, body: *const g.Body, x: g.Rvalue, at: hir.Origin) !void {
        switch (x) {
            .use => |y| try b.operand(owner, body, y, at),
            inline .repeat, .cast, .unary => |y| try b.operand(owner, body, y.value, at),
            inline .binary, .checked, .unchecked => |y| {
                try b.operand(owner, body, y.lhs, at);
                try b.operand(owner, body, y.rhs, at);
            },
            .aggregate => |y| for (body.operands[y.fields.start..][0..y.fields.len]) |z|
                try b.operand(owner, body, z, at),
            .ref, .raw_ref, .thread_local, .discriminant, .size_of, .align_of, .runtime_check => {},
        }
    }

    fn operand(b: *Bodies, owner: u32, body: *const g.Body, x: g.Operand, at: hir.Origin) !void {
        if (b.request) |r| {
            if (r.wants(.copy) and x == .copy) {
                const name = if (body.locals[@backingInt(x.copy.local)].name == .empty)
                    try b.typeText(try g.placeType(b.ts, body.locals, body.projections, x.copy))
                else
                    try b.placeText(body, x.copy);
                try b.detail(owner, at, .{ .copy = .{ .value = name } });
            }
            return;
        }
        if (x != .move or body.locals[@backingInt(x.move.local)].name == .empty) return;
        try b.say(owner, .move, at, try b.placeText(body, x.move));
    }

    /// The facts of each call, once what it reaches is known. A callee that is called often has them at its first call.
    fn reach(b: *Bodies, rows: []const effects.Rows) !void {
        var told: @import("../map.zig").Map(struct { owner: u32, node: u32 }, void) = .empty;
        for (b.calls.items) |call| {
            if (b.request) |r| {
                var cause: []const table.Key = &.{};
                if (r.wants(.target) or r.wants(.effect)) {
                    if (call.site) |place| {
                        if (call.node) |n| {
                            const d = b.effects.owns.items[n].target;
                            if (d != Def.none and !d.isMade()) {
                                const name = try b.o.names.get(id.itemOf(b.o.c, d));
                                try b.publish(call.owner, place, .{ .target = .{ .definition = name } });
                                const last = b.result.items.len - 1;
                                if (r.wants(.effect)) cause = try b.a.dupe(table.Key, &.{b.result.items[last].key()});
                                if (!r.wants(.target)) b.result.items.len = last;
                            }
                        }
                    }
                }
                if (r.wants(.effect)) {
                    const found: effects.Rows = if (call.node) |n| rows[n] else .{ .perhaps = effects.all };
                    for (std.enums.values(symbols.Effect)) |e| {
                        if ((found.yes | found.perhaps) & effects.bit(e) == 0) continue;
                        try b.publish(call.owner, call.site orelse .{}, .{ .effect = e });
                        const row = &b.result.items[b.result.items.len - 1];
                        row.because = cause;
                        if (found.yes & effects.bit(e) == 0) row.known = .open;
                    }
                }
                continue;
            }
            if (call.node) |n| {
                if ((try told.getOrPut(b.a, .{ .owner = call.owner, .node = n })).found_existing) continue;
            }
            const r: effects.Rows = if (call.node) |n| rows[n] else .{ .perhaps = effects.all };
            var more = false;
            for (std.enums.values(symbols.Effect)) |e| {
                const known = r.yes & effects.bit(e) != 0;
                if (!known and r.perhaps & effects.bit(e) == 0) continue;
                const name: Name = switch (e) {
                    .panics => .panics,
                    .allocates => .allocates,
                    .blocks => .blocks,
                    .files, .network, .clock, .environment, .process, .random, .abort => .reaches,
                };
                if (!known and name == .reaches and r.perhaps == effects.all & ~r.yes) {
                    // One line says that it could be anything.
                    more = true;
                    continue;
                }
                try b.add(call, name, if (name == .reaches) @tagName(e) else "call", known);
            }
            if (more) try b.add(call, .reaches, "anything", false);
        }
    }

    fn add(b: *Bodies, call: Call, name: Name, text: S, known: bool) !void {
        try b.facts.append(b.a, .{
            .owner = call.owner,
            .name = name,
            .at = call.at,
            .value = text,
            .why = call.why,
            .known = known,
            .turn = @intCast(b.facts.items.len),
        });
    }

    fn placeText(b: *Bodies, body: *const g.Body, p: g.Place) !S {
        var text: ArrayList(u8) = .empty;
        try text.appendSlice(b.a, b.o.c.text(body.locals[@backingInt(p.local)].name));
        for (body.projection(p)) |step| switch (step) {
            .deref => try text.appendSlice(b.a, ".*"),
            .field => |f| try text.print(b.a, ".{d}", .{f.index}),
            .index, .constant_index => try text.appendSlice(b.a, "[_]"),
            .subslice => try text.appendSlice(b.a, "[..]"),
            .downcast => {},
        };
        return text.items;
    }

    fn typeAt(b: *Bodies, owner: u32, at: hir.Origin, t: ty.Ty) !void {
        if (b.ts.flags(t).has_err) return;
        try b.detail(owner, at, .{ .type = .{ .name = try b.typeText(t) } });
    }

    fn typeText(b: *Bodies, t: ty.Ty) !S {
        var out: std.Io.Writer.Allocating = .init(b.a);
        types.show.writePaths(&out.writer, b.ts, b.q, t) catch return error.OutOfMemory;
        return out.written();
    }

    fn say(b: *Bodies, owner: u32, name: Name, at: hir.Origin, text: S) !void {
        return b.fact(owner, name, at, .{ .text = text });
    }

    fn fact(b: *Bodies, owner: u32, name: Name, at: hir.Origin, what: Text) !void {
        try b.rows.append(b.a, .{ .fact = .{
            .owner = @fromBackingInt(owner),
            .name = name,
            .token = b.position(owner, at.place.buffer, @backingInt(at.token)),
            .value = what,
            .once = true,
        } });
    }

    /// The word that does something: the name of a method or an operator. Else where the expression begins.
    fn operation(b: *const Bodies, at: hir.Origin) @import("../syntax/tree.zig").Token {
        return switch (b.o.c.ast(at.place.buffer).get(at.place.node)) {
            .expr_method => |x| x.name,
            inline .expr_binary, .expr_assign_op => |x| x.op_token,
            else => at.token,
        };
    }

    /// Which token of `owner` it is. What a macro added stands at the call.
    pub fn position(b: *const Bodies, owner: u32, buffer: ids.Buffer, token: u32) ?u32 {
        const o = b.o;
        const at: ids.Span = b.uses.source(buffer, token) orelse blk: {
            const outer = o.homes[@backingInt(buffer)].outer orelse return null;
            break :blk .{ .buffer = outer.buffer, .token = @backingInt(o.c.ast(outer.buffer).token(outer.node)) };
        };
        const x = &o.definitions[owner];
        if (x.place.buffer != at.buffer or !x.extent.holds(at.token)) return null;
        return at.token - x.extent.first;
    }

    /// The bytes of a token of `owner`.
    fn bytes(b: *const Bodies, owner: u32, token: ?u32) ?[2]u32 {
        const o = b.o;
        const x = &o.definitions[owner];
        const at = x.extent.first + (token orelse return null);
        const from = o.start(x.place.buffer, at);
        return .{ from, from + @as(u32, @intCast(o.spelling(x.place.buffer, at).len)) };
    }
};

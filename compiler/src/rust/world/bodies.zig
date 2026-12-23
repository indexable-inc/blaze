//! What each body of a crate says by itself: the types that its source leaves out, what it moves and ends and where, its
//! unsafe parts and the foreign functions it names. It also finds the items whose names only types explain.
const std = @import("std");
const ids = @import("../ids.zig");
const ty = @import("../types/ty.zig");
const types = @import("../types/mod.zig");
const g = @import("../flow/graph.zig");
const flows = @import("../flow/mod.zig");
const hir = @import("../body/hir.zig");
const typed = @import("../body/typed.zig");
const stored = @import("../body/stored.zig");
const hasBody = @import("../check.zig").hasBody;
const outline = @import("outline.zig");
const Uses = @import("uses.zig").Uses;
const Database = @import("../session.zig").Database;
const Def = ids.Def;
const A = std.mem.Allocator;
const S = []const u8;

pub const Name = enum {
    type,
    move,
    drop,
    foreign,
    unsafe,

    /// The kinds of which a fact that is not there says something.
    pub const known = std.enums.values(Name);
};

pub const Fact = struct {
    owner: u32,
    name: Name,
    at: ?[2]u32,
    value: S,
    /// Null: it is derived. Else why it is not known.
    unknown: ?S = null,
    /// Facts at one place keep the order in which the program meets them.
    turn: u32,

    pub fn before(_: void, x: Fact, y: Fact) bool {
        if (x.owner != y.owner) return x.owner < y.owner;
        const l = if (x.at) |p| p[0] else 0;
        const r = if (y.at) |p| p[0] else 0;
        return if (l != r) l < r else x.turn < y.turn;
    }
};

pub const Bodies = struct {
    a: A,
    o: *outline.Outline,
    uses: *Uses,
    q: *Database.Worker,
    ts: ty.Types,
    facts: std.ArrayList(Fact) = .empty,
    /// One place can be on several ways through a body.
    said: @import("../map.zig").Map(u128, void) = .empty,

    /// Reads every body of the crate, one after the other. `a` keeps the facts.
    pub fn of(a: A, backing: A, db: *Database, uses: *Uses) ![]Fact {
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
        var b: Bodies = .{ .a = a, .o = o, .uses = uses, .q = &q, .ts = .{ .global = db.types.global, .local = &local } };
        q.current = c.options.id;
        q.buildIndex() catch |err| switch (err) {
            error.OutOfMemory => return err,
            // Each body that needs what is missing says so.
            else => {},
        };
        for (c.rows.items(.kind), 0..) |kind, i| {
            const d = try Def.init(c.options.id, @intCast(i));
            if (!hasBody(c, d, kind)) continue;
            _ = scratch.reset(.retain_capacity);
            b.one(scratch.allocator(), &cache, d) catch |err| switch (err) {
                error.OutOfMemory => return error.OutOfMemory,
                else => try b.lost(d, @errorName(err)),
            };
        }
        std.mem.sort(Fact, b.facts.items, {}, Fact.before);
        return b.facts.items;
    }

    fn lost(b: *Bodies, d: Def, why: S) !void {
        try b.o.unread.append(b.a, .{ .id = b.o.definitions[b.o.index(d)].id, .why = try std.fmt.allocPrint(b.a, "body: {s}", .{why}) });
    }

    fn one(b: *Bodies, scratch: A, cache: *flows.Cache, d: Def) !void {
        const q = b.q;
        const kept = switch ((try stored.checked(q, d)).*) {
            .body => |*x| x,
            .fault => |f| return b.lost(d, @tagName(f.code)),
            .refused => |r| return b.lost(d, @errorName(r.err)),
        };
        const x = try kept.take(scratch, q.db, .judge);
        const owner = b.o.index(d);
        try b.words(&x.h, &x.t);
        try b.written(owner, &x.h, &x.t);
        const output = switch (q.kind(d)) {
            .fn_, .assoc_fn => blk: {
                const parts = b.ts.items(b.ts.get((try q.signature(d)).sig).sig.tys);
                break :blk parts[parts.len - 1].term();
            },
            .global_asm => ty.Ty.never,
            else => try q.typeOf(d),
        };
        var children: std.ArrayList(g.Body) = .empty;
        switch (try flows.family(scratch, b.ts, q, cache, &x.h, &x.t, try types.fold.erase(b.ts, output), q.db.crates[d.crate].options.edition, true, &children, .whole)) {
            .fault => |f| return b.lost(d, @tagName(f.code)),
            .body => |*body| try b.graph(scratch, owner, body),
        }
        for (children.items) |*child| try b.graph(scratch, owner, child);
    }

    /// The items that methods, operators and the ends of paths turned out to be.
    fn words(b: *Bodies, h: *const hir.Body, t: *const typed.Typed) !void {
        for (h.exprs, h.expr_origins, t.resolution) |*node, at, means| switch (node.*) {
            .method => try b.word(at, .method, means),
            .field, .member => try b.word(at, .field, means),
            .path, .struct_ => try b.word(at, .path, means),
            else => try b.word(at, .none, means),
        };
        for (h.pat_origins, t.pat_resolution) |at, means| try b.word(at, .path, means);
    }

    fn word(b: *Bodies, at: hir.Origin, what: enum { none, method, field, path }, means: typed.Resolution) !void {
        const buffer = at.place.buffer;
        const t = b.o.c.ast(buffer);
        const d: ?Def = switch (means) {
            .item => |x| if (x.def.isMade()) return else x.def,
            .builtin, .local, .field, .variant, .const_param, .offset => null,
        };
        if (d) |x| try b.uses.target(buffer, @backingInt(at.token), x);
        const name: u32 = switch (t.get(at.place.node)) {
            .expr_method => |x| if (what == .method) @backingInt(x.name) else return,
            .expr_field => |x| if (what == .field) @backingInt(x.name) else return,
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
        if (d == null and what == .path and means != .variant) return;
        try b.uses.word(buffer, name, d);
    }

    /// What the text of a body says or leaves out.
    fn written(b: *Bodies, owner: u32, h: *const hir.Body, t: *const typed.Typed) !void {
        const c = b.o.c;
        const q = b.q;
        if (q.kind(h.owner) == .fn_ or q.kind(h.owner) == .assoc_fn) switch (q.node(h.owner)) {
            .item_fn => |f| if (f.flags.is_unsafe) try b.say(owner, .unsafe, .{ .place = c.column(h.owner, .place), .token = f.name }, "unsafe fn"),
            else => {},
        };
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
            const parent = q.parent(d) orelse continue;
            if (q.kind(parent) == .foreign_mod) try b.say(owner, .foreign, at, try b.o.names.get(d));
        }
    }

    /// The type of each name that a `let` without a type binds. A pattern without names has one for the whole.
    fn pattern(b: *Bodies, owner: u32, h: *const hir.Body, t: *const typed.Typed, p: hir.Pat) !void {
        if (try b.binds(owner, h, t, p)) return;
        const i = @backingInt(p);
        if (h.pats[i] == .err or b.uses.source(h.pat_origins[i].place.buffer, @backingInt(h.pat_origins[i].token)) == null) return;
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
                const token = if (tree.tag(at.place.node) == .pat_bind) tree.as(.pat_bind, at.place.node).name else at.token;
                // A name that a macro added is not in this crate's text.
                if (b.uses.source(at.place.buffer, @backingInt(token)) != null)
                    try b.say(owner, .type, .{ .place = at.place, .token = token }, try b.typeText(t.local_ty[@backingInt(x.local)]));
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

    /// What one graph moves and ends, in the order of a run without panics.
    fn graph(b: *Bodies, scratch: A, owner: u32, body: *const g.Body) !void {
        const order = try walk(scratch, body);
        for (order) |n| {
            const block = body.blocks[n];
            const r = block.statements;
            for (body.statements[r.start..][0..r.len], body.statement_origins[r.start..][0..r.len]) |*s, at| switch (s.*) {
                .assign => |x| try b.value(owner, body, x.value, at),
                .copy_nonoverlapping => |x| for ([_]g.Operand{ x.from, x.to, x.count }) |y| try b.operand(owner, body, y, at),
                .assume => |x| try b.operand(owner, body, x, at),
                .set_discriminant, .storage_live, .storage_dead, .fake_read, .ascribe, .mention => {},
            };
            switch (block.terminator) {
                inline .call, .tail_call => |x| {
                    try b.operand(owner, body, x.callee, block.origin);
                    for (body.operands[x.args.start..][0..x.args.len]) |y| try b.operand(owner, body, y, block.origin);
                },
                .yield => |x| try b.operand(owner, body, x.value, block.origin),
                .drop => |x| {
                    const local = body.locals[@backingInt(x.place.local)];
                    const what = if (local.name == .empty)
                        try std.fmt.allocPrint(b.a, "temporary {s}", .{try b.typeText(try g.placeType(b.ts, body.locals, body.projections, x.place))})
                    else
                        try b.placeText(body, x.place);
                    // The end of a block is where its last brace is.
                    const v = b.o.c.view(block.origin.place.buffer);
                    const token = @backingInt(block.origin.token);
                    const end = if (v.tokens.tags[token] == .l_brace) v.mate(token) else token;
                    try b.say(owner, .drop, .{ .place = block.origin.place, .token = @fromBackingInt(end) }, what);
                },
                .goto, .switch_int, .return_, .unwind_resume, .unwind_terminate, .unreachable_, .canceled, .assert, .false_edge, .false_unwind => {},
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
            .aggregate => |y| for (body.operands[y.fields.start..][0..y.fields.len]) |z| try b.operand(owner, body, z, at),
            .ref, .raw_ref, .thread_local, .discriminant, .size_of, .align_of, .runtime_check => {},
        }
    }

    fn operand(b: *Bodies, owner: u32, body: *const g.Body, x: g.Operand, at: hir.Origin) !void {
        if (x != .move or body.locals[@backingInt(x.move.local)].name == .empty) return;
        try b.say(owner, .move, at, try b.placeText(body, x.move));
    }

    fn placeText(b: *Bodies, body: *const g.Body, p: g.Place) !S {
        var text: std.ArrayList(u8) = .empty;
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

    fn typeText(b: *Bodies, t: ty.Ty) !S {
        var out: std.Io.Writer.Allocating = .init(b.a);
        types.show.writePaths(&out.writer, b.ts, b.q, t) catch return error.OutOfMemory;
        return out.written();
    }

    fn say(b: *Bodies, owner: u32, name: Name, at: hir.Origin, text: S) !void {
        const place = b.position(owner, at.place.buffer, @backingInt(at.token));
        var hash: [32]u8 = undefined;
        var h = std.crypto.hash.sha2.Sha256.init(.{});
        h.update(std.mem.asBytes(&[_]u32{ owner, @backingInt(name), if (place) |p| p[0] else std.math.maxInt(u32) }));
        h.update(text);
        h.final(&hash);
        if ((try b.said.getOrPut(b.a, std.mem.readInt(u128, hash[0..16], .little))).found_existing) return;
        try b.facts.append(b.a, .{ .owner = owner, .name = name, .at = place, .value = text, .turn = @intCast(b.facts.items.len) });
    }

    /// The bytes of a token in the text of `owner`. What a macro added stands at the call.
    pub fn position(b: *const Bodies, owner: u32, buffer: ids.Buffer, token: u32) ?[2]u32 {
        const o = b.o;
        const at: ids.Span = b.uses.source(buffer, token) orelse blk: {
            const outer = o.homes[@backingInt(buffer)].outer orelse return null;
            break :blk .{ .buffer = outer.buffer, .token = @backingInt(o.c.ast(outer.buffer).token(outer.node)) };
        };
        const x = &o.definitions[owner];
        if (x.place.buffer != at.buffer or !x.extent.holds(at.token)) return null;
        const from = o.start(at.buffer, at.token);
        return .{ from, from + @as(u32, @intCast(o.spelling(at.buffer, at.token).len)) };
    }
};

/// The blocks that a run without a panic can reach, each before what follows it alone.
fn walk(a: A, body: *const g.Body) ![]const u32 {
    const n = body.blocks.len;
    const seen = try a.alloc(bool, n);
    @memset(seen, false);
    const Step = struct { block: u32, next: u32 = 0 };
    var stack: std.ArrayList(Step) = .empty;
    var order: std.ArrayList(u32) = .empty;
    try stack.append(a, .{ .block = 0 });
    seen[0] = true;
    while (stack.items.len != 0) {
        const top = &stack.items[stack.items.len - 1];
        const to = successor(body, top.block, top.next) orelse {
            try order.append(a, top.block);
            _ = stack.pop();
            continue;
        };
        top.next += 1;
        if (seen[to] or body.blocks[to].cleanup) continue;
        seen[to] = true;
        try stack.append(a, .{ .block = to });
    }
    std.mem.reverse(u32, order.items);
    return order.items;
}

fn successor(body: *const g.Body, block: u32, i: u32) ?u32 {
    const to: ?g.Block = switch (body.blocks[block].terminator) {
        .goto => |x| if (i == 0) x else null,
        // The last target comes first, so that the reversed order has them as written.
        .switch_int => |x| if (i == 0 and x.otherwise != null) x.otherwise else blk: {
            const k = i - @intFromBool(x.otherwise != null);
            break :blk if (k < x.targets.len) body.targets[x.targets.start + x.targets.len - 1 - k].block else null;
        },
        .drop => |x| if (i == 0) x.target else null,
        .call => |x| if (i == 0) x.target else null,
        .assert => |x| if (i == 0) x.target else null,
        .yield => |x| if (i == 0) x.resume_at else null,
        .false_edge => |x| if (i == 0) x.real else null,
        .false_unwind => |x| if (i == 0) x.real else null,
        .return_, .unwind_resume, .unwind_terminate, .unreachable_, .canceled, .tail_call => null,
    };
    return if (to) |x| @backingInt(x) else null;
}

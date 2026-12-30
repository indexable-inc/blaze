//! What one run leaves for the next: the rows of each body, and what each function does by itself. `../reuse.zig` holds
//! them next to the check's own answers and says which still stand. Nothing here has a number or a place of its run: an
//! item is its name and the digest of its text, a token counts from the first of its item, a definition is what `facts.zig`
//! calls it.
const std = @import("std");
const ids = @import("../ids.zig");
const ty = @import("../types/ty.zig");
const reads = @import("../types/reads.zig");
const reuse = @import("../reuse.zig");
const facts = @import("../facts.zig");
const Quick = @import("../types/digest.zig").Quick;
const Walk = @import("../types/digest.zig").Walk;
const squeeze = @import("../../fast/squeeze.zig");
const Symbols = @import("../symbols.zig").Symbols;
const Uses = @import("uses.zig").Uses;
const outline = @import("outline.zig");
const Map = @import("../map.zig").Map;
const effects = @import("../mono/effects/reach.zig");
const Called = effects.Called;
const Def = ids.Def;
const Term = ty.Term;
const A = std.mem.Allocator;
const S = []const u8;
const ArrayList = std.ArrayList;
const meta = std.meta;

/// Into `Outline.definitions`.
pub const Item = enum(u32) { _ };
const Node = effects.Node;
/// What was asked about a definition, or that something was asked about a function with its arguments.
pub const What = enum(u8) { head, body, call };

/// An item with the digest of all its tokens. Equal ones have the same tokens at the same distances.
const Home = struct { name: u128, text: u128 };
/// What the numbers in the bytes after it mean.
const Tables = struct {
    homes: []const Home,
    defs: []const u128,
    nodes: []const u128,
    texts: []const S,
    words: []const u32,
};

pub const Error = A.Error || error{ StaleRead, OutOfStep };

pub const Keep = struct {
    a: A,
    ts: ty.Types,
    symbols: *Symbols,
    reuse: *reuse.Reuse,
    reads: *reads.Reads,
    o: *const outline.Outline,
    /// The program's own definitions, by name.
    defs: Map(u128, Def) = .empty,
    items: Map(u128, u32) = .empty,
    /// By item.
    homes: []const Home,
    walk: Walk(Quick, Names),
    /// By `What`, how many were made and not taken.
    made: [std.enums.values(What).len]usize = @splat(0),

    const Names = struct {
        facts: *const facts.Facts,

        pub fn definition(n: Names, d: Def) error{ OutOfMemory, GapCrateIdentity }!u128 {
            if (d == Def.none) return 0;
            return if (d.isMade()) error.GapCrateIdentity else n.facts.name(d);
        }
    };

    pub fn of(a: A, ts: ty.Types, symbols: *Symbols, with: reuse.Keeping, uses: *const Uses) !Keep {
        const f = &with.reuse.facts;
        const o = uses.o;
        var k: Keep = .{
            .a = a,
            .ts = ts,
            .symbols = symbols,
            .reuse = with.reuse,
            .reads = with.reads,
            .o = o,
            .homes = undefined,
            .walk = .{ .a = a, .ts = ts, .text = symbols, .names = .{ .facts = f } },
        };
        try k.defs.ensureTotalCapacity(a, @intCast(f.names.len));
        for (f.db.definitions[f.below..], f.names) |d, name| if (d != Def.none) k.defs.putAssumeCapacity(name, d);
        const homes = try a.alloc(Home, o.definitions.len);
        const texts = try written(a, uses);
        try k.items.ensureTotalCapacity(a, @intCast(homes.len));
        for (o.definitions, homes, texts, 0..) |*x, *to, text, i| {
            to.* = .{ .name = if (x.def != Def.none) f.name(x.def) else blk: {
                var h: Quick = .{};
                h.bytes(x.id);
                break :blk h.end();
            }, .text = text };
            k.items.putAssumeCapacity(to.name, @intCast(i));
        }
        k.homes = homes;
        return k;
    }

    pub fn key(k: *const Keep, what: What, d: Def, request: ?@import("fact.zig").Request) u128 {
        var h: Quick = .{};
        h.word(@backingInt(what));
        h.bytes("call site");
        if (request) |r| {
            h.bytes("typed world v1");
            if (r.kind) |kind| h.bytes(@tagName(kind));
        } else if (what != .call) h.bytes("contract questions 2");
        h.wide(k.reuse.facts.name(d));
        return h.end();
    }

    /// The same for the functions that `effects` follows.
    pub fn memo(k: *Keep) effects.Memo {
        const M = struct {
            fn self(x: *anyopaque) *Keep {
                return @ptrCast(@alignCast(x));
            }

            fn name(x: *anyopaque, c: Called) A.Error!?u128 {
                return self(x).function(c.term, c.env);
            }

            fn take(x: *anyopaque, n: u128, e: *effects.Effects) anyerror!?effects.Function {
                return self(x).take(effects.Function, n, &.{}, e);
            }

            fn called(x: *anyopaque, n: u128) anyerror!Called {
                return self(x).called(n);
            }

            fn put(
                x: *anyopaque,
                n: u128,
                from: reads.Ref,
                nodes: []const ?u128,
                subject: Called,
                value: *const effects.Function,
            ) anyerror!void {
                return self(x).put(effects.Function, .call, n, from, &.{}, nodes, subject, value);
            }
        };
        return .{ .context = k, .name = M.name, .take = M.take, .called = M.called, .put = M.put };
    }

    /// Null for one that only this run can name.
    pub fn function(k: *Keep, term: Term, env: Term) A.Error!?u128 {
        var h: Quick = .{};
        h.word(@backingInt(What.call));
        h.bytes("resolved target");
        for ([_]Term{ term, env }) |t| h.wide(k.walk.term(t) catch |err| switch (err) {
            error.OutOfMemory => return error.OutOfMemory,
            error.TypeTooDeep, error.GapCrateIdentity => return null,
        });
        return h.end();
    }

    /// The value that an earlier run made, if it would be made again. It stands in `around`, items with the same text
    /// as then.
    pub fn take(k: *Keep, comptime T: type, name: u128, around: []const u32, nodes: anytype) !?T {
        const bytes = try k.reuse.piece(name) orelse return null;
        var in = try In.read(k, bytes);
        if (!try in.resolve(around)) {
            k.reuse.drop(name);
            return null;
        }
        const list = try k.a.alloc(Node, in.t.nodes.len);
        for (in.t.nodes, list) |x, *to| to.* = try nodes.known(x);
        in.nodes = list;
        return try in.value(T);
    }

    /// The function that an earlier run read under this name, whether what it said of it holds or not.
    pub fn called(k: *Keep, name: u128) !Called {
        // An edit can remove the old target while leaving the call intact.
        // Resolve only the definitions in its input terms before selecting again.
        var in = try In.read(k, k.reuse.last(name) orelse return error.StaleRead);
        var r: squeeze.ReaderBy(*In) = .{ .by = &in, .bytes = in.rest };
        const raw = (try r.one(k.a, ?Called)) orelse return error.StaleRead;
        try in.make();
        return .{ .term = in.term(raw.term), .env = in.term(raw.env) };
    }

    /// `from` is what it was made from. One that names something of this run alone is made again in each.
    pub fn put(
        k: *Keep,
        comptime T: type,
        what: What,
        name: u128,
        from: reads.Ref,
        around: []const u32,
        nodes: []const ?u128,
        subject: ?Called,
        value: *const T,
    ) !void {
        k.made[@backingInt(what)] += 1;
        k.reuse.drop(name);
        if (from == reads.Ref.faulty) return;
        var arena: std.heap.ArenaAllocator = .init(k.a);
        defer arena.deinit();
        var out: Out = .{ .k = k, .a = arena.allocator(), .numbers = nodes };
        for (around) |i| _ = try out.item(@fromBackingInt(i));
        var w: squeeze.WriterBy(*Out) = .{ .by = &out, .a = out.a };
        try w.one(?Called, &subject);
        try w.one(T, value);
        if (out.failed) |err| return if (err == error.OutOfMemory) error.OutOfMemory;
        var all: squeeze.Writer = .{ .by = {}, .a = out.a };
        try all.one(
            Tables,
            &.{
                .homes = out.homes.items,
                .defs = out.defs.items,
                .nodes = out.nodes.items,
                .texts = out.texts.items,
                .words = out.words.items,
            },
        );
        try all.bytes.appendSlice(out.a, w.bytes.items);
        try k.reuse.keepPiece(name, from, all.bytes.items);
    }
};

fn moved(comptime V: type) bool {
    return V == Item or V == Node or V == Def or V == Term;
}

const Out = struct {
    k: *Keep,
    a: A,
    /// By `Node`.
    numbers: []const ?u128,
    homes: ArrayList(Home) = .empty,
    home_of: Map(Item, u32) = .empty,
    defs: ArrayList(u128) = .empty,
    def_of: Map(Def, u32) = .empty,
    nodes: ArrayList(u128) = .empty,
    node_of: Map(Node, u32) = .empty,
    texts: ArrayList(S) = .empty,
    /// Of each term that not every program knows: how many words follow, its tag, and those of its parts.
    words: ArrayList(u32) = .empty,
    terms: Map(Term, u32) = .empty,
    /// `squeeze` asks for numbers where nothing can fail.
    failed: ?Failure = null,

    const Failure = error{ OutOfMemory, OnlyHere };

    pub fn moves(comptime V: type) bool {
        return moved(V);
    }

    pub fn out(o: *Out, comptime V: type, v: V) V {
        return (switch (V) {
            Item => o.item(v),
            Node => o.node(v),
            Def => o.definition(v),
            Term => o.term(v),
            else => comptime unreachable,
        }) catch |err| {
            o.failed = err;
            return v;
        };
    }

    fn item(o: *Out, x: Item) Failure!Item {
        const slot = try o.home_of.getOrPut(o.a, x);
        if (!slot.found_existing) {
            slot.value_ptr.* = @intCast(o.homes.items.len);
            try o.homes.append(o.a, o.k.homes[@backingInt(x)]);
        }
        return @fromBackingInt(slot.value_ptr.*);
    }

    fn node(o: *Out, x: Node) Failure!Node {
        const slot = try o.node_of.getOrPut(o.a, x);
        if (!slot.found_existing) {
            slot.value_ptr.* = @intCast(o.nodes.items.len);
            try o.nodes.append(o.a, o.numbers[@backingInt(x)] orelse return error.OnlyHere);
        }
        return @fromBackingInt(slot.value_ptr.*);
    }

    fn definition(o: *Out, d: Def) Failure!Def {
        if (d == Def.none) return d;
        if (d.isMade()) return error.OnlyHere;
        const slot = try o.def_of.getOrPut(o.a, d);
        if (!slot.found_existing) {
            slot.value_ptr.* = @intCast(o.defs.items.len);
            try o.defs.append(o.a, o.k.reuse.facts.name(d));
        }
        return .fromRaw(slot.value_ptr.*);
    }

    fn term(o: *Out, t: Term) Failure!Term {
        if (ty.isKnown(t)) return t;
        if (o.terms.get(t)) |n| return @fromBackingInt(n);
        var w: ArrayList(u32) = .empty;
        const kind = o.k.ts.get(t);
        try w.append(o.a, @backingInt(meta.activeTag(kind)));
        switch (kind) {
            .prim => return error.OnlyHere,
            .list => |args| for (args) |x| try o.word(&w, x),
            inline else => |x| inline for (comptime meta.fieldNames(@TypeOf(x))) |name| try o.word(&w, @field(x, name)),
        }
        const n: u32 = @intCast(ty.known_terms + o.terms.count());
        try o.terms.put(o.a, t, n);
        try o.words.append(o.a, @intCast(w.items.len));
        try o.words.appendSlice(o.a, w.items);
        return @fromBackingInt(n);
    }

    fn word(o: *Out, w: *ArrayList(u32), v: anytype) Failure!void {
        switch (@TypeOf(v)) {
            Term => try w.append(o.a, @backingInt(try o.term(v))),
            ty.Arg => try w.append(o.a, @as([1]u32, @bitCast(ty.Arg.of(v.sort, try o.term(v.term()))))[0]),
            Def => try w.append(o.a, (try o.definition(v)).raw()),
            ids.Symbol => {
                try w.append(o.a, @intCast(o.texts.items.len));
                try o.texts.append(o.a, o.k.symbols.get(v));
            },
            else => try w.append(o.a, @as([1]u32, @bitCast(v))[0]),
        }
    }
};

const In = struct {
    k: *Keep,
    t: Tables,
    rest: S,
    items: []const u32 = &.{},
    defs: []const Def = &.{},
    nodes: []const Node = &.{},
    terms: []const Term = &.{},

    pub fn moves(comptime V: type) bool {
        return moved(V);
    }

    pub fn in(i: *In, comptime V: type, v: V) V {
        return switch (V) {
            Item => @fromBackingInt(i.items[@backingInt(v)]),
            Node => i.nodes[@backingInt(v)],
            Def => i.definition(v),
            // Only Called contains terms. A hit needs its edges, not the types of the call.
            Term => v,
            else => comptime unreachable,
        };
    }

    fn definition(i: *const In, d: Def) Def {
        return if (d == Def.none) d else i.defs[d.raw()];
    }

    fn term(i: *const In, t: Term) Term {
        return if (ty.isKnown(t)) t else i.terms[@backingInt(t) - ty.known_terms];
    }

    fn read(k: *Keep, bytes: S) !In {
        var r: squeeze.Reader = .{ .by = {}, .bytes = bytes };
        const tables = try r.one(k.a, Tables);
        return .{ .k = k, .t = tables, .rest = r.bytes };
    }

    fn lookup(i: *const In, name: u128) ?Def {
        return facts.lower(name) orelse i.k.defs.get(name);
    }

    /// Reusing an answer requires every definition, including the selected target.
    fn resolve(i: *In, around: []const u32) !bool {
        const k = i.k;
        const items = try k.a.alloc(u32, i.t.homes.len);
        for (i.t.homes, items) |x, *to| {
            to.* = k.items.get(x.name) orelse return false;
            if (k.homes[to.*].text != x.text) return false;
        }
        for (around, 0..) |own, n| if (n >= items.len or items[n] != own) return false;
        i.items = items;
        const defs = try k.a.alloc(Def, i.t.defs.len);
        for (i.t.defs, defs) |x, *to| to.* = i.lookup(x) orelse return false;
        i.defs = defs;
        return true;
    }

    fn value(i: *In, comptime T: type) !T {
        var r: squeeze.ReaderBy(*In) = .{ .by = i, .bytes = i.rest };
        _ = try r.one(i.k.a, ?Called);
        return r.one(i.k.a, T);
    }

    fn make(i: *In) !void {
        const k = i.k;
        var out: ArrayList(Term) = .empty;
        var at: usize = 0;
        while (at < i.t.words.len) {
            const w = i.t.words[at + 1 ..][0..i.t.words[at]];
            at += 1 + w.len;
            i.terms = out.items;
            const tag: ty.Tag = @fromBackingInt(@as(meta.Tag(ty.Tag), @intCast(w[0])));
            try out.append(k.a, switch (tag) {
                .prim => return error.OutOfStep,
                .list => blk: {
                    const args = try k.a.alloc(ty.Arg, w.len - 1);
                    for (args, w[1..]) |*to, x| to.* = try i.field(ty.Arg, x);
                    break :blk try k.ts.list(args);
                },
                inline else => |name| blk: {
                    const P = @FieldType(ty.Kind, @tagName(name));
                    var x: P = undefined;
                    inline for (comptime meta.fieldNames(P), 1..) |f, n| {
                        @field(x, f) = try i.field(@FieldType(P, f), w[n]);
                    }
                    // The auto traits of an object stand by their numbers.
                    if (name == .dynamic) x.preds = try i.sorted(x.preds);
                    break :blk try k.ts.make(@unionInit(ty.Kind, @tagName(name), x));
                },
            });
        }
        i.terms = out.items;
    }

    fn field(i: *const In, comptime F: type, x: u32) !F {
        return switch (F) {
            Term => i.term(@fromBackingInt(x)),
            ty.Arg => blk: {
                const arg: ty.Arg = @bitCast([1]u32{x});
                break :blk .of(arg.sort, i.term(arg.term()));
            },
            Def => if (x == Def.none.raw()) Def.none else i.lookup(i.t.defs[x]) orelse return error.StaleRead,
            ids.Symbol => try i.k.symbols.intern(i.t.texts[x]),
            else => @bitCast([1]u32{x}),
        };
    }

    fn sorted(i: *const In, preds: Term) !Term {
        const ts = i.k.ts;
        const list = try i.k.a.dupe(ty.Arg, ts.items(preds));
        const first = for (list, 0..) |x, n| {
            if (ts.tag(x.term()) == .exists_auto) break n;
        } else return preds;
        std.mem.sort(ty.Arg, list[first..], ts, struct {
            fn before(t: ty.Types, x: ty.Arg, y: ty.Arg) bool {
                return t.get(x.term()).exists_auto.trait.raw() < t.get(y.term()).exists_auto.trait.raw();
            }
        }.before);
        return ts.list(list);
    }
};

/// By item, a digest of its tokens and of those that its macro calls gave, with where each came from. Spaces and plain
/// comments count for nothing.
fn written(a: A, uses: *const Uses) ![]const u128 {
    const o = uses.o;
    const sums = try a.alloc(Quick, o.definitions.len);
    defer a.free(sums);
    @memset(sums, .{});
    var known: Map(ids.Symbol, u64) = .empty;
    defer known.deinit(a);
    for (o.homes, 0..) |*home, i| {
        const b: ids.Buffer = @fromBackingInt(@as(u32, @intCast(i)));
        const v = o.c.view(b);
        const source = o.isSource(b);
        const outer: ?ids.Span = if (home.outer) |x|
            .{ .buffer = x.buffer, .token = @backingInt(o.c.ast(x.buffer).token(x.node)) }
        else
            null;
        for (v.tokens.tags, 0..) |tag, n| {
            const token: u32 = @intCast(n);
            const owner = o.owner(b, token);
            const x = &o.definitions[owner];
            const h = &sums[owner];
            const text = v.tokens.text.at(token);
            const word = try known.getOrPut(a, text);
            if (!word.found_existing) word.value_ptr.* = std.hash.Wyhash.hash(0, o.c.text(text));
            const own = x.place.buffer == b;
            h.word(@as(u64, @backingInt(tag)) << 40 |
                @as(u64, @intFromBool(o.hidden(b, token))) << 33 |
                @as(u64, @intFromBool(own)) << 32 |
                if (own) token - x.extent.first else token);
            h.word(word.value_ptr.*);
            if (source) continue;
            for ([_]?ids.Span{ outer, uses.written(b, token) }) |span| if (span) |at| {
                const maker = &o.definitions[o.owner(at.buffer, at.token)];
                h.bytes(maker.id);
                h.word(at.token -% maker.extent.first);
            } else h.word(0);
        }
    }
    const out = try a.alloc(u128, sums.len);
    for (sums, out) |*h, *to| to.* = h.end();
    return out;
}

/// Native decisions depend on all reachable bodies. The caller supplies
/// the exact crate digest, with its dependencies and the names and lines of its files.
pub const Decision = struct {
    definition: S,
    arguments: ?u128,
    ordinal: u32,
    value: @import("fact.zig").Value,

    pub fn read(a: A, k: reuse.Keeping, key_: u128) !?[]const Decision {
        const bytes = try k.reuse.piece(key_) orelse return null;
        var r: squeeze.Reader = .{ .by = {}, .bytes = bytes };
        return try r.one(a, []const Decision);
    }

    pub fn write(a: A, k: reuse.Keeping, key_: u128, decisions: []const Decision) !void {
        var w: squeeze.Writer = .{ .by = {}, .a = a };
        try w.one([]const Decision, &decisions);
        try k.reuse.keepPiece(key_, reads.Ref.none, w.bytes.items);
    }
};

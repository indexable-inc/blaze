//! Index by the facts selection needs. A candidate whose arguments failed
//! still reaches the solver, where asking for its header replays the error.
const std = @import("std");
const IdMap = @import("../map.zig").Map;
const ids = @import("../ids.zig");
const query = @import("../types/query.zig");
const Def = ids.Def;
const SelfKey = query.SelfKey;
const Shape = @import("../types/match.zig").Shape;
const reads = @import("../types/reads.zig");
const Reads = reads.Reads;
const ArrayList = std.ArrayList;
const impl_topic = @backingInt(@import("../types/cache.zig").Topic.impl);
const A = std.mem.Allocator;

pub const Key = extern struct {
    owner: u32,
    tag: u32,
    payload: u32,
    /// The name that a search asks for, or `.empty` where it takes any.
    name: ids.Symbol = .empty,

    pub fn keyed(tr: Def, k: SelfKey) Key {
        const payload: u32 = switch (k) {
            .any, .slice, .array => 0,
            inline .prim, .ref, .ptr => |v| @backingInt(v),
            .arbitrary_int => |v| @as(u32, v.bits) | (@as(u32, @intFromBool(v.signed)) << 7),
            .def => |v| v.raw(),
            .dynamic => |v| (v orelse Def.none).raw(),
            .tuple, .fn_ptr => |v| v,
        };
        return .{ .owner = tr.raw(), .tag = @backingInt(std.meta.activeTag(k)), .payload = payload };
    }

    pub fn all(tr: Def) Key {
        return .{ .owner = tr.raw(), .tag = 256, .payload = 0 };
    }

    pub fn member(sym: ids.Symbol) Key {
        return .{ .owner = Def.none.raw(), .tag = 257, .payload = 0, .name = sym };
    }

    /// What inherent impls of `k` call `sym`.
    pub fn own(k: SelfKey, sym: ids.Symbol) Key {
        var key = if (k == .any) all(Def.none) else keyed(Def.none, k);
        key.name = sym;
        return key;
    }

    pub const provider_tag: u32 = 259;
    pub const ProviderKind = enum(u2) { hook, internal, exported };

    pub fn failed(sym: ids.Symbol) Key {
        return .{ .owner = Def.none.raw(), .tag = 258, .payload = 0, .name = sym };
    }

    pub fn provider(kind: ProviderKind, sym: ids.Symbol) reads.Bucket {
        return .{ Def.none.raw(), provider_tag, @backingInt(kind), @backingInt(sym) };
    }
};

const Range = struct { start: u32, len: u32 };

/// Shapes stand beside the candidates in one column: a scan touches eight
/// bytes for each one it refuses. They fill on first use, because asking for
/// every header while indexing would run into cycles.
const Shapes = []std.atomic.Value(u64);

const Bucket = struct { defs: []const Def = &.{}, shapes: Shapes = &.{} };

pub const Viewer = struct { crate: *const anyopaque, sees: *const fn (*const anyopaque, ids.Crate) bool };

pub const ImplIterator = struct {
    now: Bucket,
    later: Bucket = .{},
    at: usize = 0,
    /// Who asks. An impl that this crate cannot see is no candidate.
    from: ?Viewer = null,
    /// Candidates whose known shape excludes this one are skipped.
    want: Shape = .{},
    /// A shape is of the impl's header, so to skip one is to read that.
    reads: ?*Reads = null,

    pub fn next(it: *ImplIterator) ?Def {
        while (true) {
            for (it.now.defs[it.at..], it.now.shapes[it.at..], it.at + 1..) |d, *shape, after| {
                if (it.from) |v| if (!v.sees(v.crate, d.owner())) continue;
                if (it.want.excludes(.{ .lanes = shape.load(.monotonic) })) {
                    if (it.reads) |r| r.step(d, impl_topic);
                    continue;
                }
                it.at = after;
                return d;
            }
            if (it.later.defs.len == 0) {
                it.at = it.now.defs.len;
                return null;
            }
            it.now = it.later;
            it.later = .{};
            it.at = 0;
        }
    }

    /// Record the shape of the candidate that `next` returned last.
    pub fn learn(it: *ImplIterator, shape: Shape) void {
        const slot = &it.now.shapes[it.at - 1];
        if (slot.load(.monotonic) == 0) slot.store(shape.lanes, .monotonic);
    }
};

/// An item that an inherent impl got.
pub const New = struct { impl: Def, item: Def, name: ids.Symbol };

pub const Index = struct {
    /// Whoever maps an image sets it.
    pub const unsaved = .{"base"};
    base: ?*const Index = null,
    ranges: IdMap(Key, Range) = .empty,
    defs: []const Def = &.{},
    shapes: Shapes = &.{},
    unplaced: ArrayList(Def) = .empty,

    pub fn build(self: *Index, q: anytype, defs: []const Def) query.Error!void {
        var scratch = std.heap.ArenaAllocator.init(q.types.allocator());
        defer scratch.deinit();
        var b: Builder = .{ .a = q.a, .scratch = scratch.allocator() };
        b.index.base = self.base;
        if (self.base) |base| try b.index.unplaced.appendSlice(q.a, base.unplaced.items);
        for (defs) |d| {
            if (d != Def.none) switch (q.kind(d)) {
                .impl => {
                    const path = q.node(d).item_impl.trait;
                    var tr = Def.none;
                    if (path != .none) {
                        if (q.path(d, path)) |p| {
                            // The names step has the fault, which can be the want of a script's output.
                            if (p.res == .err) {
                                try b.refuse(q.report(d, .blocked, "refused name"), d);
                                continue;
                            }
                            if (p.unresolved == 0 and
                                p.res == .def and
                                (q.kind(p.res.def) == .trait or q.kind(p.res.def) == .trait_alias))
                            {
                                tr = p.res.def;
                            }
                        }
                        if (tr == Def.none) {
                            try b.reject(q, d, "unresolved impl trait");
                            continue;
                        }
                    }
                    // A failed self type may match any receiver for this trait.
                    var reported = false;
                    const k: SelfKey = if (q.typeOf(d)) |t| SelfKey.of(q.types, t) else |err| switch (err) {
                        error.OutOfMemory, error.GapTermSpace => return err,
                        error.Reported => blk: {
                            reported = true;
                            break :blk .any;
                        },
                        error.Cycle => .any,
                    };
                    if (tr == Def.none and k == .any) {
                        if (reported) {
                            try b.refuse(error.Reported, d);
                        } else {
                            try b.reject(q, d, "unresolved inherent impl self type");
                        }
                        for (q.children(d)) |item| try b.add(.failed(q.name(item)), d);
                        continue;
                    }
                    try b.add(.keyed(tr, k), d);
                    try b.add(.all(tr), d);
                    if (tr == Def.none) {
                        for (q.children(d)) |item| {
                            if (q.name(item) == .empty) continue;
                            try b.add(.own(k, q.name(item)), item);
                            try b.add(.own(.any, q.name(item)), item);
                        }
                    }
                },
                .trait => {
                    for (try @import("data.zig").members(q, d, .associated)) |item| try b.add(.member(q.name(item)), d);
                },
                .module,
                .struct_,
                .union_,
                .enum_,
                .variant,
                .constructor,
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
                .closure,
                .anon_const,
                .opaque_type,
                .param_impl,
                .use,
                .extern_crate,
                .foreign_mod,
                .global_asm,
                .macro,
                => {},
            };
        }
        self.* = try b.finish();
    }

    /// New items of inherent impls that are here, and their names. No other item of the crates here is called so. Gives
    /// the keys that say something else now, or null where an impl of `items` is not found by its type.
    pub fn extend(self: *Index, a: A, items: []const New) A.Error!?[]const Key {
        if (items.len == 0) return &.{};
        const homes = try a.alloc(?Key, items.len);
        @memset(homes, null);
        var it = self.ranges.iterator();
        while (it.next()) |e| {
            const k = e.key_ptr.*;
            // Those of the index's own come after `SelfKey`'s.
            if (k.owner != Def.none.raw() or k.name != .empty or k.tag >= Key.all(.none).tag) continue;
            for (self.defs[e.value_ptr.start..][0..e.value_ptr.len]) |d| {
                for (items, homes) |x, *home| {
                    if (x.impl == d) {
                        home.* = k;
                    }
                }
            }
        }
        var defs: ArrayList(Def) = .empty;
        try defs.appendSlice(a, self.defs);
        const keys = try a.alloc(Key, 2 * items.len);
        for (items, homes, 0..) |x, home, i| {
            for ([_]Key{ home orelse return null, .all(.none) }, keys[2 * i ..][0..2]) |k, *key| {
                key.* = k;
                key.name = x.name;
                const start: u32 = @intCast(defs.items.len);
                // An earlier one of `items` is only in `defs`.
                if (self.ranges.get(key.*)) |r| {
                    for (0..r.len) |n| try defs.append(a, defs.items[r.start + n]);
                } else if (self.base) |base| try defs.appendSlice(a, base.get(key.*));
                try defs.append(a, x.item);
                try self.ranges.put(a, key.*, .{ .start = start, .len = @intCast(defs.items.len - start) });
            }
        }
        const shapes = try a.alloc(std.atomic.Value(u64), defs.items.len);
        @memcpy(shapes[0..self.shapes.len], self.shapes);
        // Only an impl has one.
        @memset(shapes[self.shapes.len..], .init(0));
        self.defs = defs.items;
        self.shapes = shapes;
        return keys;
    }

    /// Takes out what is `gone`, and puts in the impls and traits among `added`. Gives the keys that say something else
    /// now, or null where one of these has no place.
    pub fn renew(self: *Index, q: anytype, gone: []const Def, added: []const Def) query.Error!?[]const Key {
        var keys: ArrayList(Key) = .empty;
        const indexed = struct {
            fn any(w: @TypeOf(q), list: []const Def) bool {
                return for (list) |d| {
                    if (w.kind(d) == .impl or w.kind(d) == .trait) break true;
                } else false;
            }
        }.any;
        if (indexed(q, gone)) {
            var without: std.AutoHashMapUnmanaged(Def, void) = .empty;
            defer without.deinit(q.a);
            for (gone) |d| try without.put(q.a, d, {});
            const defs = try q.a.dupe(Def, self.defs);
            var it = self.ranges.iterator();
            while (it.next()) |e| {
                const range = e.value_ptr;
                var kept: u32 = 0;
                for (range.start..range.start + range.len) |i| {
                    if (!without.contains(defs[i])) {
                        defs[range.start + kept] = defs[i];
                        self.shapes[range.start + kept].store(self.shapes[i].load(.monotonic), .monotonic);
                        kept += 1;
                    }
                }
                if (kept == range.len) continue;
                range.len = kept;
                try keys.append(q.a, e.key_ptr.*);
            }
            self.defs = defs;
        }
        if (indexed(q, added)) {
            const under = try q.a.create(Index);
            under.* = self.*;
            var top: Index = .{ .base = under };
            try top.build(q, added);
            if (top.unplaced.items.len != under.unplaced.items.len) return null;
            var it = top.ranges.keyIterator();
            while (it.next()) |key| try keys.append(q.a, key.*);
            self.* = top;
        }
        return keys.items;
    }

    fn bucket(self: *const Index, k: Key) Bucket {
        const range = self.ranges.get(k) orelse return if (self.base) |base| base.bucket(k) else .{};
        return .{ .defs = self.defs[range.start..][0..range.len], .shapes = self.shapes[range.start..][0..range.len] };
    }

    fn get(self: *const Index, k: Key) []const Def {
        return self.bucket(k).defs;
    }

    pub fn implsOf(self: *const Index, tr: Def, k: SelfKey) ImplIterator {
        if (k == .any) return .{ .now = self.bucket(.all(tr)) };
        return .{ .now = self.bucket(.keyed(tr, k)), .later = self.bucket(.keyed(tr, .any)) };
    }

    pub fn blanketImpls(self: *const Index, tr: Def) ImplIterator {
        return .{ .now = self.bucket(.keyed(tr, .any)) };
    }

    pub fn inherentImpls(self: *const Index, k: SelfKey) []const Def {
        return self.get(if (k == .any) .all(Def.none) else .keyed(Def.none, k));
    }

    /// The items called `sym` in those impls, in the same order.
    pub fn inherentItems(self: *const Index, k: SelfKey, sym: ids.Symbol) []const Def {
        // Without a name the key is that of the impls themselves.
        if (sym == .empty) return &.{};
        return self.get(.own(k, sym));
    }

    /// Inherent impls that could belong to any type because their own failed.
    /// Only a lookup of one of their members is in doubt.
    pub fn failedInherent(self: *const Index, sym: ids.Symbol) []const Def {
        return self.get(.failed(sym));
    }

    pub fn traitsWithMember(self: *const Index, sym: ids.Symbol) []const Def {
        return self.get(.member(sym));
    }
};

const Builder = struct {
    a: A,
    scratch: A,
    index: Index = .{},
    links: ArrayList(Link) = .empty,

    const Link = struct { prev: u32, def: Def };

    fn reject(b: *Builder, q: anytype, d: Def, reason: []const u8) A.Error!void {
        return b.refuse(q.fail(d, reason), d);
    }

    /// `said` is what the report of why gave.
    fn refuse(b: *Builder, said: anyerror, d: Def) A.Error!void {
        try b.index.unplaced.append(b.a, d);
        if (said == error.OutOfMemory) return error.OutOfMemory;
    }

    fn add(b: *Builder, key: Key, d: Def) A.Error!void {
        const entry = try b.index.ranges.getOrPut(b.a, key);
        const r = entry.value_ptr;
        if (!entry.found_existing) {
            r.* = .{ .start = 0, .len = 0 };
            // Copy only the buckets this root extends.
            if (b.index.base) |base| for (base.get(key)) |prior| try b.appendDef(r, prior);
        }
        return b.appendDef(r, d);
    }

    fn appendDef(b: *Builder, r: *Range, d: Def) A.Error!void {
        // A trait can declare the same spelling in two namespaces.
        if (r.len != 0 and b.links.items[r.start].def == d) return;
        if (b.links.items.len >= std.math.maxInt(u32)) return error.OutOfMemory;
        try b.links.append(b.scratch, .{ .prev = r.start, .def = d });
        r.start = @intCast(b.links.items.len - 1);
        r.len += 1;
    }

    fn finish(b: *Builder) A.Error!Index {
        const out = try b.a.alloc(Def, b.links.items.len);
        var offset: u32 = 0;
        var it = b.index.ranges.valueIterator();
        while (it.next()) |r| {
            var link = r.start;
            r.start = offset;
            offset += r.len;
            var end = offset;
            while (end != r.start) {
                end -= 1;
                const current = b.links.items[link];
                out[end] = current.def;
                link = current.prev;
            }
        }
        b.index.defs = out;
        b.index.shapes = try b.a.alloc(std.atomic.Value(u64), out.len);
        @memset(b.index.shapes, .init(0));
        return b.index;
    }
};

test "rust.items cross-crate candidate buckets isolate constructors and include blanket impls once" {
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    var b: Builder = .{ .a = arena.allocator(), .scratch = arena.allocator() };
    const tr = Def.fromRaw(7);
    const first = try Def.init(@fromBackingInt(1), 7);
    const second = try Def.init(@fromBackingInt(2), 7);
    const k: SelfKey = .{ .dynamic = first };
    const sym: ids.Symbol = @fromBackingInt(8);
    try b.add(.member(sym), tr);
    try b.add(.member(sym), tr);
    try b.add(.member(sym), first);
    try b.add(.keyed(tr, k), first);
    try b.add(.all(tr), first);
    try b.add(.keyed(tr, .any), second);
    try b.add(.all(tr), second);
    try b.add(.keyed(Def.none, k), second);
    try b.add(.own(k, sym), second);
    const index = try b.finish();
    var child: Builder = .{ .a = b.a, .scratch = b.scratch, .index = .{ .base = &index } };
    try child.add(.member(sym), second);
    const merged = try child.finish();
    try t.expectEqualSlices(Def, &.{ tr, first, second }, merged.traitsWithMember(sym));
    try t.expectEqualSlices(Def, &.{second}, merged.inherentImpls(k));
    try t.expectEqualSlices(Def, &.{ tr, first }, index.traitsWithMember(sym));
    try t.expectEqualSlices(Def, &.{second}, index.inherentImpls(k));
    try t.expectEqualSlices(Def, &.{second}, merged.inherentItems(k, sym));
    try t.expectEqualSlices(Def, &.{}, merged.inherentItems(k, .empty));
    try t.expectEqualSlices(Def, &.{}, merged.inherentItems(.{ .dynamic = second }, sym));
    var blanket = merged.blanketImpls(tr);
    try t.expectEqual(second, blanket.next().?);
    try t.expect(blanket.next() == null);
    for ([_]SelfKey{ k, .any }) |key| {
        var it = index.implsOf(tr, key);
        try t.expectEqual(first, it.next().?);
        try t.expectEqual(second, it.next().?);
        try t.expect(it.next() == null);
    }
    for ([_]SelfKey{ .{ .dynamic = null }, .{ .dynamic = second }, .{ .def = first } }) |key| {
        var it = index.implsOf(tr, key);
        try t.expectEqual(second, it.next().?);
        try t.expect(it.next() == null);
    }
}

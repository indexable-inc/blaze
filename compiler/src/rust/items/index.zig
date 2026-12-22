//! Retain failed headers in candidate lists so selection reports the cached
//! failure only for goals whose trait and outer self constructor could match.
const std = @import("std");
const ids = @import("../ids.zig");
const query = @import("query.zig");
const Def = ids.Def;
const SelfKey = query.SelfKey;
const A = std.mem.Allocator;

const Key = struct {
    owner: u32,
    tag: u32,
    payload: u32,

    fn keyed(tr: Def, k: SelfKey) Key {
        const payload: u32 = switch (k) {
            .any, .slice, .array => 0,
            inline .prim, .ref, .ptr => |v| @backingInt(v),
            .def => |v| v.raw(),
            .dynamic => |v| (v orelse Def.none).raw(),
            .tuple, .fn_ptr => |v| v,
        };
        return .{ .owner = tr.raw(), .tag = @backingInt(std.meta.activeTag(k)), .payload = payload };
    }

    fn all(tr: Def) Key {
        return .{ .owner = tr.raw(), .tag = 256, .payload = 0 };
    }

    fn unknown(k: Key) Key {
        return .{ .owner = Def.none.raw(), .tag = k.tag + 512, .payload = k.payload };
    }

    fn failed(sym: ids.Symbol) Key {
        return .{ .owner = Def.none.raw(), .tag = 258, .payload = @backingInt(sym) };
    }

    fn member(sym: ids.Symbol) Key {
        return .{ .owner = Def.none.raw(), .tag = 257, .payload = @backingInt(sym) };
    }
};

const Range = struct { start: u32, len: u32 };

pub const ImplIterator = struct {
    exact: []const Def,
    blanket: []const Def = &.{},

    unknown: []const Def = &.{},
    unknown_blanket: []const Def = &.{},

    pub fn next(it: *ImplIterator) ?Def {
        while (it.exact.len == 0) {
            if (it.blanket.len + it.unknown.len + it.unknown_blanket.len == 0) return null;
            it.exact = it.blanket;
            it.blanket = it.unknown;
            it.unknown = it.unknown_blanket;
            it.unknown_blanket = &.{};
        }

        const result = it.exact[0];
        it.exact = it.exact[1..];
        return result;
    }
};

pub const Index = struct {
    ranges: std.AutoHashMapUnmanaged(Key, Range) = .empty,
    defs: []const Def = &.{},

    pub fn build(self: *Index, q: anytype, defs: []const Def) query.Error!void {
        var scratch = std.heap.ArenaAllocator.init(q.types.allocator());
        defer scratch.deinit();
        var b: Builder = .{ .a = q.a, .scratch = scratch.allocator() };
        for (defs) |d| switch (q.kind(d)) {
            .impl => {
                const im = q.impl(d) catch |err| switch (err) {
                    error.OutOfMemory => return err,
                    error.Reported, error.Cycle => {
                        try b.failedHeader(q, d);
                        continue;
                    },
                };
                const k = SelfKey.of(q.types, im.self);
                const tr = if (im.trait) |t| t.def else Def.none;
                // Eligibility is checked by coherence. In particular, primitive
                // impls may be declared outside the crate defining the lang items.
                if (tr == Def.none and k == .any) {
                    if (q.fail(d, "unresolved inherent impl self type") == error.OutOfMemory) return error.OutOfMemory;
                    try b.failedHeader(q, d);
                    continue;
                }
                try b.add(.keyed(tr, k), d);
                try b.add(.all(tr), d);
            },
            .trait => {
                for (q.children(d)) |item| switch (q.kind(item)) {
                    .assoc_fn, .assoc_type, .assoc_const => try b.add(.member(q.name(item)), d),
                    else => continue,
                };
            },
            .module, .struct_, .union_, .enum_, .variant, .constructor, .trait_alias, .type_alias, .foreign_type, .fn_, .const_, .static, .assoc_type, .assoc_fn, .assoc_const, .field, .param_type, .param_const, .param_lifetime, .closure, .anon_const, .opaque_type, .param_impl, .use, .extern_crate, .foreign_mod, .global_asm, .macro => {},
        };
        self.* = try b.finish();
    }

    fn get(self: *const Index, k: Key) []const Def {
        const range = self.ranges.get(k) orelse return &.{};
        return self.defs[range.start..][0..range.len];
    }

    pub fn implsOf(self: *const Index, tr: Def, k: SelfKey) ImplIterator {
        if (k == .any) return .{ .exact = self.get(.all(tr)), .unknown = self.get(.unknown(.all(tr))) };
        return .{ .exact = self.get(.keyed(tr, k)), .blanket = self.get(.keyed(tr, .any)), .unknown = self.get(.unknown(.keyed(tr, k))), .unknown_blanket = self.get(.unknown(.keyed(tr, .any))) };
    }

    pub fn failedInherent(self: *const Index, sym: ids.Symbol) []const Def {
        return self.get(.failed(sym));
    }

    pub fn inherentImpls(self: *const Index, k: SelfKey) []const Def {
        return self.get(if (k == .any) .all(Def.none) else .keyed(Def.none, k));
    }

    pub fn traitsWithMember(self: *const Index, sym: ids.Symbol) []const Def {
        return self.get(.member(sym));
    }
};

const Builder = struct {
    a: A,
    scratch: A,
    index: Index = .{},
    links: std.ArrayList(Link) = .empty,

    const Link = struct { prev: u32, def: Def };

    fn failedHeader(b: *Builder, q: anytype, d: Def) query.Error!void {
        const x = q.node(d).item_impl;
        const k = if (q.typeOf(d)) |t| SelfKey.of(q.types, t) else |err| switch (err) {
            error.OutOfMemory => return err,
            error.Cycle, error.Reported => outer: {
                const node = q.source(d).tree.get(x.self);
                const key: SelfKey = switch (node) {
                    .ty_slice => .slice,
                    .ty_array => .array,
                    .ty_ref => |r| .{ .ref = if (r.mutability == .mut) .mut else .not },
                    .ty_ptr => |r| .{ .ptr = if (r.mutability == .mut) .mut else .not },
                    .ty_tuple => |t| .{ .tuple = t.elems.len },
                    .ty_path => |p| path: {
                        const r = q.path(d, p.path) orelse break :path .any;
                        if (r.unresolved != 0) break :path .any;
                        if (r.res == .prim) break :path .{ .prim = r.res.prim };
                        if (r.res == .def) switch (q.kind(r.res.def)) {
                            .struct_, .enum_, .union_, .foreign_type => break :path .{ .def = r.res.def },
                            else => {},
                        };
                        break :path .any;
                    },
                    else => .any,
                };
                break :outer key;
            },
        };
        var tr = Def.none;
        if (x.trait != .none) {
            if (q.path(d, x.trait)) |r| {
                if (r.unresolved == 0 and r.res == .def and q.kind(r.res.def) == .trait) tr = r.res.def;
            }
            if (tr == Def.none) {
                try b.add(.unknown(.keyed(tr, k)), d);
                return b.add(.unknown(.all(tr)), d);
            }
        } else if (k == .any) {
            for (q.children(d)) |item| try b.add(.failed(q.name(item)), d);
        }
        try b.add(.keyed(tr, k), d);
        try b.add(.all(tr), d);
    }

    fn add(b: *Builder, key: Key, d: Def) A.Error!void {
        const entry = try b.index.ranges.getOrPut(b.a, key);
        const r = entry.value_ptr;
        if (!entry.found_existing) r.* = .{ .start = 0, .len = 0 };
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
    const index = try b.finish();
    try t.expectEqualSlices(Def, &.{ tr, first }, index.traitsWithMember(sym));
    try t.expectEqualSlices(Def, &.{second}, index.inherentImpls(k));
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

test "rust.items failed header stays visible only to matching goals" {
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const fixture = @import("fixture.zig");
    var symbols: @import("../symbols.zig").Symbols = undefined;
    try symbols.init(a);
    var global: @import("../types/ty.zig").Global = undefined;
    try global.init(a);
    var c = try fixture.parse(a, &symbols, "trait A {} trait B {} impl A for [Missing] {} impl B for u8 {}");
    var db = try @import("mod.zig").Database(fixture.Crate).init(a, &symbols, &global, &.{&c}, &.{c.count()}, 1);
    var q = db.worker(a, 0);
    try q.buildIndex();
    var bad = q.implsOf(c.named("A"), .slice);
    try t.expectError(error.Reported, q.impl(bad.next().?));
    var empty = q.implsOf(c.named("A"), .{ .prim = .u8 });
    try t.expect(empty.next() == null);
    var other = q.implsOf(c.named("B"), .any);
    _ = try q.impl(other.next().?);
    try t.expect(other.next() == null);
}

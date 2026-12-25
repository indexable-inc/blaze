//! How a parameter of the 2027 edition travels. Its type's syntax and what its path names decide it, never a query
//! about the type, so that a signature and the body below it agree and neither waits for the other.
const std = @import("std");
const t = @import("../syntax/tree.zig");
const defs = @import("defs.zig");
const Buffer = @import("../ids.zig").Buffer;
const testing = std.testing;

/// Count the receiver and skip parameters removed by cfg, as the signature does.
pub fn codeParam(names: anytype, place: defs.Place, i: usize) bool {
    const tree = &names.sources()[@backingInt(place.buffer)].tree;
    if (tree.tag(place.node) != .item_fn) return false;
    const f = tree.as(.item_fn, place.node);
    if (!f.flags.code_params) return false;
    var index: usize = 0;
    for (tree.list(f.params)) |n| {
        if (comptime @hasDecl(std.meta.Child(@TypeOf(names)), "active")) {
            if (!names.active(.{ .buffer = place.buffer, .node = n })) continue;
        }
        if (index == i) return tree.tag(n) == .param and tree.as(.param, n).code == .yes;
        index += 1;
    }
    return false;
}

/// Use the buffer of the parameter, including when a macro wrote the function.
pub fn at(names: anytype, buffer: Buffer) Paths(@TypeOf(names)) {
    return .{ .names = names, .buffer = buffer };
}

fn Paths(comptime Names: type) type {
    return struct {
        names: Names,
        buffer: Buffer,

        pub fn path(self: @This(), node: t.Index) ?defs.Partial {
            return self.names.path(.{ .buffer = self.buffer, .node = node });
        }
    };
}

/// Whether the parameter is a reference that its name looks through.
/// Never ask it for a function with a foreign ABI: that one takes its parameters as C does.
pub fn through(mode: t.Mode, tree: *const t.Tree, ty: t.Index, paths: anytype) bool {
    return switch (mode) {
        .rust, .keep => false,
        .change => true,
        .look => !direct(tree, ty, paths),
    };
}

/// An alias is not looked into.
fn direct(tree: *const t.Tree, ty: t.Index, paths: anytype) bool {
    var n = ty;
    while (true) {
        const node = tree.get(n);
        if (node == .ty_paren) {
            n = node.ty_paren.ty;
            continue;
        }
        if (node == .ty_pattern) {
            if (node.ty_pattern.ty == .none) return true;
            n = node.ty_pattern.ty;
            continue;
        }
        if (node == .ty_tuple) return node.ty_tuple.elems.len == 0;
        if (node != .ty_path) return node == .ty_ref or node == .ty_ptr or node == .ty_fn or node == .ty_never;
        const found: defs.Partial = paths.path(node.ty_path.path) orelse return false;
        if (found.unresolved != 0) return false;
        return switch (found.res) {
            .prim => |p| p != .str,
            .arbitrary_int => true,
            .def,
            .self_type,
            .qualified,
            .self_constructor,
            .local,
            .static_lifetime,
            .inferred_lifetime,
            .bound_lifetime,
            .label,
            .tool,
            .err,
            => false,
        };
    }
}

test "rust.names through distinguishes primitive names from aliases and preserves Rust parameters" {
    const front = @import("crate.zig");
    const fixture = struct {
        fn read(_: std.mem.Allocator, _: []const u8) anyerror![]const u8 {
            return
            \\type Alias = u32;
            \\trait Tr {}
            \\pub fn f<T>(a: u32, b: f64, c: bool, d: char, e: (), f: !, g: &T, h: *const T, i: fn(T), j: (u32),
            \\        k: Alias, l: T, m: str, n: [T], o: dyn Tr, p: impl Tr, q: (T, T)) {}
            ;
        }
    };
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const syms = try a.create(front.Symbols);
    try syms.init(a);
    for ([_]@import("../ids.zig").Edition{ .rust2024, .blaze, .blaze2027 }) |edition| {
        const c = try front.build(a, .{
            .symbols = syms,
            .id = @fromBackingInt(0),
            .name = "sample",
            .file = "lib.rs",
            .read = fixture.read,
            .edition = edition,
        });
        try testing.expectEqual(0, c.faults().len);
        const place = c.row(c.lookup(c.table.root, .values, try c.intern("f")).?.def).place;
        const tr = &c.sources()[@backingInt(place.buffer)].tree;
        const paths = at(&c, place.buffer);
        const params = tr.list(tr.as(.item_fn, place.node).params);
        try testing.expectEqual(17, params.len);
        for (params, 0..) |param, i| {
            const p = tr.as(.param, param);
            if (edition != .blaze2027) try testing.expectEqual(t.Mode.rust, p.mode);
            try testing.expectEqual(i >= 10 or (edition == .blaze2027 and i == 8), through(.look, tr, p.ty, paths));
            try testing.expect(through(.change, tr, p.ty, paths));
            try testing.expect(!through(.keep, tr, p.ty, paths));
            try testing.expect(!through(.rust, tr, p.ty, paths));
        }
    }
}

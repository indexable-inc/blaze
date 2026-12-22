const std = @import("std");
const ids = @import("../../ids.zig");
const tree = @import("../../syntax/tree.zig");
const tt = @import("../tt.zig");
const Crate = @import("../crate.zig").Crate;
const Place = @import("../defs.zig").Place;
const collect = @import("../collect.zig");
const A = std.mem.Allocator;
const Str = []const u8;
const Decision = enum { keep, remove, ordinary };
const Key = enum { derive, derive_const, @"test", bench, test_case, cfg_eval, cfg_accessible, define_opaque, contract_test, global_allocator, alloc_error_handler, contracts_ensures, contracts_requires, eii, unsafe_eii, eii_declaration, autodiff_forward, autodiff_reverse, offload_kernel };
const Pending = struct { item: Place, attr: Place, scope: ids.Def };
pub const State = struct {
    recursion_limit: ?usize = null,
    unresolved: std.AutoHashMapUnmanaged(Place, Str) = .empty,
    foreign_attrs: std.AutoHashMapUnmanaged(Place, Place) = .empty,
    allocator: ?Place = null,
    alloc_error: ?Place = null,
    derives: std.AutoHashMapUnmanaged(Place, bool) = .empty,
    defaults: std.AutoHashMapUnmanaged(Place, void) = .empty,
    opaque_items: std.ArrayList(Pending) = .empty,
    opaque_defs: std.AutoHashMapUnmanaged(Place, []const ids.Def) = .empty,
};
fn eq(a: Str, b: Str) bool {
    return std.mem.eql(u8, a, b);
}
fn testing(c: *const Crate) bool {
    for (c.options.cfg.flags) |flag| if (eq(flag, "test")) return true;
    return false;
}
pub const Resolved = struct { kind: Key, path: Place, result: @import("../defs.zig").Partial };
fn resolve(c: *Crate, scope: ids.Def, at: Place) !?Resolved {
    if (c.proc(at) != null) return null;
    const t = c.ast(at.buffer);
    const attr = t.as(.attr, at.node);
    const q = t.as(.path, attr.path);
    if (q.segments.len == 0) return null;
    var small: [8]ids.Symbol = undefined;
    const path = Place{ .buffer = at.buffer, .node = attr.path };
    const seg = c.segments(path, if (q.segments.len <= small.len) &small else try c.a.alloc(ids.Symbol, q.segments.len));
    const tok = t.token(t.list(q.segments)[0]);
    const site = collect.definition(c, c.view(at.buffer).tokens.context(@backingInt(tok)));
    const res = collect.markedPath(c, scope, site, seg, q.global == .yes) orelse return null;
    if (res.unresolved != 0 or res.res != .def) return null;
    const d = res.res.def;
    const key = c.home(d).metadata.items[d.index].builtin orelse return null;
    const name = c.text(if (key == .empty) c.row(d).name else key);
    const kind = std.meta.stringToEnum(Key, name) orelse return null;
    return .{ .kind = kind, .path = path, .result = res };
}

// A module may precede the extern declaration or re-export used in its
// attribute path. Only derive expansion is still valid after collection.
pub fn settleDerive(c: *Crate, scope: ids.Def, at: Place) !?bool {
    const entry = c.builtins.attributes.unresolved.fetchRemove(at) orelse return null;
    if (try resolve(c, scope, at)) |r| {
        if (r.kind == .derive or r.kind == .derive_const) {
            try c.record(r.path, r.result);
            return r.kind == .derive_const;
        }
    }
    try c.fault(at, .gap, entry.value);
    return null;
}

pub fn attribute(c: *Crate, scope: ids.Def, place: Place, at: Place, resolved: ?Resolved) !Decision {
    if (c.proc(at) != null) return .ordinary;
    const t = c.ast(at.buffer);
    const attr = t.as(.attr, at.node);
    const q = t.as(.path, attr.path);
    if (try @import("extra.zig").helper(c, scope, place, at)) return .keep;
    if (q.segments.len == 1 and q.global == .no and t.tag(place.node) == .variant and eq(c.view(at.buffer).word(@backingInt(t.token(t.list(q.segments)[0]))), "default")) {
        try c.builtins.attributes.defaults.put(c.a, at, {});
        return .keep;
    }
    const r = resolved orelse return .ordinary;
    const kind = r.kind;
    const name = @tagName(kind);
    try c.record(r.path, r.result);
    switch (kind) {
        .derive, .derive_const => {
            try c.builtins.attributes.derives.put(c.a, at, kind == .derive_const);
            return .keep;
        },
        .@"test", .bench, .test_case, .cfg_eval => {},
        .cfg_accessible => return .keep,
        .define_opaque => {
            try c.builtins.attributes.opaque_items.append(c.a, .{ .item = place, .attr = at, .scope = scope });
            return .keep;
        },
        .contract_test => {
            const start = @backingInt(attr.args.start);
            const end = @backingInt(attr.args.end);
            if (end > start and (end - start != 3 or !eq(c.view(at.buffer).word(start + 1), "skip"))) try c.fault(at, .invalid_attribute, name);
            if (start == end and testing(c)) try c.fault(at, .gap, "contract_test: property generator");
            return .keep;
        },
        .alloc_error_handler, .global_allocator => {
            const alloc = kind == .global_allocator;
            const tag = t.tag(place.node);
            const slot = if (alloc) &c.builtins.attributes.allocator else &c.builtins.attributes.alloc_error;
            if (tag != (if (alloc) tree.Tag.item_static else tree.Tag.item_fn) or attr.args.start != attr.args.end) try c.fault(at, .invalid_attribute, name) else if (slot.* != null) try c.fault(at, .duplicate, name) else {
                slot.* = place;
                if (alloc) try c.fault(at, .gap, "global_allocator: unmarked allocator trait");
            }
            return .keep;
        },
        .autodiff_forward, .autodiff_reverse, .offload_kernel, .contracts_ensures, .contracts_requires, .eii, .unsafe_eii, .eii_declaration => {
            const reason = switch (kind) {
                .autodiff_forward, .autodiff_reverse => "differentiation backend",
                .offload_kernel => "device compilation",
                .contracts_ensures, .contracts_requires => "function contract clauses",
                .eii, .unsafe_eii, .eii_declaration => "external implementation bindings",
                else => unreachable,
            };
            try c.fault(at, .gap, try std.fmt.allocPrint(c.a, "{s}: {s}", .{ name, reason }));
            return .keep;
        },
    }
    if (attr.args.start != attr.args.end) try c.fault(at, .invalid_attribute, name);
    // Collection already applies nested cfg before derives run.
    if (kind == .cfg_eval) return .keep;
    for (c.options.cfg.flags) |flag| if (std.mem.eql(u8, flag, "test")) {
        if (kind != .test_case and t.tag(place.node) != .item_fn) try c.fault(at, .invalid_attribute, name);
        try c.builtins.tests.append(c.a, .{ .place = place, .kind = switch (kind) {
            .@"test" => .unit,
            .bench => .bench,
            .test_case => .case,
            else => unreachable,
        } });
        return .keep;
    };
    return .remove;
}

test "rust.builtin test collection follows attribute identity and cfg" {
    const fixture = struct {
        fn read(_: A, _: []const u8) anyerror![]const u8 {
            return
            \\#[rustc_builtin_macro(test)] pub macro sample($t:item){}
            \\#[rustc_builtin_macro(bench)] pub macro measure($t:item){}
            \\#[sample] fn a(){}
            \\#[measure] fn b(x:&mut u32){}
            \\#[cfg(any())] #[sample] fn c(){}
            ;
        }
    };
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const syms = try a.create(tt.Symbols);
    try syms.init(a);
    defer syms.deinit();
    for ([_]bool{ false, true }) |enabled| {
        const c = try @import("../crate.zig").build(a, .{ .symbols = syms, .id = @fromBackingInt(0), .name = "sample", .file = "src/lib.rs", .read = fixture.read, .edition = .rust2024, .cfg = .{ .flags = if (enabled) &.{"test"} else &.{} } });
        try std.testing.expectEqual(0, c.faults().len);
        try std.testing.expectEqual(@as(usize, if (enabled) 2 else 0), c.builtins.tests.items.len);
    }
}

const Path = struct {
    segments: std.ArrayList(ids.Symbol) = .empty,
    global: bool = false,

    fn read(self: *Path, c: *Crate, v: tt.View, i: *u32, end: u32) !void {
        self.segments.clearRetainingCapacity();
        const tags = v.tokens.tags;
        self.global = i.* < end and tags[i.*] == .colon_colon;
        if (self.global) i.* += 1;
        while (true) {
            if (i.* >= end or !tt.ident(tags[i.*])) return error.InvalidAttributePath;
            try self.segments.append(c.a, try c.intern(v.word(i.*)));
            i.* += 1;
            if (i.* == end or tags[i.*] != .colon_colon) break;
            i.* += 1;
        }
    }
};
pub const Gate = struct {
    attr: Place,
    scope: ids.Def,
    path: Path,

    pub fn ready(g: Gate, c: *const Crate) bool {
        for ([_]@import("../defs.zig").Namespace{ .types, .values, .macros }) |ns| {
            const r = c.table.resolve(g.scope, ns, g.path.segments.items, g.path.global) orelse continue;
            if (r.unresolved == 0) return true;
        }
        return false;
    }

    pub fn reject(g: Gate, c: *Crate, p: Place) !void {
        const seg = g.path.segments.items;
        // Only a known module has a closed set of members after imports settle.
        if (seg.len > 1) {
            const parent = c.table.resolve(g.scope, .types, seg[0 .. seg.len - 1], g.path.global);
            if (parent) |r| if (r.unresolved == 0 and r.res == .def and c.row(r.res.def).kind == .module and r.res.def != g.scope) {
                return c.inactive.put(c.a, p, {});
            };
        }
        try c.fault(g.attr, .gap, "cfg_accessible: indeterminate path");
    }
};

pub fn guard(c: *Crate, scope: ids.Def, places: []const Place, results: []?Resolved) !?Gate {
    for (places, results) |at, *slot| {
        const t = c.ast(at.buffer);
        if (t.tag(at.node) != .attr) continue;
        slot.* = try resolve(c, scope, at);
        const resolved = slot.* orelse continue;
        if (resolved.kind != .cfg_accessible) continue;
        const args = t.as(.attr, at.node).args;
        const v = c.view(at.buffer);
        var i = @backingInt(args.start);
        const end = @backingInt(args.end);
        var gate: Gate = .{ .scope = scope, .attr = at, .path = .{} };
        if (i < end and v.tokens.tags[i] == .l_paren and v.mate[i] == end - 1) {
            i += 1;
            gate.path.read(c, v, &i, end - 1) catch |err| {
                if (err == error.OutOfMemory) return error.OutOfMemory;
                try c.fault(at, .invalid_attribute, "cfg_accessible");
                continue;
            };
            if (i == end - 1) {
                if (!gate.ready(c)) return gate;
                continue;
            }
        }
        try c.fault(at, .invalid_attribute, "cfg_accessible");
    }
    return null;
}

fn opaqueDefs(c: *Crate, x: Pending) ![]const ids.Def {
    const t = c.ast(x.attr.buffer);
    switch (t.get(x.item.node)) {
        .item_fn => |f| if (f.body == .none) return error.OpaqueRequiresBody,
        .item_const, .item_static => {},
        else => return error.OpaqueRequiresBody,
    }
    const args = t.as(.attr, x.attr.node).args;
    var i = @backingInt(args.start);
    const end = @backingInt(args.end);
    const v = c.view(x.attr.buffer);
    if (i >= end or v.tokens.tags[i] != .l_paren or v.mate[i] != end - 1) return error.InvalidOpaqueArguments;
    i += 1;
    var defs: std.ArrayList(ids.Def) = .empty;
    var path: Path = .{};
    while (i < end - 1) {
        try path.read(c, v, &i, end - 1);
        const r = c.table.resolve(x.scope, .types, path.segments.items, path.global) orelse return error.MissingOpaqueTarget;
        if (r.unresolved != 0 or r.res != .def) return error.QualifiedOpaqueTarget;
        try defs.append(c.a, r.res.def);
        if (i < end - 1 and v.tokens.tags[i] != .comma) return error.InvalidOpaqueArguments;
        i += 1;
    }
    if (defs.items.len == 0) return error.InvalidOpaqueArguments;
    return defs.items;
}

fn layoutConstructor(c: *Crate) !ids.Def {
    const layout = @import("input.zig").lang(c, c, "alloc_layout") orelse return error.MissingLayout;
    const h = c.home(layout);
    var found: ?ids.Def = null;
    for (h.rows.items(.kind), 0..) |kind, i| {
        if (kind != .assoc_fn) continue;
        const method = try ids.Def.init(h.options.id, @intCast(i));
        const row = h.row(method);
        for (h.attrs(method)) |at| {
            const tree_at = h.ast(at.buffer);
            if (tree_at.tag(at.node) != .attr) continue;
            const attr = tree_at.as(.attr, at.node);
            const v = h.view(at.buffer);
            if (!eq(v.word(@backingInt(tree_at.token(attr.path))), "rustc_const_stable")) continue;
            const start = @backingInt(attr.args.start);
            const end = @backingInt(attr.args.end);
            if (end > start and end - start >= 5 and eq(v.word(start + 1), "feature") and eq(v.word(start + 3), "\"const_alloc_layout_unchecked\"")) break;
        } else continue;
        const parent = h.row(row.parent);
        if (parent.kind != .impl) continue;
        const p = parent.place;
        const impl = h.ast(p.buffer).as(.item_impl, p.node);
        if (impl.trait != .none or @import("derive.zig").typePath(h, row.parent, p, impl.self) != layout) continue;
        if (found != null) return error.AmbiguousLayoutConstructor;
        found = method;
    }
    return found orelse error.MissingLayoutConstructor;
}

pub fn failureShim(c: *Crate, walk: anytype, d: ids.Def) !void {
    const p = c.row(d).place;
    const make = layoutConstructor(c) catch |err| return c.fault(p, .gap, @errorName(err));
    const source =
        \\const _: () = {
        \\    #[rustc_std_internal_symbol]
        \\    unsafe fn __rust_alloc_error_handler(size:usize,align:usize)->! {
        \\        __handler(__layout(size,align))
        \\    }
        \\};
    ;
    const tokens = try @import("../builtin.zig").generated(c.a, c.view(p.buffer), @backingInt(c.ast(p.buffer).token(p.node)), source);
    const handler = try c.intern("__handler");
    const layout = try c.intern("__layout");
    const target: ids.Buffer = @fromBackingInt(@as(u32, @intCast(c.buffers.items.len)));
    for (tokens.text, 0..) |name, i| {
        const def = if (name == handler) d else if (name == layout) make else continue;
        try c.direct.put(c.a, .{ .buffer = target, .token = @intCast(i) }, def);
    }
    try walk.derived(c.scope(d), p, tokens);
}

pub fn finish(c: *Crate) !void {
    const state = &c.builtins.attributes;
    var it = state.defaults.keyIterator();
    while (it.next()) |at| try c.fault(at.*, .invalid_attribute, "default outside resolved derive");
    state.defaults.clearRetainingCapacity();
    for (state.opaque_items.items) |x| {
        const defs = opaqueDefs(c, x) catch |err| {
            if (err == error.OutOfMemory) return error.OutOfMemory;
            try c.fault(x.attr, .gap, @errorName(err));
            continue;
        };
        const entry = try state.opaque_defs.getOrPut(c.a, x.item);
        if (entry.found_existing) try c.fault(x.attr, .duplicate, "define_opaque") else entry.value_ptr.* = defs;
    }
    state.opaque_items.clearRetainingCapacity();
}

test "rust.builtin attributes bind aliases and scope variant helpers to active derives" {
    const fixture = struct {
        fn read(_: A, _: Str) anyerror!Str {
            return
            \\#[rustc_builtin_macro(define_opaque)] pub macro mark($t:tt){}
            \\#[rustc_builtin_macro(cfg_accessible)] pub macro exists($t:tt){}
            \\#[rustc_diagnostic_item="Default"] trait Init {fn make()->Self;}
            \\#[rustc_builtin_macro(Default,attributes(default))] pub macro Build($t:tt){}
            \\#[crate::later::apply(Build)] struct Early;
            \\#[rustc_builtin_macro(derive)] pub macro apply($t:tt){}
            \\mod later { pub use crate::apply; }
            \\macro_rules! tagged { ($d:ty)=>{#[crate::apply($d)] enum Value {#[default] A{n:u32=7},B}} }
            \\tagged!(Build);
            \\#[exists(Value)] #[mark(Later)] fn foo(){}
            \\#[exists(Imported)] pub fn kept(){}
            \\#[exists(nested::Missing)] pub fn missing(){}
            \\#[exists(nested::Hidden)] pub fn private_item(){}
            \\use nested::Present as Imported;
            \\mod nested { pub struct Present; struct Hidden; }
            \\type Later=u32;
            \\#[lang="alloc_layout"] struct Shape;
            \\impl Shape {#[rustc_const_stable(feature="const_alloc_layout_unchecked")] unsafe fn make(a:usize,b:usize)->Self {Shape}}
            \\#[rustc_builtin_macro(alloc_error_handler)] pub macro handle($t:tt){}
            \\#[handle] fn failure(x:Shape)->!{loop{}}
            ;
        }
    };
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const syms = try a.create(tt.Symbols);
    try syms.init(a);
    defer syms.deinit();
    const c = try @import("../crate.zig").build(a, .{ .symbols = syms, .id = @fromBackingInt(0), .name = "sample", .file = "src/lib.rs", .read = fixture.read, .edition = .rust2024 });
    for (c.faults()) |f| std.debug.print("{s}: {s}\n", .{ @tagName(f.code), f.text });
    try std.testing.expectEqual(0, c.faults().len);
    try std.testing.expect(c.lookup(c.table.root, .values, try c.intern("kept")) != null);
    try std.testing.expect(c.lookup(c.table.root, .values, try c.intern("missing")) == null);
    try std.testing.expect(c.lookup(c.table.root, .values, try c.intern("private_item")) == null);
    try std.testing.expectEqual(1, c.builtins.attributes.opaque_defs.count());
    try std.testing.expectEqual(3, std.mem.countScalar(@import("../defs.zig").Kind, c.rows.items(.kind), .impl));
    try std.testing.expect(c.output(c.builtins.attributes.alloc_error.?) != null);
}

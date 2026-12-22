const std = @import("std");
const ids = @import("../../ids.zig");
const tree = @import("../../syntax/tree.zig");
const tt = @import("../tt.zig");
const Crate = @import("../crate.zig").Crate;
const Place = @import("../defs.zig").Place;
const A = std.mem.Allocator;
const Str = []const u8;
const Decision = enum { keep, remove, ordinary };
const Key = enum { derive, derive_const, @"test", bench, test_case, cfg_eval, cfg_accessible, define_opaque, contract_test, global_allocator, alloc_error_handler, contracts_ensures, contracts_requires, eii, unsafe_eii, eii_declaration, autodiff_forward, autodiff_reverse, offload_kernel };
const Pending = struct { item: Place, attr: Place, scope: ids.Def };
pub const State = struct {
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
pub fn attribute(c: *Crate, scope: ids.Def, place: Place, at: Place) !Decision {
    if (c.proc(at) != null) return .ordinary;
    const t = c.ast(at.buffer);
    const attr = t.as(.attr, at.node);
    const q = t.as(.path, attr.path);
    if (q.segments.len == 0) return .ordinary;
    var small: [8]ids.Symbol = undefined;
    const path = Place{ .buffer = at.buffer, .node = attr.path };
    const seg = c.segments(path, if (q.segments.len <= small.len) &small else try c.a.alloc(ids.Symbol, q.segments.len));
    if (try @import("extra.zig").helper(c, scope, place, at)) return .keep;
    if (seg.len == 1 and q.global == .no and t.tag(place.node) == .variant and eq(c.text(seg[0]), "default")) {
        try c.builtins.attributes.defaults.put(c.a, at, {});
        return .keep;
    }
    const res = c.table.resolve(scope, .macros, seg, q.global == .yes) orelse return .ordinary;
    if (res.unresolved != 0 or res.res != .def) return .ordinary;
    const d = res.res.def;
    const key = c.home(d).metadata.items[d.index].builtin orelse return .ordinary;
    const name = c.text(if (key == .empty) c.row(d).name else key);
    const kind = std.meta.stringToEnum(Key, name) orelse return .ordinary;
    try c.record(path, res);
    switch (kind) {
        .derive, .derive_const => {
            try c.builtins.attributes.derives.put(c.a, at, kind == .derive_const);
            return .keep;
        },
        .@"test", .bench, .test_case, .cfg_eval => {},
        .cfg_accessible => return accessible(c, scope, at, attr.args),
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
fn accessible(c: *Crate, scope: ids.Def, at: Place, args: tree.Range) !Decision {
    const v = c.view(at.buffer);
    var i = @backingInt(args.start);
    const end = @backingInt(args.end);
    var path: Path = .{};
    if (i < end and v.tokens.tags[i] == .l_paren and v.mate[i] == end - 1) {
        i += 1;
        path.read(c, v, &i, end - 1) catch |err| {
            if (err == error.OutOfMemory) return error.OutOfMemory;
            try c.fault(at, .invalid_attribute, "cfg_accessible");
            return .keep;
        };
        if (i == end - 1) {
            for ([_]@import("../defs.zig").Namespace{ .types, .values, .macros }) |ns| {
                const r = c.table.resolve(scope, ns, path.segments.items, path.global) orelse continue;
                if (r.unresolved == 0) return .keep;
            }
            // A later import may still satisfy the path.
            try c.fault(at, .gap, "cfg_accessible: unresolved before import fixed point");
            return .keep;
        }
    }
    try c.fault(at, .invalid_attribute, "cfg_accessible");
    return .keep;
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

fn layoutConstructor(c: *Crate, name: Str) !ids.Def {
    const layout = @import("input.zig").lang(c, c, "alloc_layout") orelse return error.MissingLayout;
    const h = c.home(layout);
    var found: ?ids.Def = null;
    for (h.rows.items(.kind), 0..) |kind, i| {
        if (kind != .assoc_fn) continue;
        const method = try ids.Def.init(h.options.id, @intCast(i));
        const row = h.row(method);
        if (!eq(h.text(row.name), name)) continue;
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

const Abi = struct { method: Str, attr: Str, params: Str, args: Str, ret: Str };
const functions = [_]Abi{
    .{ .method = "alloc", .attr = "rustc_allocator", .params = "size:usize,align:__Align", .args = "__layout(size,align)", .ret = "*mut u8" },
    .{ .method = "dealloc", .attr = "rustc_deallocator", .params = "ptr:*mut u8,size:usize,align:__Align", .args = "ptr,__layout(size,align)", .ret = "()" },
    .{ .method = "realloc", .attr = "rustc_reallocator", .params = "ptr:*mut u8,size:usize,align:__Align,new_size:usize", .args = "ptr,__layout(size,align),new_size", .ret = "*mut u8" },
    .{ .method = "alloc_zeroed", .attr = "rustc_allocator_zeroed", .params = "size:usize,align:__Align", .args = "__layout(size,align)", .ret = "*mut u8" },
};
const Methods = [functions.len]ids.Def;

fn allocatorMethods(h: *const Crate) !Methods {
    var result: ?Methods = null;
    for (h.rows.items(.kind), 0..) |kind, i| {
        if (kind != .trait) continue;
        const trait = try ids.Def.init(h.options.id, @intCast(i));
        const p = h.row(trait).place;
        const t = h.ast(p.buffer);
        const tr = t.as(.item_trait, p.node);
        if (!tr.flags.is_unsafe) continue;
        // The trait has no language item. Only use its declared stability
        // feature in the crate defining the layout language item.
        for (h.attrs(trait)) |at| {
            const ast = h.ast(at.buffer);
            if (ast.tag(at.node) != .attr) continue;
            const attr = ast.as(.attr, at.node);
            const v = h.view(at.buffer);
            if (!eq(v.word(@backingInt(ast.token(attr.path))), "stable")) continue;
            const start = @backingInt(attr.args.start);
            if (@backingInt(attr.args.end) < start + 5 or !eq(v.word(start + 1), "feature") or !eq(v.word(start + 3), "\"global_alloc\"")) continue;
            if (result != null) return error.AmbiguousAllocator;
            var methods: Methods = @splat(ids.Def.none);
            for (t.list(tr.items)) |node| {
                if (t.tag(node) != .item_fn) continue;
                const name = h.view(p.buffer).word(@backingInt(t.as(.item_fn, node).name));
                for (functions, &methods) |abi, *dest| {
                    if (eq(name, abi.method)) dest.* = h.owners.get(.{ .buffer = p.buffer, .node = node }) orelse return error.MissingAllocationMethod;
                }
            }
            for (methods) |m| if (m == ids.Def.none) return error.MissingAllocationMethod;
            result = methods;
        }
    }
    return result orelse error.MissingAllocator;
}

pub fn allocatorShims(c: *Crate, walk: anytype, d: ids.Def) !void {
    const p = c.row(d).place;
    const make = layoutConstructor(c, "from_size_alignment_unchecked") catch |err| return c.fault(p, .gap, @errorName(err));
    const h = c.home(make);
    const site = h.row(make).place;
    const t = h.ast(site.buffer);
    const params = t.list(t.as(.item_fn, site.node).params);
    if (params.len != 2 or t.tag(params[1]) != .param) return c.fault(p, .gap, "allocator layout signature");
    const alignment = @import("derive.zig").typePath(h, make, site, t.as(.param, params[1]).ty) orelse return c.fault(p, .gap, "allocator alignment");
    const methods = allocatorMethods(h) catch |err| return c.fault(p, .gap, @errorName(err));
    var out: std.ArrayList(u8) = .empty;
    try out.appendSlice(c.a, "const _: () = {");
    for (functions, 0..) |abi, i| {
        try out.print(c.a, "#[rustc_std_internal_symbol] #[{s}] unsafe fn __rust_{s}({s})->{s}{{__call{d}(&__instance,{s})}}", .{ abi.attr, abi.method, abi.params, abi.ret, i, abi.args });
    }
    try out.appendSlice(c.a, "};");
    const tokens = try @import("../builtin.zig").generated(c.a, c.view(p.buffer), @backingInt(c.ast(p.buffer).token(p.node)), out.items);
    const target: ids.Buffer = @fromBackingInt(@as(u32, @intCast(c.buffers.items.len)));
    for (tokens.text, 0..) |sym, i| {
        if (sym == .empty) continue;
        const name = c.text(sym);
        const def = if (eq(name, "__instance")) d else if (eq(name, "__layout")) make else if (eq(name, "__Align")) alignment else if (std.mem.startsWith(u8, name, "__call")) methods[name[6] - '0'] else continue;
        try c.direct.put(c.a, .{ .buffer = target, .token = @intCast(i) }, def);
    }
    try walk.derived(c.scope(d), p, tokens);
}

pub fn failureShim(c: *Crate, walk: anytype, d: ids.Def) !void {
    const p = c.row(d).place;
    const make = layoutConstructor(c, "from_size_align_unchecked") catch |err| return c.fault(p, .gap, @errorName(err));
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
            \\#[rustc_builtin_macro(derive)] pub macro apply($t:tt){}
            \\macro_rules! tagged { ($d:ty)=>{#[crate::apply($d)] enum Value {#[default] A,B}} }
            \\tagged!(Build);
            \\#[exists(Value)] #[mark(Later)] fn foo(){}
            \\type Later=u32;
            \\#[lang="alloc_layout"] struct Shape;
            \\impl Shape {unsafe fn from_size_align_unchecked(a:usize,b:usize)->Self {Shape}}
            \\#[rustc_builtin_macro(alloc_error_handler)] pub macro handle($t:tt){}
            \\#[handle] fn failure(x:Shape)->!{loop{}}
            \\struct Boundary;
            \\impl Shape {unsafe fn from_size_alignment_unchecked(a:usize,b:Boundary)->Self {Shape}}
            \\#[stable(feature="global_alloc")] unsafe trait Provider {
            \\    fn alloc(); fn dealloc(); fn realloc(); fn alloc_zeroed();
            \\}
            \\#[rustc_builtin_macro(global_allocator)] pub macro memory($t:tt){}
            \\#[memory] static INSTANCE:u8=1;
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
    try std.testing.expectEqual(1, c.builtins.attributes.opaque_defs.count());
    try std.testing.expect(c.output(c.builtins.attributes.alloc_error.?) != null);
    try std.testing.expect(c.output(c.builtins.attributes.allocator.?) != null);
}

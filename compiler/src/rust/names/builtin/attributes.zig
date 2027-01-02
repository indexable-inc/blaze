const std = @import("std");
const IdMap = @import("../../map.zig").Map;
const ids = @import("../../ids.zig");
const tree = @import("../../syntax/tree.zig");
const tt = @import("../tt.zig");
const Crate = @import("../crate.zig").Crate;
const Place = @import("../defs.zig").Place;
const collect = @import("../collect.zig");
const proc = @import("../proc.zig");
const derive = @import("derive.zig");
const A = std.mem.Allocator;
const Str = []const u8;
const ArrayList = std.ArrayList;
const AutoHashMapUnmanaged = std.AutoHashMapUnmanaged;
const mem = std.mem;
const Decision = enum { keep, remove, ordinary };
pub const Key = enum {
    derive,
    derive_const,
    @"test",
    bench,
    test_case,
    cfg_eval,
    cfg_accessible,
    define_opaque,
    contract_test,
    global_allocator,
    alloc_error_handler,
    contracts_ensures,
    contracts_requires,
    eii,
    unsafe_eii,
    eii_declaration,
    autodiff_forward,
    autodiff_reverse,
    offload_kernel,
};
const Import = struct { scope: ids.Def, name: ids.Symbol };
const Derive = struct { scope: ids.Def, at: Place };
const Before = struct { scope: ids.Def, places: []const Place };
const Pending = struct { item: Place, attr: Place, scope: ids.Def };
pub const State = struct {
    recursion_limit: ?usize = null,
    tools: std.StringHashMapUnmanaged(void) = .empty,
    unresolved: IdMap(Place, Str) = .empty,
    foreign_attrs: IdMap(Place, Place) = .empty,
    allocator: ?Place = null,
    alloc_error: ?Place = null,
    derives: IdMap(Place, bool) = .empty,
    /// Names of the compiler's attributes that an import in a scope binds. The import comes first,
    /// and it is not resolved yet when the items of its scope are declared.
    imported: AutoHashMapUnmanaged(Import, void) = .empty,
    /// Reserved in their module even when an edit adds a function later. No value binding can call them.
    runners: IdMap(Import, ids.Def) = .empty,
    /// By an attribute whose macro replaced its item, behind a derive: the attributes before it.
    before: IdMap(Place, Before) = .empty,
    /// The scopes with a glob import, while a dependency has a name in `renamed`.
    globs: AutoHashMapUnmanaged(ids.Def, void) = .empty,
    /// Names of the compiler's attributes that mean another macro somewhere in the crate, so a glob
    /// import can bring that one. Complete once the crate is.
    renamed: AutoHashMapUnmanaged(ids.Symbol, void) = .empty,
    /// Those that `#[macro_use]` on an `extern crate` can bring to every module.
    everywhere: AutoHashMapUnmanaged(ids.Symbol, void) = .empty,
    contracts: IdMap(Place, struct { ensures: bool, native: bool, law: bool = false }) = .empty,
    /// By the attribute: its variant.
    defaults: IdMap(Place, Place) = .empty,
    opaque_items: ArrayList(Pending) = .empty,
    opaque_defs: IdMap(Place, []const ids.Def) = .empty,
    /// The same, from the alias: every item that gives it a value.
    opaque_owners: IdMap(ids.Def, ArrayList(ids.Def)) = .empty,
};

fn eq(a: Str, b: Str) bool {
    return mem.eql(u8, a, b);
}

pub fn testing(c: *const Crate) bool {
    for (c.outside_body_key.cfg.flags) |flag| if (eq(flag, "test")) return true;
    return false;
}

const Partial = @import("../defs.zig").Partial;
pub const Resolved = struct { kind: Key, path: Place, result: Partial };

fn resolve(c: *Crate, scope: ids.Def, at: Place) !?Resolved {
    return builtin(c, at, try named(c, scope, at) orelse return null);
}

/// The macro that an attribute names. Null while nothing has that name.
fn named(c: *Crate, scope: ids.Def, at: Place) !?Partial {
    if (c.proc(at) != null) return null;
    const t = c.ast(at.buffer);
    const attr = t.as(.attr, at.node);
    const q = t.as(.path, attr.path);
    if (q.segments.len == 0) return null;
    var small: [8]ids.Symbol = undefined;
    const path = Place{ .buffer = at.buffer, .node = attr.path };
    const seg = c.segments(
        path,
        if (q.segments.len <= small.len) &small else try c.a.alloc(ids.Symbol, q.segments.len),
    );
    const tok = t.token(t.list(q.segments)[0]);
    const site = collect.definition(c, c.view(at.buffer).tokens.context(@backingInt(tok)));
    const res = collect.markedPath(c, scope, site, .attribute, seg, c.start(path)) orelse return null;
    return if (res.unresolved != 0 or res.res != .def) null else res;
}

/// Notes what `use` in `p` binds, for `awaited`.
pub fn noteImports(c: *Crate, scope: ids.Def, p: Place) !void {
    const t = c.ast(p.buffer);
    const u = t.as(.use_tree, p.node);
    switch (u.kind) {
        .glob => {
            const state = &c.builtins.attributes;
            if (state.globs.count() == 0) {
                for (c.options.deps) |dep| {
                    var names = dep.crate.builtins.attributes.renamed.keyIterator();
                    while (names.next()) |name| try state.renamed.put(c.a, name.*, {});
                }
            }
            if (state.renamed.count() != 0) try state.globs.put(c.a, scope, {});
        },
        .nested => for (t.list(u.children)) |n| try noteImports(c, scope, .{ .buffer = p.buffer, .node = n }),
        else => {
            const token = u.rename.unwrap() orelse last: {
                if (u.prefix == .none) return;
                const segments = t.list(t.as(.path, u.prefix).segments);
                if (segments.len == 0) return;
                break :last t.token(segments[segments.len - 1]);
            };
            const name = c.symbol(p, token);
            if (std.meta.stringToEnum(Key, c.text(name)) != null) {
                try c.builtins.attributes.imported.put(c.a, .{ .scope = scope, .name = name }, {});
            }
        },
    }
}

/// Notes what `extern crate name` can bring, for `awaited`: it stands behind modules that see its macros.
pub fn noteCrate(c: *Crate, name: ids.Symbol) !void {
    const target = try c.externalCrate(name) orelse return;
    if (target == c.table.root) return;
    var names = c.home(target).builtins.attributes.renamed.keyIterator();
    while (names.next()) |x| try c.builtins.attributes.everywhere.put(c.a, x.*, {});
}

/// Whether an import around `scope` binds the one word that an attribute is.
fn awaited(c: *const Crate, scope: ids.Def, at: Place) bool {
    const state = &c.builtins.attributes;
    if (state.imported.count() == 0 and state.globs.count() == 0 and state.everywhere.count() == 0) return false;
    const t = c.ast(at.buffer);
    const q = t.as(.path, t.as(.attr, at.node).path);
    if (q.segments.len != 1 or q.global == .yes) return false;
    const name = c.symbol(at, t.token(t.list(q.segments)[0]));
    if (state.everywhere.contains(name)) return true;
    const renamed = state.renamed.contains(name);
    const module = c.table.enclosingModule(scope);
    var s = scope;
    while (true) : (s = c.table.modules.get(s).?.parent) {
        if (state.imported.contains(.{ .scope = s, .name = name }) or (renamed and state.globs.contains(s))) {
            return true;
        }
        if (s == module) return false;
    }
}

/// Fills `renamed`. A procedural macro stands in the root of its crate.
fn rename(c: *Crate) !void {
    const state = &c.builtins.attributes;
    var imports = state.imported.keyIterator();
    while (imports.next()) |x| try another(c, x.scope, x.name);
    for (std.enums.values(Key)) |key| try another(c, c.table.root, try c.intern(@tagName(key)));
}

fn another(c: *Crate, scope: ids.Def, name: ids.Symbol) !void {
    const r = c.table.macro(scope, .attribute, &.{name}, .scope) orelse return;
    if (r.unresolved != 0 or r.res != .def) return;
    const d = r.res.def;
    if (c.home(d).metadata.items[d.index].builtin == null) try c.builtins.attributes.renamed.put(c.a, name, {});
}

fn builtin(c: *const Crate, at: Place, res: Partial) ?Resolved {
    const d = res.res.def;
    const key = c.home(d).metadata.items[d.index].builtin orelse return null;
    const name = c.text(if (key == .empty) c.column(d, .name) else key);
    const kind = std.meta.stringToEnum(Key, name) orelse return null;
    return .{
        .kind = kind,
        .path = .{ .buffer = at.buffer, .node = c.ast(at.buffer).as(.attr, at.node).path },
        .result = res,
    };
}

// A module may precede the extern declaration or re-export used in its
// attribute path. Only derive expansion is still valid after collection.
pub fn settleDerive(c: *Crate, scope: ids.Def, item: Place, at: Place) !?bool {
    const entry = c.builtins.attributes.unresolved.fetchRemove(at) orelse return null;
    if (try resolve(c, scope, at)) |r| {
        if (r.kind == .derive or r.kind == .derive_const) {
            try c.record(r.path, r.result);
            try c.builtins.attributes.derives.put(c.a, at, r.kind == .derive_const);
            return r.kind == .derive_const;
        }
    }
    const t = c.ast(at.buffer);
    const q = t.as(.path, t.as(.attr, at.node).path);
    if (c.outside_body_key.expander != null and q.segments.len == 1 and q.global == .no) {
        try proc.candidate(c, item, at, entry.value);
    } else try c.fault(at, .gap, entry.value);
    return null;
}

fn unsupported(c: *Crate, at: Place, name: Str, reason: Str) !Decision {
    try c.fault(at, .gap, try std.fmt.allocPrint(c.a, "{s}: {s}", .{ name, reason }));
    return .keep;
}

pub fn attribute(c: *Crate, scope: ids.Def, place: Place, at: Place, resolved: ?Resolved) !Decision {
    if (c.proc(at) != null) return .ordinary;
    const t = c.ast(at.buffer);
    const attr = t.as(.attr, at.node);
    const q = t.as(.path, attr.path);
    if (try @import("extra.zig").helper(c, scope, place, at)) return .keep;
    if (q.segments.len == 1 and
        q.global == .no and
        t.tag(place.node) == .variant and
        c.view(at.buffer).tokens.text.at(@backingInt(t.token(t.list(q.segments)[0]))) ==
            @import("../../symbols.zig").known("default"))
    {
        try c.builtins.attributes.defaults.put(c.a, at, place);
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
            if (end > start and (end - start != 3 or !eq(c.view(at.buffer).word(start + 1), "skip"))) {
                try c.fault(at, .invalid_attribute, name);
            }
            if (start == end and testing(c)) try c.fault(at, .gap, "contract_test: property generator");
            return .keep;
        },
        .alloc_error_handler, .global_allocator => {
            const alloc = kind == .global_allocator;
            const tag = t.tag(place.node);
            const slot = if (alloc) &c.builtins.attributes.allocator else &c.builtins.attributes.alloc_error;
            if (tag != (if (alloc) tree.Tag.item_static else tree.Tag.item_fn) or attr.args.start != attr.args.end) {
                try c.fault(at, .invalid_attribute, name);
            } else if (slot.* != null) {
                try c.fault(at, .duplicate, name);
            } else {
                slot.* = place;
            }
            return .keep;
        },
        .contracts_ensures, .contracts_requires => {
            const first = @backingInt(attr.args.start);
            const end = @backingInt(attr.args.end);
            if (t.tag(place.node) != .item_fn or t.as(.item_fn, place.node).body == .none or
                end - first < 3 or c.view(at.buffer).tokens.tags[first] != .l_paren)
            {
                try c.fault(at, .invalid_attribute, name);
                return .keep;
            }
            for (c.outside_body_key.cfg.flags) |flag| {
                if (eq(flag, "contract_checks")) {
                    try c.fault(at, .gap, "runtime contract checks");
                    return .keep;
                }
            }
            try c.builtins.attributes.contracts.put(c.a, at, .{
                .ensures = kind == .contracts_ensures,
                .native = false,
            });
            return .keep;
        },
        .autodiff_forward, .autodiff_reverse => return unsupported(c, at, name, "differentiation backend"),
        .offload_kernel => return unsupported(c, at, name, "device compilation"),
        .eii, .unsafe_eii, .eii_declaration => return unsupported(c, at, name, "external implementation bindings"),
    }
    if (attr.args.start != attr.args.end) try c.fault(at, .invalid_attribute, name);
    // Collection already applies nested cfg before derives run.
    if (kind == .cfg_eval) return .keep;
    if (!testing(c)) return .remove;
    if (t.tag(place.node) == .item_fn and t.as(.item_fn, place.node).flags.runner) {
        try c.fault(at, .invalid_attribute, name);
    } else {
        if (kind != .test_case and t.tag(place.node) != .item_fn) try c.fault(at, .invalid_attribute, name);
        try registerTest(c, place, kind);
    }
    return .keep;
}

pub fn registerTest(c: *Crate, place: Place, kind: Key) !void {
    std.debug.assert(testing(c));
    try c.builtins.tests.append(c.a, .{ .place = place, .kind = switch (kind) {
        .@"test" => .unit,
        .bench => .bench,
        .test_case => .case,
        else => unreachable,
    } });
}

test "rust.builtin test collection follows attribute identity and cfg" {
    const fixture = struct {
        fn read(_: A, _: Str) anyerror!Str {
            return
            \\#[rustc_builtin_macro(test)] pub macro sample($t:item){}
            \\#[rustc_builtin_macro(bench)] pub macro measure($t:item){}
            \\#[sample] fn a(){}
            \\#[measure] fn b(x:&mut u32){}
            \\#[cfg(any())] #[sample] fn c(){}
            \\macro_rules! typed{($a:ty)=>{#[$a] fn d(){}}} typed!(sample);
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
        const c = try @import("../crate.zig").build(a, .{
            .symbols = syms,
            .id = @fromBackingInt(0),
            .name = "sample",
            .file = "src/lib.rs",
            .read = fixture.read,
            .edition = .rust2024,
            .cfg = .{ .flags = if (enabled) &.{"test"} else &.{} },
        });
        try std.testing.expectEqual(0, c.faults().len);
        try std.testing.expectEqual(@as(usize, if (enabled) 3 else 0), c.builtins.tests.items.len);
    }
}

const Path = struct {
    segments: ArrayList(ids.Symbol) = .empty,
    start: @import("../imports.zig").Start = .scope,

    fn read(self: *Path, c: *Crate, v: tt.View, i: *u32, end: u32) !void {
        self.segments.clearRetainingCapacity();
        const tags = v.tokens.tags;
        self.start = .scope;
        if (i.* < end and tags[i.*] == .colon_colon) {
            self.start = c.absolute(v.tokens.editionAt(i.*));
            i.* += 1;
        }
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
    /// Of `cfg_accessible`. Null for an attribute whose name nothing defines yet:
    /// a macro when an import or an expansion brings one, else a helper or an error.
    path: ?Path,
    /// A derive before `attr` whose macros are not all known yet: one of them can claim the name.
    derive: ?Derive = null,

    pub fn ready(g: Gate, c: *Crate) !bool {
        if (g.derive) |by| return try derive.claims(c, by.scope, by.at, sole(c, g.attr).?) != null;
        const path = g.path orelse {
            const r = try named(c, g.scope, g.attr) orelse return false;
            return builtin(c, g.attr, r) == null or !awaited(c, g.scope, g.attr);
        };
        for ([_]@import("../defs.zig").Namespace{ .types, .values, .macros }) |ns| {
            const r = c.table.resolve(g.scope, ns, path.segments.items, path.start) orelse continue;
            if (r.unresolved == 0) return true;
        }
        return false;
    }

    pub fn reject(g: Gate, c: *Crate, p: Place) !void {
        const path = g.path orelse return error.UndecidedAttribute;
        const seg = path.segments.items;
        // Only a known module has a closed set of members after imports settle.
        if (seg.len > 1) {
            const parent = c.table.resolve(g.scope, .types, seg[0 .. seg.len - 1], path.start);
            if (parent) |r| {
                if (r.unresolved == 0 and
                    r.res == .def and
                    c.column(r.res.def, .kind) == .module and
                    r.res.def != g.scope)
                {
                    return c.inactive.put(c.work, p, {});
                }
            }
        }
        try c.fault(g.attr, .gap, "cfg_accessible: indeterminate path");
    }
};

/// What the attributes of an item say about when it is declared.
pub const Verdict = union(enum) {
    now,
    wait: Gate,
    /// The answer of this macro replaces the item. Null: it cannot be called, which is reported.
    call: ?struct {
        call: proc.Call,
        /// The attributes of the item, if a derive among them comes before the macro.
        derives: ?[]const Place,
    },
};

/// The one word that the attribute `at` is.
fn sole(c: *const Crate, at: Place) ?ids.Symbol {
    const t = c.ast(at.buffer);
    const path = t.as(.path, t.as(.attr, at.node).path);
    if (path.segments.len != 1 or path.global == .yes) return null;
    return c.symbol(at, t.token(t.list(path.segments)[0]));
}

/// Whether `at` is a derive that no other macro stands for. Without a prelude nothing resolves one.
fn derives(c: *Crate, scope: ids.Def, at: Place) !bool {
    if (c.ast(at.buffer).tag(at.node) != .attr) return false;
    if (try named(c, scope, at)) |r| {
        const x = builtin(c, at, r) orelse return false;
        return x.kind == .derive or x.kind == .derive_const;
    }
    return derive.deferred(c.text(sole(c, at) orelse return false));
}

const Helper = union(enum) { yes, no, unknown: Derive };

/// Whether a derive claims the attribute `name` of `item`. It stands before it, in `places`, or
/// before the attribute macro that gave the item: it is not in what that macro gets.
fn helper(c: *Crate, scope: ids.Def, item: Place, places: []const Place, name: ids.Symbol) !Helper {
    var out: Helper = .no;
    var seen: Before = .{ .scope = scope, .places = places };
    var buffer = item.buffer;
    while (true) {
        for (seen.places) |at| {
            if (!try derives(c, seen.scope, at)) continue;
            if (try derive.claims(c, seen.scope, at, name)) |yes| {
                if (yes) return .yes;
            } else out = .{ .unknown = .{ .scope = seen.scope, .at = at } };
        }
        if (c.builtins.attributes.before.count() == 0) return out;
        seen = while (c.sources()[@backingInt(buffer)].from == .call) {
            const by = c.sources()[@backingInt(buffer)].from.call;
            buffer = by.buffer;
            if (c.builtins.attributes.before.get(by)) |x| break x;
        } else return out;
    }
}

/// Attributes act in order, once every `cfg` among them holds. `last`: a name that is still
/// unknown stays so.
pub fn guard(c: *Crate, scope: ids.Def, item: Place, places: []const Place, results: []?Resolved, last: bool) !Verdict {
    const macros = switch (c.ast(item.buffer).tag(item.node)) {
        .field, .variant, .param_type, .param_const, .param_lifetime => false,
        else => true,
    };
    var derived = false;
    for (places, results, 0..) |at, *slot, n| {
        const t = c.ast(at.buffer);
        if (t.tag(at.node) != .attr) continue;
        const found = try named(c, scope, at);
        slot.* = if (found) |r| builtin(c, at, r) else null;
        // Even without a proc-macro host, wait for imports to identify a refused call.
        const resolve_macros = c.outside_body_key.expander != null or
            @import("../../edition.zig").enabled(
                .no_user_macros,
                c.view(at.buffer).tokens.editionAt(@backingInt(t.token(at.node))),
            );
        const imported = macros and resolve_macros and awaited(c, scope, at);
        if (slot.* != null and !last and imported) return .{ .wait = .{ .scope = scope, .attr = at, .path = null } };
        const resolved = slot.* orelse {
            const x = t.as(.attr, at.node);
            // Without a prelude nothing resolves a derive, and it stays one.
            if (found == null and try derives(c, scope, at)) derived = true;
            if (!macros or
                x.inner == .inner or
                c.proc(at) != null or
                ((!imported or (last and found == null)) and @import("../attrs.zig").own(c, at)))
            {
                continue;
            }
            const r = found orelse blk: {
                if (!last) {
                    if (c.outside_body_key.expander == null and c.options.edition != .blaze2027) continue;
                    return .{ .wait = .{ .scope = scope, .attr = at, .path = null } };
                }
                if (c.options.edition != .blaze2027) continue;
                const path = Place{ .buffer = at.buffer, .node = x.path };
                const len = t.as(.path, x.path).segments.len;
                if (len == 0 or c.start(path) != .scope or @import("scope.zig").isOpaque(c, at, x.path)) continue;
                const seg = c.segments(path, try c.work.alloc(ids.Symbol, len));
                const candidate = try c.foundMacro(scope, seg, at, .attribute) orelse continue;
                if (candidate == .err) return .{ .call = null };
                break :blk Partial{ .res = candidate };
            };
            const d = r.res.def;
            const declarative = c.home(d).table.sorts.get(d) == .both;
            if (!declarative and (!resolve_macros or !proc.of(c, d, .attribute))) continue;
            // A derive before it that claims the name has it as its helper.
            if (sole(c, at)) |name| switch (try helper(c, scope, item, places[0..n], name)) {
                .yes => continue,
                .no => {},
                .unknown => |by| if (!last)
                    return .{ .wait = .{ .scope = scope, .attr = at, .path = null, .derive = by } },
            };
            if (try c.macroPathRefused(at, x.path, d, true)) {
                try c.macros.refused_attrs.put(c.work, at, {});
                continue;
            }
            if (!declarative and c.outside_body_key.expander == null) continue;
            try c.record(.{ .buffer = at.buffer, .node = x.path }, r);
            if (d.owner() != c.options.id and c.home(d).table.sorts.get(d) == .both) {
                try @import("scope.zig").requireAttribute(c, at);
            }
            if (derived) {
                try c.builtins.attributes.before.put(c.a, at, .{
                    .scope = scope,
                    .places = try c.a.dupe(Place, places[0..n]),
                });
            }
            const call = if (derived and !@import("../replaced.zig").derivable(c, item))
                error.InvalidDeriveTarget
            else
                proc.attribute(c, d, item, at, places);
            return .{ .call = .{
                .derives = if (derived) try c.work.dupe(Place, places) else null,
                .call = call catch |err| {
                    if (err == error.OutOfMemory) return error.OutOfMemory;
                    try c.fault(
                        at,
                        .gap,
                        try std.fmt.allocPrint(c.a, "{s}: {s}", .{ c.text(c.column(d, .name)), @errorName(err) }),
                    );
                    return .{ .call = null };
                },
            } };
        };
        if (try c.macroPathRefused(at, resolved.path.node, resolved.result.res.def, true)) {
            try c.macros.refused_attrs.put(c.work, at, {});
            continue;
        }
        if (resolved.kind == .derive or resolved.kind == .derive_const) {
            derived = true;
            try c.record(resolved.path, resolved.result);
            try c.builtins.attributes.derives.put(c.a, at, resolved.kind == .derive_const);
        }
        if (resolved.kind != .cfg_accessible) continue;
        const args = t.as(.attr, at.node).args;
        const v = c.view(at.buffer);
        var i = @backingInt(args.start);
        const end = @backingInt(args.end);
        var path: Path = .{};
        if (i < end and v.tokens.tags[i] == .l_paren and v.mate(i) == end - 1) {
            i += 1;
            path.read(c, v, &i, end - 1) catch |err| {
                if (err == error.OutOfMemory) return error.OutOfMemory;
                try c.fault(at, .invalid_attribute, "cfg_accessible");
                continue;
            };
            if (i == end - 1) {
                const gate: Gate = .{ .scope = scope, .attr = at, .path = path };
                if (!try gate.ready(c)) return .{ .wait = gate };
                continue;
            }
        }
        try c.fault(at, .invalid_attribute, "cfg_accessible");
    }
    return .now;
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
    if (i >= end or v.tokens.tags[i] != .l_paren or v.mate(i) != end - 1) return error.InvalidOpaqueArguments;
    i += 1;
    var defs: ArrayList(ids.Def) = .empty;
    var path: Path = .{};
    while (i < end - 1) {
        try path.read(c, v, &i, end - 1);
        const r = c.table.resolve(x.scope, .types, path.segments.items, path.start) orelse
            return error.MissingOpaqueTarget;
        if (r.unresolved != 0 or r.res != .def) return error.QualifiedOpaqueTarget;
        try defs.append(c.a, r.res.def);
        if (i < end - 1 and v.tokens.tags[i] != .comma) return error.InvalidOpaqueArguments;
        i += 1;
    }
    if (defs.items.len == 0) return error.InvalidOpaqueArguments;
    return defs.items;
}

fn feature(h: *const Crate, d: ids.Def, attr: Str, key: Str) bool {
    for (h.attrs(d)) |at| {
        const t = h.ast(at.buffer);
        if (t.tag(at.node) != .attr) continue;
        const a = t.as(.attr, at.node);
        const v = h.view(at.buffer);
        if (!eq(v.word(@backingInt(t.token(a.path))), attr)) continue;
        const start = @backingInt(a.args.start);
        const end = @backingInt(a.args.end);
        if (end > start and end - start >= 5 and eq(v.word(start + 1), "feature") and eq(v.word(start + 3), key)) {
            return true;
        }
    }
    return false;
}

const Layout = struct { make: ids.Def, alignment: ids.Def = ids.Def.none };

fn layoutConstructor(c: *Crate, typed: bool) !Layout {
    const layout = @import("input.zig").lang(c, c, "alloc_layout") orelse return error.MissingLayout;
    const h = c.home(layout);
    var found: ?Layout = null;
    for (h.rows.items(.kind), 0..) |kind, i| {
        if (kind != .assoc_fn) continue;
        const method = try ids.Def.init(h.options.id, @intCast(i));
        const row = h.row(method);
        const parent = h.row(row.parent);
        if (parent.kind != .impl) continue;
        const p = parent.place;
        const impl = h.ast(p.buffer).as(.item_impl, p.node);
        if (impl.trait != .none or derive.typePath(h, row.parent, p, impl.self) != layout) continue;
        var candidate: Layout = .{ .make = method };
        if (typed) {
            if (!feature(h, method, "unstable", "\"ptr_alignment_type\"")) continue;
            const t = h.ast(row.place.buffer);
            const f = t.as(.item_fn, row.place.node);
            if (!f.flags.is_unsafe or f.params.len != 2) continue;
            const param = t.list(f.params)[1];
            if (t.tag(param) != .param) continue;
            candidate.alignment = derive.typePath(h, method, row.place, t.as(.param, param).ty) orelse
                return error.MissingAlignmentType;
        } else if (!feature(h, method, "rustc_const_stable", "\"const_alloc_layout_unchecked\"")) continue;
        if (found != null) return error.AmbiguousLayoutConstructor;
        found = candidate;
    }
    return found orelse error.MissingLayoutConstructor;
}

const Operation = enum { allocate, release, resize, zero };
const Methods = std.EnumArray(Operation, ids.Def);

fn allocatorMethods(h: *const Crate) !Methods {
    var methods = Methods.initFill(ids.Def.none);
    var found = false;
    for (h.rows.items(.kind), 0..) |kind, i| {
        if (kind != .trait) continue;
        const d = try ids.Def.init(h.options.id, @intCast(i));
        if (!feature(h, d, "stable", "\"global_alloc\"")) continue;
        if (found) return error.AmbiguousAllocatorTrait;
        found = true;
        const p = h.column(d, .place);
        const t = h.ast(p.buffer);
        const tr = t.as(.item_trait, p.node);
        if (!tr.flags.is_unsafe) return error.InvalidAllocatorTrait;
        for (t.list(tr.items)) |n| {
            if (t.tag(n) != .item_fn) continue;
            const f = t.as(.item_fn, n);
            if (!f.flags.is_unsafe) return error.InvalidAllocatorMethod;
            // Only the zero-filling two-argument operation has a default body.
            const op: Operation = switch (f.params.len) {
                2 => if (f.body == .none) .allocate else .zero,
                3 => .release,
                4 => .resize,
                else => return error.InvalidAllocatorMethod,
            };
            if (methods.get(op) != ids.Def.none) return error.AmbiguousAllocatorMethod;
            methods.set(
                op,
                h.owners.get(.{ .buffer = p.buffer, .node = n }) orelse return error.MissingAllocatorMethod,
            );
        }
    }
    if (!found) return error.MissingAllocatorTrait;
    for (methods.values) |d| if (d == ids.Def.none) return error.MissingAllocatorMethod;
    return methods;
}

pub fn allocatorShim(c: *Crate, walk: anytype, d: ids.Def) !void {
    const p = c.column(d, .place);
    const layout = layoutConstructor(c, true) catch |err| return c.fault(p, .gap, @errorName(err));
    const methods = allocatorMethods(c.home(layout.make)) catch |err| return c.fault(p, .gap, @errorName(err));
    var out: ArrayList(u8) = .empty;
    try out.appendSlice(c.work, "const _:()={");
    const abi = std.EnumArray(Operation, struct { Str, Str }).init(.{
        .allocate = .{ "__rust_alloc", "rustc_allocator" },
        .release = .{ "__rust_dealloc", "rustc_deallocator" },
        .resize = .{ "__rust_realloc", "rustc_reallocator" },
        .zero = .{ "__rust_alloc_zeroed", "rustc_allocator_zeroed" },
    });
    for (std.enums.values(Operation)) |op| {
        const entry = abi.get(op);
        const ptr = op == .release or op == .resize;
        try out.print(c.work, "#[rustc_std_internal_symbol] #[{s}] unsafe fn {s}(", .{ entry[1], entry[0] });
        if (ptr) try out.appendSlice(c.work, "ptr:*mut u8,");
        try out.appendSlice(c.work, "size:usize,align:__Alignment");
        if (op == .resize) try out.appendSlice(c.work, ",new_size:usize");
        try out.appendSlice(c.work, if (op == .release) ")->(){" else ")->*mut u8{");
        try out.print(c.work, "__Interface::r#{s}(&__static,", .{c.text(c.column(methods.get(op), .name))});
        if (ptr) try out.appendSlice(c.work, "ptr,");
        try out.appendSlice(c.work, "__layout(size,align)");
        if (op == .resize) try out.appendSlice(c.work, ",new_size");
        try out.appendSlice(c.work, ")}");
    }
    try out.appendSlice(c.work, "};");
    const tokens = try @import("../builtin.zig").generated(
        c.work,
        c.view(p.buffer),
        @backingInt(c.ast(p.buffer).token(p.node)),
        out.items,
    );
    const receiver = try c.intern("__static");
    const make = try c.intern("__layout");
    const alignment = try c.intern("__Alignment");
    const interface = try c.intern("__Interface");
    const target: ids.Buffer = @fromBackingInt(@as(u32, @intCast(c.buffers.items.len)));
    var index: usize = 0;
    for (tokens.text.all, 0..) |name, i| {
        if (tokens.tags[i] == .raw_ident) continue;
        const def = if (name == receiver)
            d
        else if (name == make)
            layout.make
        else if (name == alignment)
            layout.alignment
        else if (name == interface) blk: {
            const method = methods.values[index];
            index += 1;
            break :blk method;
        } else continue;
        try c.direct.put(c.a, .{ .buffer = target, .token = @intCast(i) }, def);
    }
    try walk.derived(c.scope(d), p, tokens);
}

pub fn failureShim(c: *Crate, walk: anytype, d: ids.Def) !void {
    const p = c.column(d, .place);
    const make = (layoutConstructor(c, false) catch |err| return c.fault(p, .gap, @errorName(err))).make;
    const source =
        \\const _: () = {
        \\    #[rustc_std_internal_symbol]
        \\    unsafe fn __rust_alloc_error_handler(size:usize,align:usize)->! {
        \\        __handler(__layout(size,align))
        \\    }
        \\};
    ;
    const tokens = try @import("../builtin.zig").generated(
        c.work,
        c.view(p.buffer),
        @backingInt(c.ast(p.buffer).token(p.node)),
        source,
    );
    const handler = try c.intern("__handler");
    const layout = try c.intern("__layout");
    const target: ids.Buffer = @fromBackingInt(@as(u32, @intCast(c.buffers.items.len)));
    for (tokens.text.all, 0..) |name, i| {
        const def = if (name == handler) d else if (name == layout) make else continue;
        try c.direct.put(c.a, .{ .buffer = target, .token = @intCast(i) }, def);
    }
    try walk.derived(c.scope(d), p, tokens);
}

pub fn finish(c: *Crate) !void {
    const state = &c.builtins.attributes;
    try rename(c);
    var it = state.defaults.iterator();
    while (it.next()) |x| {
        if (proc.claimed(c, x.value_ptr.*, @import("../../symbols.zig").known("default"))) continue;
        try c.fault(x.key_ptr.*, .invalid_attribute, "default outside resolved derive");
    }
    state.defaults.clearRetainingCapacity();
    for (state.opaque_items.items) |x| {
        const defs = opaqueDefs(c, x) catch |err| {
            if (err == error.OutOfMemory) return error.OutOfMemory;
            try c.fault(x.attr, .gap, @errorName(err));
            continue;
        };
        const entry = try state.opaque_defs.getOrPut(c.a, x.item);
        if (entry.found_existing) {
            try c.fault(x.attr, .duplicate, "define_opaque");
            continue;
        }
        entry.value_ptr.* = defs;
        const owner = c.owners.get(x.item) orelse {
            try c.fault(x.attr, .gap, "define_opaque item");
            continue;
        };
        for (defs) |alias| {
            const owners = try state.opaque_owners.getOrPut(c.a, alias);
            if (!owners.found_existing) owners.value_ptr.* = .empty;
            if (mem.indexOfScalar(ids.Def, owners.value_ptr.items, owner) == null) {
                try owners.value_ptr.append(c.a, owner);
            }
        }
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
            \\macro_rules! tagged { ($d:ty,$m:ty)=>{#[crate::apply($d)] enum Value {#[$m] A{n:u32=7},B}} }
            \\tagged!(Build,default);
            \\#[exists(Value)] #[mark(Later)] fn foo(){}
            \\#[exists(Imported)] pub fn kept(){}
            \\#[exists(nested::Missing)] pub fn missing(){}
            \\#[exists(nested::Hidden)] pub fn private_item(){}
            \\use nested::Present as Imported;
            \\mod nested { pub struct Present; struct Hidden; }
            \\type Later=u32;
            \\#[lang="alloc_layout"] struct Shape;
            \\impl Shape {#[rustc_const_stable(feature="const_alloc_layout_unchecked",since="1.0")] unsafe fn make(a:usize,b:usize)->Self {Shape}}
            \\#[rustc_builtin_macro(alloc_error_handler)] pub macro handle($t:tt){}
            \\struct Boundary;
            \\impl Shape {#[unstable(feature="ptr_alignment_type")] unsafe fn typed(a:usize,b:Boundary)->Self {Shape}}
            \\#[stable(feature="global_alloc",since="1.0")] unsafe trait Memory {
            \\    unsafe fn clear(&self,s:Shape)->*mut u8 { loop{} }
            \\    unsafe fn give(&self,s:Shape)->*mut u8;
            \\    unsafe fn take(&self,p:*mut u8,s:Shape);
            \\    unsafe fn change(&self,p:*mut u8,s:Shape,n:usize)->*mut u8 { loop{} }
            \\}
            \\#[rustc_builtin_macro(global_allocator)] pub macro pool($t:tt){}
            \\#[pool] static INSTANCE:Shape=Shape;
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
    const c = try @import("../crate.zig").build(a, .{
        .symbols = syms,
        .id = @fromBackingInt(0),
        .name = "sample",
        .file = "src/lib.rs",
        .read = fixture.read,
        .edition = .rust2024,
    });
    for (c.faults()) |f| std.debug.print("{s}: {s}\n", .{ @tagName(f.code), f.text });
    try std.testing.expectEqual(0, c.faults().len);
    try std.testing.expect(c.lookup(c.table.root, .values, try c.intern("kept")) != null);
    try std.testing.expect(c.lookup(c.table.root, .values, try c.intern("missing")) == null);
    try std.testing.expect(c.lookup(c.table.root, .values, try c.intern("private_item")) == null);
    try std.testing.expectEqual(1, c.builtins.attributes.opaque_defs.count());
    try std.testing.expectEqual(4, mem.countScalar(@import("../defs.zig").Kind, c.rows.items(.kind), .impl));
    const failure = c.expansion(c.builtins.attributes.alloc_error.?) orelse return error.MissingShim;
    const b = c.expansion(c.builtins.attributes.allocator.?) orelse return error.MissingShim;
    var uses: ArrayList(@import("../gates.zig").Use) = .empty;
    try @import("../gates.zig").uses(a, &c, &uses);
    // Their attributes are the compiler's own words, for which no crate needs a gate.
    for (uses.items) |use| {
        if (use.feature) try std.testing.expect(use.place.buffer != b and use.place.buffer != failure);
    }
    const v = c.view(b);
    var count: usize = 0;
    for (0..v.tokens.text.len()) |i| {
        if (v.tokens.text.at(i) != try c.intern("__Interface")) continue;
        const method = c.direct.get(.{ .buffer = b, .token = @intCast(i) }) orelse return error.MissingMethod;
        try std.testing.expectEqual(v.tokens.text.at(i + 2), c.column(method, .name));
        count += 1;
    }
    try std.testing.expectEqual(4, count);
}

test "rust.builtin attributes write the allocator shim of a static that a macro wrote, and it needs no gate" {
    // As a macro that installs a `#[global_allocator]` does: the static's tokens, and so the shim's, are the macro's.
    const fixture = struct {
        fn read(_: A, _: Str) anyerror!Str {
            return
            \\#[lang="alloc_layout"] struct Shape;
            \\impl Shape {#[rustc_const_stable(feature="const_alloc_layout_unchecked",since="1.0")] unsafe fn make(a:usize,b:usize)->Self {Shape}}
            \\struct Boundary;
            \\impl Shape {#[unstable(feature="ptr_alignment_type")] unsafe fn typed(a:usize,b:Boundary)->Self {Shape}}
            \\#[stable(feature="global_alloc",since="1.0")] unsafe trait Memory {
            \\    unsafe fn clear(&self,s:Shape)->*mut u8 { loop{} }
            \\    unsafe fn give(&self,s:Shape)->*mut u8;
            \\    unsafe fn take(&self,p:*mut u8,s:Shape);
            \\    unsafe fn change(&self,p:*mut u8,s:Shape,n:usize)->*mut u8 { loop{} }
            \\}
            \\#[rustc_builtin_macro(global_allocator)] pub macro pool($t:tt){}
            \\macro_rules! install { () => { #[pool] static INSTANCE:Shape=Shape; } }
            \\install!();
            ;
        }
    };
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const syms = try a.create(tt.Symbols);
    try syms.init(a);
    defer syms.deinit();
    const names = @import("../crate.zig");
    var options: names.Options = .{
        .symbols = syms,
        .id = @fromBackingInt(0),
        .name = "sample",
        .file = "src/lib.rs",
        .read = fixture.read,
        .edition = .rust2024,
    };
    const c = try names.build(a, options);
    for (c.faults()) |f| std.debug.print("{s}: {s}\n", .{ @tagName(f.code), f.text });
    try std.testing.expectEqual(0, c.faults().len);
    const b = c.expansion(c.builtins.attributes.allocator.?) orelse return error.MissingShim;
    var uses: ArrayList(@import("../gates.zig").Use) = .empty;
    try @import("../gates.zig").uses(a, &c, &uses);
    for (uses.items) |use| if (use.feature) try std.testing.expect(use.place.buffer != b);

    options.source = try mem.concat(a, u8, &.{ "#![recursion_limit=\"1\"]\n", try fixture.read(a, options.file) });
    const limited = try names.build(a, options);
    try std.testing.expectEqual(1, limited.faults().len);
    try std.testing.expectEqual(.recursion_limit, limited.faults()[0].code);
    try std.testing.expect(limited.expansion(limited.builtins.attributes.allocator.?) == null);
}

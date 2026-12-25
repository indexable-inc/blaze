//! Lexical names are temporary. Only the places that introduce and use them survive.
const std = @import("std");
const nesting = @import("../nesting.zig");
const IdMap = @import("../map.zig").Map;
const ids = @import("../ids.zig");
const tree = @import("../syntax/tree.zig");
const d = @import("defs.zig");
const collect = @import("collect.zig");
const Crate = @import("crate.zig").Crate;
const known = @import("../symbols.zig").known;
const A = std.mem.Allocator;
const Index = tree.Index;
const Token = tree.Token;
const Place = d.Place;
const Res = d.Res;
const ArrayList = std.ArrayList;
const meta = std.meta;
const testing = std.testing;

pub fn resolve(a: A, c: *Crate, owner: ids.Def) !void {
    const row = c.row(owner);
    switch (row.kind) {
        .fn_,
        .const_,
        .static,
        .assoc_fn,
        .assoc_const,
        .assoc_type,
        .trait,
        .trait_alias,
        .impl,
        .struct_,
        .union_,
        .enum_,
        .type_alias,
        .field,
        .variant,
        .global_asm,
        => {},
        .constructor,
        .macro,
        .module,
        .use,
        .extern_crate,
        .foreign_type,
        .foreign_mod,
        .param_lifetime,
        .param_const,
        .param_type,
        .closure,
        .anon_const,
        .opaque_type,
        .param_impl,
        => return,
    }
    var w: Walk = .{ .a = a, .c = c, .owner = owner, .at = row.place };
    defer {
        w.heads.deinit(a);
        w.stack.deinit(a);
        w.regions.deinit(a);
        w.pending.deinit(a);
    }
    const outer = c.reader;
    defer c.reader = outer;
    c.reader = .{ .body = &w };
    try w.visit(row.place.node);
}

const Space = enum { local, label, lifetime, macro };
const Key = struct { name: ids.Symbol, context: ids.Context, space: Space };
const Entry = struct { key: Key, res: Res, prev: ?usize, label_scope: u32, constants: u32, region: usize = 0 };
const Region = struct {
    def: ids.Def,
    constrained: bool = false,
    returned: bool = false,
    in_bounds: bool = false,
    late: ?u32 = null,
};
const Pending = struct { place: Place, region: usize, depth: u32 };

/// Lowering must enter the same children that resolution creates.
pub fn functionTarget(c: *const Crate, callee: Place) ?ids.Def {
    const t = c.ast(callee.buffer);
    var n = callee.node;
    while (t.tag(n) == .expr_paren) n = t.as(.expr_paren, n).value;
    if (t.tag(n) != .expr_path) return null;
    const resolved = c.path(.{ .buffer = callee.buffer, .node = t.as(.expr_path, n).path }) orelse return null;
    if (resolved.unresolved != 0 or resolved.res != .def) return null;
    const target = resolved.res.def;
    const kind = c.column(target, .kind);
    if (kind != .fn_ and kind != .assoc_fn) return null;
    return target;
}

pub fn codeTarget(c: *const Crate, callee: Place) ?ids.Def {
    const target = functionTarget(c, callee) orelse return null;
    const p = c.column(target, .place);
    const tr = c.home(target).ast(p.buffer);
    if (tr.tag(p.node) != .item_fn or !tr.as(.item_fn, p.node).flags.code_params) return null;
    return target;
}

pub fn quotes(c: *const Crate, target: ids.Def, i: usize) bool {
    return @import("modes.zig").codeParam(c.home(target), c.column(target, .place), i);
}

pub const Walk = struct {
    a: A,
    c: *Crate,
    owner: ids.Def,
    enclosing: ?ids.Def = null,
    /// Those before the closure that comes next.
    attrs: []const Place = &.{},
    at: Place,
    heads: IdMap(Key, usize) = .empty,
    stack: ArrayList(Entry) = .empty,
    regions: ArrayList(Region) = .empty,
    pending: ArrayList(Pending) = .empty,
    phase: enum { bounds, input, projection, output, body } = .body,
    /// What `impl Trait` is outside a signature's own types: its own type, one more parameter, or not allowed.
    impls: enum { opaque_, parameter, refused } = .opaque_,
    barrier: u32 = 0,
    code_barrier: ?u32 = null,
    /// How many constants inside the body are around this place.
    constants: u32 = 0,
    /// In the type of a constant parameter, which names no other parameter.
    fixed: bool = false,
    depth: u32 = 0,
    recursion: u32 = 0,
    macro_depth: u32 = 0,
    canonical: ?struct { start: usize, end: usize } = null,
    /// Where the names of the pattern or parameter list being read begin: each is new there. Null: nothing binds.
    pattern: ?usize = null,
    /// Where the names of an `ensures` begin, which `before(..)` in it does not see.
    promised: usize = 0,
    /// Inside `before(..)`: the names that do not exist on entry.
    later: ?struct { start: usize, end: usize } = null,

    fn ast(w: *Walk) *const tree.Tree {
        return w.c.ast(w.at.buffer);
    }

    fn key(w: *Walk, tok: Token, space: Space) Key {
        const ctx = w.c.view(w.at.buffer).tokens.context(@backingInt(tok));
        return .{ .name = w.c.symbol(w.at, tok), .context = switch (space) {
            .macro, .lifetime => w.macroContext(ctx),
            .local, .label => ctx,
        }, .space = space };
    }

    // Mixed-site hygiene resolves nested macro calls at the invocation,
    // including recursive calls and helpers declared after the definition.
    fn macroContext(w: *Walk, ctx: ids.Context) ids.Context {
        return if (collect.opaqueMark(w.c, collect.definition(w.c, ctx))) ctx else .root;
    }

    // A local macro can capture locals visible where it was declared.
    // Walk back through definition contexts and exclude later shadows.
    fn lexical(w: *Walk, initial: Key) ?Entry {
        return w.stack.items[w.lexicalAt(initial) orelse return null];
    }

    fn lexicalAt(w: *Walk, initial: Key) ?usize {
        var k = initial;
        var limit = w.stack.items.len;
        while (true) {
            var id = w.heads.get(k);
            while (id) |i| {
                if (i < limit) return i;
                id = w.stack.items[i].prev;
            }
            const site = collect.localSite(w.c, k.context) orelse return null;
            var macro = w.heads.get(.{ .space = .macro, .name = site.name, .context = w.macroContext(site.context) });
            while (macro) |i| {
                if (i < limit and w.stack.items[i].res.def == site.def) {
                    limit = i;
                    k.context = site.written;
                    break;
                }
                macro = w.stack.items[i].prev;
            } else return null;
        }
    }

    fn set(w: *Walk, res: Res) !void {
        try w.c.record(w.at, .{ .res = res });
    }

    fn missing(w: *Walk, name: ids.Symbol) !void {
        try w.c.fault(
            w.at,
            if (w.c.outerParameter(w.owner, name, .types)) .outer_parameter else .unresolved_path,
            w.c.symbols.get(name),
        );
        try w.set(.err);
    }

    fn dependent(w: *Walk, name: ids.Symbol) !void {
        try w.c.fault(w.at, .dependent_parameter, w.c.symbols.get(name));
        try w.set(.err);
    }

    fn push(w: *Walk, k: Key, res: Res) !void {
        const slot = try w.heads.getOrPut(w.a, k);
        const prev = if (slot.found_existing) slot.value_ptr.* else null;
        slot.value_ptr.* = w.stack.items.len;
        try w.stack.append(w.a, .{
            .key = k,
            .prev = prev,
            .res = res,
            .label_scope = w.barrier,
            .constants = w.constants,
        });
    }

    fn restore(w: *Walk, n: usize) void {
        while (w.stack.items.len > n) {
            const e = w.stack.pop().?;
            if (e.prev) |prev| w.heads.getPtr(e.key).?.* = prev else std.debug.assert(w.heads.remove(e.key));
        }
    }

    fn lifetime(w: *Walk, token: ?Token) !void {
        const tok = token orelse return w.set(.inferred_lifetime);
        const k = w.key(tok, .lifetime);
        const word = w.c.symbols.get(k.name);
        if (std.mem.eql(u8, word, "'_")) return w.set(.inferred_lifetime);
        if (std.mem.eql(u8, word, "'static")) return w.set(.static_lifetime);
        if (w.heads.get(k)) |idx| {
            const e = w.stack.items[idx];
            if (e.res == .bound_lifetime) {
                var r = e.res;
                r.bound_lifetime.depth = w.depth - r.bound_lifetime.depth;
                return w.set(r);
            }
            if (w.fixed) return w.dependent(k.name);
            const reg = &w.regions.items[e.region];
            switch (w.phase) {
                .bounds => reg.in_bounds = true,
                .input => reg.constrained = true,
                .projection => {},
                .output => reg.returned = true,
                .body => return w.set(regionRes(reg.*, w.depth)),
            }
            return w.pending.append(w.a, .{ .place = w.at, .region = e.region, .depth = w.depth });
        }
        if (w.c.candidate(w.owner, k.name, .types)) |r| return if (w.fixed) w.dependent(k.name) else w.set(r);
        return w.missing(k.name);
    }

    fn regionRes(r: Region, depth: u32) Res {
        return if (r.late) |i| .{ .bound_lifetime = .{ .depth = depth, .index = i } } else .{ .def = r.def };
    }

    /// Refuses a lifetime parameter with the name of one that `scope` or an item around it declares.
    fn unshadowed(w: *Walk, tok: Token, scope: ?ids.Def) !void {
        const k = w.key(tok, .lifetime);
        if (scope) |x| if (k.context == .root and w.c.candidate(x, k.name, .types) != null)
            try w.c.fault(w.at, .duplicate, w.c.symbols.get(k.name));
    }

    fn binder(w: *Walk, list: tree.List) !void {
        if (list.len == 0) return;
        for (w.ast().list(list), 0..) |n, i| {
            if (w.ast().tag(n) == .param_lifetime) {
                const tok = w.ast().as(.param_lifetime, n).name;
                const k = w.key(tok, .lifetime);
                if (collect.reserved(w.c.symbols.get(k.name))) {
                    try w.c.fault(w.at, .lifetime_name, w.c.symbols.get(k.name));
                }
                for (w.ast().list(list)[0..i]) |before| {
                    if (w.ast().tag(before) == .param_lifetime and
                        meta.eql(w.key(w.ast().as(.param_lifetime, before).name, .lifetime), k))
                    {
                        try w.c.fault(w.at, .duplicate, w.c.symbols.get(k.name));
                        break;
                    }
                }
                // A function's own lifetimes are on the stack too.
                if (w.heads.contains(k)) {
                    try w.c.fault(w.at, .duplicate, w.c.symbols.get(k.name));
                } else {
                    try w.unshadowed(tok, w.owner);
                }
            }
        }
        w.depth += 1;
        for (w.ast().list(list), 0..) |n, i| {
            if (w.ast().tag(n) != .param_lifetime) return w.c.fault(w.at, .gap, "non-lifetime binder");
            const tok = w.ast().as(.param_lifetime, n).name;
            try w.push(w.key(tok, .lifetime), .{ .bound_lifetime = .{ .depth = w.depth, .index = @intCast(i) } });
        }
        try w.many(list);
    }

    /// Bind the first unresolved length at its path. Later occurrences point
    /// there too, so the body and callers use the same identity after hygiene.
    fn lengths(w: *Walk, f: @FieldType(tree.Node, "item_fn")) !void {
        const t = w.ast();
        const params = t.list(f.params);
        const Name = struct { key: Key, first: Place, count: u32 = 1 };
        var names: ArrayList(Name) = .empty;
        defer names.deinit(w.a);
        for (0..params.len + 1) |i| {
            const result = i == params.len;
            const ty = if (result) f.ret else blk: {
                const n = params[i];
                if (t.tag(n) != .param or !w.c.active(.{ .node = n, .buffer = w.at.buffer })) continue;
                break :blk t.as(.param, n).ty;
            };
            const path_id = (if (result) t.resultLength(ty) else t.lengthPath(ty)) orelse continue;
            const key_ = w.key(t.token(path_id), .local);
            if (w.c.candidate(w.owner, key_.name, .values) != null) continue;
            const here: Place = .{ .buffer = w.at.buffer, .node = path_id };
            const first = for (names.items) |*name| {
                if (!meta.eql(name.key, key_)) continue;
                name.count += 1;
                break name.first;
            } else blk: {
                if (result) continue;
                try names.append(w.a, .{ .key = key_, .first = here });
                break :blk here;
            };
            try w.c.record(here, .{ .res = .{ .local = first } });
        }
        for (names.items) |name| {
            const word = w.c.text(name.key.name);
            for (params) |param| {
                if (t.tag(param) != .param) continue;
                const pat = t.as(.param, param).pat;
                if (pat == .none or
                    t.tag(pat) != .pat_bind or
                    !meta.eql(name.key, w.key(t.as(.pat_bind, pat).name, .local)))
                {
                    continue;
                }
                try w.c.fault(
                    name.first,
                    .syntax,
                    try std.fmt.allocPrint(w.c.a, "length clashes with parameter `{s}`, rename one of them", .{word}),
                );
            }
            if (name.count == 1) {
                const upper = try std.ascii.allocUpperString(w.c.a, word);
                try w.c.fault(
                    name.first,
                    .syntax,
                    try std.fmt.allocPrint(
                        w.c.a,
                        "length name `{s}` occurs once. Use a slice or check the constant `{s}`",
                        .{ word, upper },
                    ),
                );
            }
            try w.push(name.key, .{ .local = name.first });
        }
    }

    fn function(w: *Walk, f: @FieldType(tree.Node, "item_fn")) !void {
        // A lifetime used only in the output, or in a predicate, is early-bound.
        // Delay recording signature uses until the last constraint has been seen.
        if (f.generics != .none and w.ast().tag(f.generics) == .generics) {
            for (w.ast().list(w.ast().as(.generics, f.generics).params)) |n| {
                if (w.ast().tag(n) != .param_lifetime) continue;
                const lt = w.ast().as(.param_lifetime, n);
                const k = w.key(lt.name, .lifetime);
                const r = w.c.candidate(w.owner, k.name, .types) orelse continue;
                if (r != .def) continue;
                try w.push(k, r);
                w.stack.items[w.stack.items.len - 1].region = w.regions.items.len;
                try w.regions.append(w.a, .{ .def = r.def, .in_bounds = lt.bounds.len != 0 });
            }
        }
        w.phase = .bounds;
        try w.visit(f.generics);
        if (f.body != .none and
            w.c.view(w.at.buffer).tokens.editionAt(@backingInt(w.ast().token(w.at.node))) == .blaze2027)
            try w.lengths(f);
        w.phase = .input;
        // The names of a function without a body are not read.
        try w.patterns(f.params, f.body != .none);
        w.phase = .output;
        try w.visit(f.ret);
        for (w.ast().list(f.from)) |source| try w.fromSource(source, f.params);
        // The future or the walk that a call returns is a type of its own.
        if (f.flags.suspends()) _ = try w.nested(w.at.node, .opaque_type);
        var next: u32 = 0;
        for (w.regions.items) |*r| {
            if (!r.in_bounds and (r.constrained or !r.returned)) {
                r.late = next;
                next += 1;
            }
        }
        for (w.pending.items) |p| try w.c.record(p.place, .{ .res = regionRes(w.regions.items[p.region], p.depth) });
        w.phase = .body;
        if (f.body == .none) try w.unnamed(f.params);
        if (w.c.builtins.attributes.contracts.count() != 0) {
            for (w.c.attrs(w.owner)) |at| {
                const clause = w.c.builtins.attributes.contracts.get(at) orelse continue;
                if (clause.law) continue;
                if (w.c.ast(at.buffer).tag(at.node) == .condition) {
                    try w.promise(at);
                    continue;
                }
                const range = w.c.ast(at.buffer).as(.attr, at.node).args;
                const tokens = try @import("builtin/input.zig").slice(
                    w.c.work,
                    w.c.view(at.buffer),
                    @backingInt(range.start) + 1,
                    @backingInt(range.end) - 1,
                );
                const view = try @import("tt.zig").index(w.c.work, w.c.symbols, tokens, at.buffer);
                const saved = w.at;
                defer w.at = saved;
                w.at = try w.c.parse(view, "", .{ .call = at }, .whole_expr);
                try w.visit(w.at.node);
            }
        }
        try w.visit(f.body);
    }

    fn promise(w: *Walk, at: Place) !void {
        std.debug.assert(at.buffer == w.at.buffer);
        const x = w.ast().as(.condition, at.node);
        const unnamed_answer = w.ast().tag(x.value) == .expr_closure and
            w.ast().tag(w.ast().as(.expr_closure, x.value).body) == .expr_within;
        if (x.kind == .ensures and !unnamed_answer) if (w.lexical(w.answer(at.node))) |named| if (named.res == .local)
            return w.c.fault(
                at,
                .syntax,
                "in `ensures`, `result` is what the function gives: give the parameter `result` another name",
            );
        w.promised = w.stack.items.len;
        try w.visit(x.value);
    }

    /// The name that the condition of an `ensures` has for what the function gives.
    fn answer(w: *Walk, n: Index) Key {
        const token = @backingInt(w.ast().token(n));
        return .{ .name = known("result"), .context = w.c.view(w.at.buffer).tokens.context(token), .space = .local };
    }

    // Only a parameter can be a source, even in a declaration where names never enter the local scope.
    fn fromSource(w: *Walk, source: Index, params: tree.List) !void {
        const t = w.ast();
        const token = t.as(.from_source, source).name;
        const name = w.c.symbol(w.at, token);
        const at: Place = .{ .buffer = w.at.buffer, .node = source };
        for (t.list(params)) |n| {
            if (!w.c.active(.{ .buffer = at.buffer, .node = n })) continue;
            var binding = n;
            const param = if (t.tag(n) == .param_self) t.as(.param_self, n).name else blk: {
                if (t.tag(n) != .param) continue;
                binding = t.as(.param, n).pat;
                if (binding == .none or t.tag(binding) != .pat_bind) continue;
                break :blk t.as(.pat_bind, binding).name;
            };
            if (w.c.symbol(at, param) == name)
                return w.c.record(at, .{ .res = .{ .local = .{ .buffer = at.buffer, .node = binding } } });
        }
        try w.c.issues.append(w.c.a, .{
            .place = at,
            .token = token,
            .code = .unresolved_path,
            .text = w.c.text(name),
        });
        try w.c.record(at, .{ .res = .err });
    }

    /// Modes precede the pattern. Only `mut` inside the pattern, as in `move mut x`, is refused.
    fn unnamed(w: *Walk, params: tree.List) !void {
        const t = w.ast();
        for (t.list(params)) |n| {
            const at: Place = .{ .buffer = w.at.buffer, .node = n };
            if (!w.c.active(at)) continue;
            switch (t.get(n)) {
                .param => |p| if (p.pat != .none) switch (t.get(p.pat)) {
                    .pat_wild => {},
                    .pat_bind => |b| if (b.flags.by_ref or b.flags.is_mut or b.sub != .none)
                        try w.c.fault(at, .parameter_pattern, ""),
                    else => try w.c.fault(at, .parameter_pattern, ""),
                },
                .param_self => |p| if (p.by_ref == .no and p.mutability == .mut)
                    try w.c.fault(at, .parameter_pattern, ""),
                else => {},
            }
        }
    }

    fn constructorPath(w: *Walk, n: Index) !bool {
        const t = w.ast();
        const p = t.as(.path, n);
        if (p.global == .expected or p.qself != .none or p.segments.len == 0) return false;
        const site: Place = .{ .buffer = w.at.buffer, .node = n };
        if (p.segments.len == 1 and w.lexical(w.key(t.token(t.list(p.segments)[0]), .local)) != null) return false;
        var small: [16]ids.Symbol = undefined;
        const seg = w.c.segments(
            site,
            if (p.segments.len <= small.len) &small else try w.c.a.alloc(ids.Symbol, p.segments.len),
        );
        const scope = w.c.scope(w.owner);
        const begin = w.c.start(site);
        return w.c.table.resolve(scope, .values, seg, begin) == null and
            w.c.table.resolve(scope, .types, seg, begin) != null;
    }

    fn path(w: *Walk, n: Index, ns: d.Namespace) anyerror!void {
        if (n == .none) return;
        const t = w.ast();
        if (t.tag(n) != .path) return w.visit(n);
        const prev = w.at;
        defer w.at = prev;
        w.at.node = n;
        const p = t.as(.path, n);
        // Only the body check knows the type that `.name` belongs to.
        if (p.global == .expected) return;
        const segments = t.list(p.segments);
        if (segments.len == 0) return w.c.fault(w.at, .syntax, "empty path");
        var first: ?Res = null;
        if (ns == .values and p.global == .no and p.qself == .none and segments.len == 1) {
            const k = w.key(t.token(segments[0]), .local);
            if (w.lexicalAt(k)) |i| {
                const e = w.stack.items[i];
                if (w.later) |later| {
                    if (i >= later.start and i < later.end) {
                        try w.c.fault(
                            w.at,
                            .syntax,
                            "`before(..)` reads what holds when the function starts: use its parameters, and `result` or a name of the condition outside it",
                        );
                        return w.set(.err);
                    }
                }
                if (e.constants != w.constants) {
                    try w.c.fault(w.at, .constant_local, w.c.symbols.get(k.name));
                    return w.set(.err);
                }
                first = e.res;
            }
        }
        var r = try w.c.resolvePath(w.owner, w.at, w.c.start(w.at), ns, first, true);
        // Follow imports, including renames. A user's unrelated Pin is ordinary.
        if (r.res == .def and w.c.view(w.at.buffer).tokens.editionAt(@backingInt(t.token(n))) == .blaze2027) {
            const home = w.c.home(r.res.def);
            for (home.langItems()) |item| {
                if (item.def != r.res.def or !std.mem.eql(u8, home.text(item.name), "pin")) continue;
                try w.c.fault(
                    w.at,
                    .syntax,
                    "keep pinning inside the Rust adapter and call its waiting function directly",
                );
                break;
            }
        }
        // A module shadows a primitive as a prefix, never as a bare type.
        if (ns == .types and
            p.global == .no and
            p.qself == .none and
            segments.len == 1 and
            r.res == .def and
            w.c.column(r.res.def, .kind) == .module)
        {
            const word = w.c.text(w.c.symbol(w.at, t.token(segments[0])));
            if (meta.stringToEnum(d.Prim, word)) |prim| {
                if (prim != .never) r.res = .{ .prim = prim };
            }
        }
        if (w.fixed and r.res == .def) switch (w.c.row(r.res.def).kind) {
            .param_type, .param_const => return w.dependent(w.c.symbol(w.at, t.token(segments[0]))),
            else => {},
        };
        if (r.unresolved < segments.len) try w.plainModules(segments[0 .. segments.len - r.unresolved], r.res);
        try w.c.record(w.at, r);
        const old = w.phase;
        defer w.phase = old;
        if (w.phase == .input and (p.qself != .none or r.unresolved != 0)) w.phase = .projection;
        try w.visit(p.qself);
        try w.many(p.segments);
        if (r.res == .def and r.unresolved < segments.len) {
            d.constArguments(w.c, w.at, segments[segments.len - 1 - r.unresolved], r.res.def);
        }
    }

    /// Only what is not a module takes generic arguments: the last segment, and the enum or trait before its item.
    fn plainModules(w: *Walk, segments: []const Index, res: Res) !void {
        const t = w.ast();
        for (segments[0 .. segments.len - 1], 1..) |seg, len| {
            if (t.as(.segment, seg).args == .none) continue;
            if (len + 1 == segments.len and res == .def) {
                const parent = w.c.home(res.def).row(res.def).parent;
                // A module can hold a variant that it imports.
                if (w.c.home(parent).row(parent).kind != .module and !try w.isModule(segments[0..len])) continue;
            }
            return w.c.fault(w.at, .module_arguments, w.c.text(w.c.symbol(w.at, t.token(seg))));
        }
    }

    fn isModule(w: *Walk, segments: []const Index) !bool {
        var buf: [16]ids.Symbol = undefined;
        const names = if (segments.len <= buf.len) buf[0..segments.len] else try w.a.alloc(ids.Symbol, segments.len);
        for (names, segments) |*name, seg| name.* = w.c.symbol(w.at, w.ast().token(seg));
        const r = w.c.table.resolve(w.c.scope(w.owner), .types, names, w.c.start(w.at)) orelse return false;
        return r.unresolved == 0 and r.res == .def and w.c.home(r.res.def).row(r.res.def).kind == .module;
    }

    fn bind(w: *Walk, p: @FieldType(tree.Node, "pat_bind")) anyerror!void {
        const k = w.key(p.name, .local);
        if (w.c.candidate(w.owner, k.name, .values)) |r| {
            if (r == .def) {
                const plain = !p.flags.by_ref and !p.flags.is_mut and p.sub == .none;
                const constant_ = switch (w.c.row(r.def).kind) {
                    .const_, .assoc_const, .param_const, .variant => true,
                    .constructor => w.c.unit(r.def),
                    .static => false,
                    else => null,
                };
                if (constant_) |is| {
                    if (is and plain) return w.set(r);
                    // An opaque macro's own names meet none of its caller's.
                    if (w.macroContext(k.context) == .root) try w.c.fault(w.at, .shadowed, w.c.symbols.get(k.name));
                }
            }
        }
        var r: Res = .{ .local = w.at };
        // Each nested alternative inherits the first binding transitively.
        if (w.canonical) |range| {
            if (w.heads.get(k)) |i| {
                if (i >= range.start and i < range.end) r = w.stack.items[i].res;
            }
        }
        if (r == .local and meta.eql(r.local, w.at)) {
            if (w.pattern) |start| {
                if (w.heads.get(k)) |i| {
                    if (i >= start) {
                        try w.c.fault(w.at, .duplicate, w.c.symbols.get(k.name));
                        try w.set(w.stack.items[i].res);
                        return w.visit(p.sub);
                    }
                }
            }
        }
        try w.push(k, r);
        try w.set(r);
        try w.visit(p.sub);
    }

    fn patterns(w: *Walk, list: tree.List, binds: bool) anyerror!void {
        const outer = .{ w.pattern, w.canonical };
        defer w.pattern, w.canonical = outer;
        w.pattern = if (binds) w.stack.items.len else null;
        w.canonical = null;
        try w.many(list);
    }

    fn whole(w: *Walk, n: Index) anyerror!void {
        const outer = .{ w.pattern, w.canonical };
        defer w.pattern, w.canonical = outer;
        w.pattern = w.stack.items.len;
        w.canonical = null;
        try w.visit(n);
    }

    fn alternatives(w: *Walk, list: tree.List) anyerror!void {
        const alts = w.ast().list(list);
        if (alts.len == 0) return w.c.fault(w.at, .syntax, "empty or-pattern");
        const start = w.stack.items.len;
        try w.visit(alts[0]);
        const end = w.stack.items.len;
        const enclosing = w.canonical;
        defer w.canonical = enclosing;
        w.canonical = .{ .start = start, .end = end };
        for (alts[1..]) |alt| {
            defer w.restore(end);
            try w.visit(alt);
            var bad = w.stack.items.len - end != end - start;
            for (w.stack.items[end..]) |e| {
                const first = e.prev orelse {
                    bad = true;
                    continue;
                };
                if (first < start or first >= end) {
                    bad = true;
                    continue;
                }
            }
            if (bad) try w.c.fault(w.at, .unresolved_path, "inconsistent or-pattern bindings");
        }
    }

    fn label(w: *Walk, t: tree.OptToken, introduce: bool) !void {
        const tok = t.unwrap() orelse return;
        const k = w.key(tok, .label);
        if (introduce) {
            const r: Res = .{ .label = w.at };
            try w.push(k, r);
            return w.set(r);
        }
        if (w.lexical(k)) |e| {
            if (e.label_scope == w.barrier) return w.set(e.res);
            try w.c.fault(w.at, .outer_label, w.c.symbols.get(k.name));
            return w.set(.err);
        }
        return w.missing(k.name);
    }

    fn expansion(
        w: *Walk,
        n: Index,
        args: tree.Range,
        in_condition: bool,
        kind: @import("../syntax/entry.zig").Entry,
    ) anyerror!void {
        if (w.macro_depth >= @import("../recursion.zig").ofCrate(w.c)) {
            return w.c.fault(w.at, .recursion_limit, "macro call");
        }
        w.macro_depth += 1;
        defer w.macro_depth -= 1;
        const walked = w.c.output(w.at) != null;
        try w.expand(n, args, kind);
        const stmt = kind == .stmts;
        if (w.c.output(w.at)) |out| {
            const prev = w.at;
            defer w.at = prev;
            w.at = out;
            if (stmt and w.ast().tag(out.node) == .block) {
                const list = w.ast().as(.block, out.node).stmts;
                // What a macro expanded earlier declares is in the block already.
                return if (walked) w.sequence(list) else w.statements(list);
            }
            return w.walk(out.node, in_condition);
        }
    }

    /// The macro that this body declares, visible here, and that the call's path names.
    pub fn localMacro(w: *Walk, call: Place, n: Index) ?ids.Def {
        const prev = w.at;
        defer w.at = prev;
        w.at = call;
        const segments = w.ast().list(w.ast().as(.path, n).segments);
        if (segments.len != 1) return null;
        const tok = w.ast().token(segments[0]);
        return w.macroNamed(w.c.symbol(w.at, tok), w.c.view(w.at.buffer).tokens.context(@backingInt(tok)));
    }

    pub fn macroNamed(w: *Walk, name: ids.Symbol, ctx: ids.Context) ?ids.Def {
        const r = w.lexical(.{ .name = name, .context = w.macroContext(ctx), .space = .macro }) orelse return null;
        return r.res.def;
    }

    /// A call whose path has an answer but which has no output failed before,
    /// and that is reported.
    fn expand(w: *Walk, n: Index, args: tree.Range, kind: @import("../syntax/entry.zig").Entry) anyerror!void {
        if (w.c.output(w.at) == null and w.c.path(.{ .buffer = w.at.buffer, .node = n }) == null) {
            try collect.expandBody(w.c, w.owner, w.localMacro(w.at, n), w.at, n, args, kind);
        }
    }

    /// Whether these statements declare an item. When none is written, this
    /// expands the macros called as statements, up to the first that declares one.
    fn declares(w: *Walk, list: tree.List) anyerror!bool {
        for (w.ast().list(list)) |n| if (collect.declaration(w.ast().tag(n))) return true;
        // `expansion` reports the limit.
        if (w.macro_depth >= @import("../recursion.zig").ofCrate(w.c)) return false;
        w.macro_depth += 1;
        defer w.macro_depth -= 1;
        const prev = w.at;
        defer w.at = prev;
        for (0..list.len) |i| {
            w.at = prev;
            w.at.node = w.ast().list(list)[i];
            switch (w.ast().get(w.at.node)) {
                inline .stmt_macro, .item_macro_call => |x| {
                    if (!try w.enabled(w.at, x.attrs)) continue;
                    try w.expand(x.path, x.args, .stmts);
                },
                else => continue,
            }
            w.at = w.c.output(w.at) orelse continue;
            if (w.ast().tag(w.at.node) == .block and try w.declares(w.ast().as(.block, w.at.node).stmts)) return true;
        }
        return false;
    }

    fn argument(w: *Walk, n: Index) anyerror!void {
        if (try d.constPath(w.c, w.owner, .{ .buffer = w.at.buffer, .node = n })) |i| return w.path(i, .values);
        try w.visit(n);
    }

    fn enabled(w: *Walk, p: Place, l: tree.List) !bool {
        if (l.len == 0) return true;
        if (try @import("attrs.zig").read(w.c, p, l) != null) return true;
        try w.c.inactive.put(w.c.work, p, {});
        return false;
    }

    fn statements(w: *Walk, list: tree.List) anyerror!void {
        if (try w.declares(list)) {
            const outer = w.owner;
            w.owner = try collect.block(w.c, outer, w.at, list, w);
            if (w.owner != outer) {
                w.c.rows.items(.const_context)[w.owner.index] = .{ .block = w.enclosing orelse outer };
            }
        }
        try w.sequence(list);
    }

    fn sequence(w: *Walk, list: tree.List) anyerror!void {
        for (0..list.len) |i| {
            const n = w.ast().list(list)[i];
            const tag = w.ast().tag(n);
            if (!collect.declaration(tag)) try w.visit(n) else try w.declared(.{ .buffer = w.at.buffer, .node = n });
        }
    }

    /// Textual macros enter scope at their declaration, and so do those that a macro on a declaration
    /// gives. Collection has expanded these, to a limited depth.
    fn declared(w: *Walk, at: Place) anyerror!void {
        const c = w.c;
        const t = c.ast(at.buffer);
        switch (t.get(at.node)) {
            .root => |x| for (t.list(x.items)) |n| try w.declared(.{ .buffer = at.buffer, .node = n }),
            .item_macro_call, .stmt_macro => if (c.output(at)) |given| try w.declared(given),
            .block => |x| for (t.list(x.stmts)) |n| try w.declared(.{ .buffer = at.buffer, .node = n }),
            inline else => |x| if (@hasField(@TypeOf(x), "attrs")) {
                if (c.replaced.get(at)) |list| {
                    for (list) |own| if (c.output(own)) |given| try w.declared(given);
                } else if (c.owners.get(at)) |def| {
                    if (@TypeOf(x) == @FieldType(tree.Node, "item_macro_rules")) {
                        const outer = w.at;
                        defer w.at = outer;
                        w.at = at;
                        try w.push(w.key(x.name, .macro), .{ .def = def });
                    }
                    for (c.attrs(def)) |own| if (c.output(own)) |given| try w.declared(given);
                } else for (t.list(x.attrs)) |n| {
                    if (c.output(.{ .buffer = at.buffer, .node = n })) |given| try w.declared(given);
                }
            },
        }
    }

    fn nested(w: *Walk, n: Index, kind: d.Kind) !ids.Def {
        return w.attributed(n, kind, .{});
    }

    fn attributed(w: *Walk, n: Index, kind: d.Kind, attrs: @import("attrs.zig").Attrs) !ids.Def {
        return w.c.add(
            .{
                .kind = kind,
                .name = .empty,
                .vis = .{ .restricted = w.c.scope(w.owner) },
                .parent = w.enclosing orelse w.owner,
                .place = .{ .buffer = w.at.buffer, .node = n },
            },
            attrs,
        );
    }

    fn constant(w: *Walk, n: Index, context: d.ConstContext) anyerror!void {
        if (n == .none) return;
        const outer = w.enclosing;
        defer w.enclosing = outer;
        w.enclosing = try w.nested(n, .anon_const);
        w.c.rows.items(.const_context)[w.enclosing.?.index] = context;
        w.constants += 1;
        defer w.constants -= 1;
        try w.visit(n);
    }

    /// A constant in a parameter's default belongs to the parameter: it sees only the parameters before it.
    fn default(w: *Walk, param: Index, n: Index) anyerror!void {
        if (n == .none) return;
        const outer = w.enclosing;
        defer w.enclosing = outer;
        w.enclosing = w.c.owners.get(.{ .buffer = w.at.buffer, .node = param }) orelse
            return error.UncollectedParameter;
        try w.visit(n);
    }

    fn binary(w: *Walk, n: Index, in_condition: bool) anyerror!void {
        const t = w.ast();
        // The left side of a long chain is as deep as the chain is long.
        const mark = w.c.scratch.mark();
        defer w.c.scratch.rewind(mark);
        const a = w.c.scratch.allocator();
        var right: ArrayList(Index) = .empty;
        // Only the uninterrupted chain of && from the condition root exports bindings.
        var chain: usize = 0;
        var left = n;
        while (true) switch (t.get(left)) {
            .expr_binary => |p| {
                if (in_condition and chain == right.items.len and p.op == .and_) chain += 1;
                try right.append(a, p.rhs);
                left = p.lhs;
            },
            .expr_paren => |p| left = p.value,
            else => break,
        };
        try w.walk(left, chain == right.items.len);
        while (right.pop()) |x| try w.walk(x, right.items.len < chain);
    }

    fn condition(w: *Walk, n: Index) anyerror!void {
        if (n != .none and w.ast().tag(n) == .block and w.ast().as(.block, n).kind == .const_)
            return w.constant(n, .condition);
        try w.walk(n, true);
    }

    fn many(w: *Walk, list: tree.List) anyerror!void {
        for (0..list.len) |i| try w.visit(w.ast().list(list)[i]);
    }

    fn codeArgument(w: *Walk, arg: Index) anyerror!void {
        const outer = w.enclosing;
        defer w.enclosing = outer;
        w.enclosing = try w.nested(arg, .closure);
        const saved = w.code_barrier;
        defer w.code_barrier = saved;
        w.barrier += 1;
        defer w.barrier -= 1;
        w.code_barrier = w.barrier;
        try w.visit(arg);
    }

    fn visit(w: *Walk, n: Index) anyerror!void {
        try w.walk(n, false);
    }

    fn walk(w: *Walk, n: Index, in_condition: bool) anyerror!void {
        if (n == .none) return;
        const prev = w.at;
        defer w.at = prev;
        w.at.node = n;
        if (!w.c.active(w.at)) return;
        // One parser level is up to four of these. A type 128 deep is written by build scripts (typenum).
        if (w.recursion >= nesting.limit) return w.c.fault(w.at, .gap, "deep nesting");
        w.recursion += 1;
        defer w.recursion -= 1;
        const t = w.ast();
        const checkpoint = w.stack.items.len;
        const depth = w.depth;
        defer w.depth = depth;
        const node = t.get(n);
        if (w.code_barrier == w.barrier and
            (node == .expr_try or
                (node == .expr_handle and node.expr_handle.rest == .yes) or
                node == .expr_return or
                node == .expr_fail or
                node == .expr_break or
                node == .expr_continue))
            return w.c.fault(
                w.at,
                .syntax,
                "move ?, return, break or continue before the call and pass the resulting value to the code parameter",
            );
        const outer = w.enclosing;
        defer w.enclosing = outer;
        const barrier = w.barrier;
        defer w.barrier = barrier;
        const constants = w.constants;
        defer w.constants = constants;
        switch (node) {
            // A block with items has its own traits in scope. Elsewhere the
            // body's owner says which ones are.
            .expr_method, .expr_path, .pat_path => {
                const row = w.c.row(w.owner);
                if (row.kind == .module and row.name == .empty and w.c.owners.get(w.at) == null)
                    try w.c.owners.put(w.c.work, w.at, t.len(), w.owner);
            },
            .expr_closure => |x| {
                const token = t.token(n);
                const old = !@import("../edition.zig").enabled(
                    .const_closures,
                    w.c.view(w.at.buffer).tokens.editionAt(@backingInt(token)),
                );
                const feature = known("const_closures");
                if (x.flags.is_const and
                    old and
                    !w.c.enables(feature) and
                    !@import("stability.zig").allowed(w.c, w.at, token, feature))
                    try w.c.fault(w.at, .feature_gate, "const_closures");
                w.enclosing = try w.attributed(n, .closure, .{ .places = w.attrs });
                w.attrs = &.{};
                if (x.flags.is_async) {
                    // `call_once` can need a future of its own. The place still finds the closure.
                    _ = try w.nested(n, .closure);
                    try w.c.owners.put(w.c.work, w.at, t.len(), w.enclosing.?);
                }
            },
            .ty_impl => {
                // `impl A<T = impl B>` in an argument declares two parameters of the function, not one inside the
                // other.
                const parameter = w.phase == .input or w.impls == .parameter;
                if (parameter) {
                    while (w.enclosing) |e| {
                        if (w.c.column(e, .kind) != .param_impl) break;
                        w.enclosing = w.c.column(e, .parent);
                    }
                }
                // Without a row, lowering the type refuses it.
                if (w.impls != .refused) w.enclosing = try w.nested(n, if (parameter) .param_impl else .opaque_type);
            },
            .block => |x| switch (x.kind) {
                .plain, .unsafe_, .try_ => {},
                .const_ => if (outer == null or !meta.eql(w.c.column(outer.?, .place), w.at)) {
                    w.enclosing = try w.nested(n, .anon_const);
                    w.c.rows.items(.const_context)[w.enclosing.?.index] = .inline_body;
                    w.constants += 1;
                },
                .async_, .async_move, .gen, .gen_move, .async_gen, .async_gen_move => {
                    w.enclosing = try w.nested(n, .closure);
                    w.barrier += 1;
                },
            },
            else => {},
        }
        switch (node) {
            inline .param,
            .param_self,
            .stmt_let,
            .stmt_expr,
            .stmt_macro,
            .arm,
            .pat_field,
            .expr_struct_field,
            .block,
            => |x| if (!try w.enabled(w.at, x.attrs)) return,
            .expr_attrs => |x| {
                const attrs = try @import("attrs.zig").read(w.c, w.at, x.attrs) orelse
                    return w.c.inactive.put(w.c.work, w.at, {});
                if (t.tag(x.value) == .expr_closure) w.attrs = attrs.places;
            },
            else => {},
        }
        switch (node) {
            .item_fn,
            .item_struct,
            .item_union,
            .item_enum,
            .item_const,
            .item_static,
            .item_type,
            .item_trait,
            .item_trait_alias,
            .item_impl,
            => {
                if (w.recursion != 1) return w.c.fault(w.at, .gap, "block item");
            },
            else => {},
        }
        switch (node) {
            .item_fn => |f| try w.function(f),
            inline .item_trait, .item_trait_alias => |p| {
                try w.visit(p.generics);
                try w.many(p.bounds);
            },
            .item_impl => |p| {
                try w.visit(p.generics);
                try w.visit(p.trait);
                try w.visit(p.self);
            },
            inline .item_struct, .item_union, .item_enum => |p| try w.visit(p.generics),
            .item_type => |p| {
                try w.visit(p.generics);
                try w.many(p.bounds);
                try w.visit(p.ty);
            },
            .item_const => |p| {
                try w.visit(p.generics);
                try w.visit(p.ty);
                try w.visit(p.value);
            },
            .item_static => |p| {
                try w.visit(p.ty);
                try w.visit(p.value);
            },
            .field => |p| {
                try w.visit(p.ty);
                try w.constant(p.default, .argument);
            },
            .variant => |p| try w.constant(p.discriminant, .argument),
            .generics => |p| {
                const outer_impls = w.impls;
                defer w.impls = outer_impls;
                w.impls = .refused;
                switch (w.c.column(w.owner, .kind)) {
                    .assoc_fn, .assoc_type, .assoc_const => for (w.ast().list(p.params)) |param| {
                        if (w.ast().tag(param) == .param_lifetime) {
                            try w.unshadowed(w.ast().as(.param_lifetime, param).name, w.c.column(w.owner, .parent));
                        }
                    },
                    else => {},
                }
                try w.many(p.params);
                try w.many(p.where_);
            },
            .param_lifetime => |p| try w.many(p.bounds),
            .param_type => |p| {
                {
                    // `fn f<I: Iterator<Item = impl A>>` and `impl<I: Iterator<Item = impl A>>` declare a parameter
                    // too.
                    const outer_impls = w.impls;
                    defer w.impls = outer_impls;
                    switch (w.c.column(w.owner, .kind)) {
                        .fn_, .assoc_fn, .impl => w.impls = .parameter,
                        else => {},
                    }
                    try w.many(p.bounds);
                }
                try w.default(n, p.default);
            },
            .param_const => |p| {
                {
                    const free = w.fixed;
                    defer w.fixed = free;
                    w.fixed = !w.c.enables(try w.c.symbols.intern("generic_const_parameter_types"));
                    try w.visit(p.ty);
                }
                try w.default(n, p.default);
            },
            .where_bound => |p| {
                defer w.restore(checkpoint);
                if (t.fieldBinder(p)) |field| {
                    if (!w.c.view(w.at.buffer).tokens.editionAt(@backingInt(t.token(n))).isBlaze())
                        return w.c.fault(w.at, .gap, "field binders require a Blaze edition");
                    if (field.written) |written| {
                        if (w.c.symbol(w.at, written.parameter) != w.c.symbol(w.at, written.subject))
                            return w.c.fault(w.at, .gap, "expected the bound type's projection");
                        try w.visit(written.path);
                    } else try w.visit(field.container);
                } else {
                    try w.binder(p.binder);
                    try w.visit(p.ty);
                }
                try w.many(p.bounds);
            },
            .where_const => |p| try w.constant(p.value, .condition),
            .where_outlives => |p| {
                try w.lifetime(p.lifetime);
                try w.many(p.bounds);
            },
            .bound_trait => |p| {
                defer w.restore(checkpoint);
                try w.binder(p.binder);
                // A callback names a language trait even if a local type shadows Fn.
                if (p.flags.callback) try w.many(t.as(.path, p.path).segments) else try w.visit(p.path);
            },
            .bound_outlives => |p| try w.lifetime(p.lifetime),
            .lifetime => try w.lifetime(t.token(n)),
            .param => |p| {
                try w.visit(p.ty);
                try w.constant(p.default, .record_default);
                // The names in a signature without a body bind nothing, so they meet no constant either.
                if (w.pattern != null) try w.visit(p.pat);
            },
            .param_self => |p| {
                if (p.by_ref == .yes) try w.lifetime(p.lifetime.unwrap());
                try w.visit(p.ty);
                // A macro may take the word `self` from its caller and write the `&` itself.
                try w.push(w.key(p.name, .local), .{ .local = w.at });
            },
            .path => try w.path(n, .types),
            .segment => |p| try w.visit(p.args),
            .angle_args => |p| {
                if (p.length.unwrap()) |length| {
                    const here: Place = .{ .buffer = w.at.buffer, .node = length };
                    const r = w.c.path(here);
                    if (r == null or r.?.res != .local)
                        try w.c.fault(here, .syntax, "a result length must name the length of an input slice");
                }
                for (t.list(p.args)) |arg| try w.argument(arg);
            },
            .bound_use => |p| for (t.list(p.args)) |arg| {
                if (t.tag(arg) != .path) {
                    try w.visit(arg);
                    continue;
                }
                const name = w.c.symbol(w.at, t.token(t.list(t.as(.path, arg).segments)[0]));
                try w.path(arg, if (w.c.candidate(w.owner, name, .types) != null) .types else .values);
            },
            .paren_args => |p| {
                const outer_impls = w.impls;
                defer w.impls = outer_impls;
                if (w.impls == .parameter) w.impls = .refused;
                try w.many(p.inputs);
                try w.visit(p.output);
            },
            .assoc_eq => |p| {
                try w.visit(p.args);
                try w.argument(p.value);
            },
            .assoc_bound => |p| {
                try w.visit(p.args);
                try w.many(p.bounds);
            },
            .ty_path => |p| try w.visit(p.path),
            .ty_ref => |p| {
                try w.lifetime(p.lifetime.unwrap());
                try w.visit(p.ty);
            },
            inline .ty_ptr, .ty_paren, .ty_maybe => |p| try w.visit(p.ty),
            .ty_slice => |p| try w.visit(p.elem),
            .ty_const => |p| try w.constant(p.value, .argument),
            .ty_array => |p| {
                try w.visit(p.elem);
                if (t.lengthPath(n)) |path_| {
                    if (w.c.path(.{ .buffer = w.at.buffer, .node = path_ })) |r| {
                        if (r.res == .local) return;
                    }
                }
                // `[T; _]` has no expression that could be a body.
                if (t.tag(p.len) != .expr_infer) try w.constant(p.len, .array_length);
            },
            .ty_record => |p| for (0..p.elems.len) |i| {
                const field = w.ast().as(.field, w.ast().list(p.elems)[i]);
                try w.visit(field.ty);
                try w.constant(field.default, .record_default);
            },
            inline .ty_tuple, .ty_union, .expr_tuple, .expr_array, .pat_tuple, .pat_slice => |p| try w.many(p.elems),
            .ty_fails => |p| {
                try w.visit(p.ok);
                try w.visit(p.err);
            },
            inline .ty_impl, .ty_dyn => |p| try w.many(p.bounds),
            inline .ty_fn, .expr_closure => |p, tag| {
                defer w.restore(checkpoint);
                w.barrier += 1;
                defer w.barrier -= 1;
                try w.binder(p.binder);
                try w.patterns(p.params, tag == .expr_closure);
                if (tag == .expr_closure and p.flags.result) {
                    try w.push(w.answer(n), .{ .local = .{ .buffer = w.at.buffer, .node = n } });
                }
                try w.visit(p.ret);
                if (tag == .expr_closure) try w.visit(p.body) else try w.unnamed(p.params);
            },
            .ty_unsafe_binder => |p| {
                defer w.restore(checkpoint);
                try w.binder(p.binder);
                try w.visit(p.ty);
            },
            .ty_pattern => |p| {
                defer w.restore(checkpoint);
                try w.visit(p.ty);
                try w.visit(p.pat);
                if (w.c.countPrefix(w.at)) |first| {
                    if (w.c.view(w.at.buffer).tokens.editionAt(first) == .blaze2027)
                        try w.c.fault(w.at, .syntax, "write the count range directly, as in 0..64, without `usize is`");
                }
            },
            inline .ty_macro, .pat_macro, .expr_macro, .stmt_macro, .item_macro_call => |p, tag| try w.expansion(
                p.path,
                p.args,
                in_condition,
                switch (tag) {
                    .ty_macro => .whole_ty,
                    .pat_macro => .whole_pat,
                    .expr_macro => .called_expr,
                    .stmt_macro, .item_macro_call => .stmts,
                    else => unreachable,
                },
            ),
            .pat_bind => |p| try w.bind(p),
            inline .pat_path, .expr_path => |p| try w.path(p.path, .values),
            inline .pat_range, .expr_range => |p| {
                const edition = w.c.view(w.at.buffer).tokens.editionAt(@backingInt(t.token(n)));
                if (p.kind == .dotted and edition != .rust2015 and edition != .rust2018) {
                    try w.c.fault(w.at, .dotted_range, "");
                }
                try w.visit(p.start);
                try w.visit(p.end);
            },
            inline .pat_ref, .pat_deref, .pat_box, .pat_paren, .pat_field => |p| try w.visit(p.pat),
            .pat_tuple_struct => |p| {
                try w.path(p.path, .values);
                try w.many(p.elems);
            },
            .pat_struct => |p| {
                try w.visit(p.path);
                try w.many(p.fields);
            },
            .pat_or => |p| try w.alternatives(p.alts),
            .pat_guard => |p| {
                try w.visit(p.pat);
                try w.condition(p.cond);
            },
            .stmt_let => |p| {
                try w.visit(p.ty);
                try w.visit(p.init);
                try w.visit(p.else_);
                try w.whole(p.pat);
            },
            .block => |p| {
                defer w.restore(checkpoint);
                try w.label(p.label, true);
                const owner = w.owner;
                defer w.owner = owner;
                if (w.enclosing == null) w.enclosing = owner;
                try w.statements(p.stmts);
            },
            .arg_const => |p| try w.constant(p.value, .argument),
            inline .ty_typeof,
            .pat_lit,
            .stmt_expr,
            .expr_unary,
            .expr_borrow,
            .expr_mode,
            .expr_field,
            .expr_try,
            .expr_await,
            .expr_yield,
            .expr_become,
            .expr_return,
            .expr_yeet,
            .expr_fail,
            .expr_struct_field,
            => |p| try w.visit(p.value),
            inline .expr_paren, .expr_attrs => |p| try w.walk(p.value, in_condition),
            .expr_binary => try w.binary(n, in_condition),
            inline .expr_assign, .expr_assign_op => |p| {
                try w.visit(p.lhs);
                try w.visit(p.rhs);
            },
            // The type of the parameter resolved the ends, and the binding needs no name.
            .expr_within => {},
            .expr_before => |p| {
                // A closure in it belongs to the function and not to a closure of the condition.
                w.enclosing = null;
                w.barrier += 1;
                w.later = .{ .start = w.promised, .end = w.stack.items.len };
                defer w.later = null;
                try w.visit(p.value);
            },
            .expr_default => |p| {
                try w.visit(p.value);
                try w.visit(p.other);
            },
            .expr_cast => |p| {
                try w.visit(p.value);
                try w.visit(p.ty);
            },
            .expr_call => |p| {
                // Braced structs only have a type binding. Prefer a value
                // binding when both namespaces contain the name.
                if (p.args.len != 0 and
                    t.tag(t.list(p.args)[0]) == .expr_struct_field and
                    t.tag(p.callee) == .expr_path and
                    try w.constructorPath(t.as(.expr_path, p.callee).path))
                    try w.path(t.as(.expr_path, p.callee).path, .types)
                else
                    try w.visit(p.callee);
                if (codeTarget(w.c, .{ .buffer = w.at.buffer, .node = p.callee })) |target| {
                    var pos: usize = 0;
                    for (0..p.args.len) |i| {
                        const arg = w.ast().list(p.args)[i];
                        if (quotes(w.c, target, pos)) try w.codeArgument(arg) else try w.visit(arg);
                        if (w.c.active(.{ .buffer = w.at.buffer, .node = arg })) pos += 1;
                    }
                    return;
                }
                var buf: [16]u8 = undefined;
                const legacy = try @import("legacy.zig").of(
                    w.c,
                    .{ .buffer = w.at.buffer, .node = p.callee },
                    &buf,
                ) orelse return w.many(p.args);
                for (0..p.args.len) |i| {
                    const arg = w.ast().list(p.args)[i];
                    if (!legacy.has(i)) {
                        try w.visit(arg);
                    } else {
                        try w.constant(arg, if (legacy.param(w.c, i)) |x| .{ .parameter = x } else .argument);
                    }
                }
            },
            .expr_method => |p| {
                try w.visit(p.receiver);
                try w.visit(p.generics);
                try w.many(p.args);
            },
            .expr_index => |p| {
                try w.visit(p.value);
                try w.visit(p.index);
            },
            .expr_member => |p| {
                try w.visit(p.value);
                try w.visit(p.member);
            },
            .expr_if => |p| {
                try w.condition(p.cond);
                try w.visit(p.then);
                w.restore(checkpoint);
                try w.visit(p.else_);
            },
            .expr_with => |p| {
                defer w.restore(checkpoint);
                try w.many(p.entries);
                try w.visit(p.body);
            },
            inline .expr_let, .expr_is => |p, tag| {
                defer if (tag == .expr_is and !in_condition) w.restore(checkpoint);
                try w.visit(p.value);
                try w.whole(p.pat);
            },
            inline .expr_match, .expr_handle => |p| {
                try w.visit(p.value);
                try w.many(p.arms);
            },
            .arm => |p| {
                defer w.restore(checkpoint);
                try w.whole(p.pat);
                try w.condition(p.guard);
                try w.visit(p.body);
            },
            inline .expr_while, .expr_for, .expr_loop => |p, tag| {
                defer w.restore(checkpoint);
                if (tag == .expr_for) {
                    const domain = if (p.kind == .@"inline")
                        d.Reflection.domain(&w.c.sources()[@backingInt(w.at.buffer)], w.c.symbols, p.iter)
                    else
                        null;
                    try w.visit(if (domain) |r| r.args else p.iter);
                }
                try w.label(p.label, true);
                if (tag == .expr_while) try w.condition(p.cond);
                if (tag == .expr_for) try w.whole(p.pat);
                try w.visit(p.body);
            },
            .expr_break => |p| {
                try w.label(p.label, false);
                try w.visit(p.value);
            },
            .expr_continue => |p| try w.label(p.label, false),
            .expr_repeat => |p| {
                try w.visit(p.value);
                try w.constant(p.len, .repeat_count);
            },
            .expr_struct => |p| {
                try w.visit(p.path);
                try w.many(p.fields);
                try w.visit(p.base);
            },
            .rtn_args,
            .ty_never,
            .ty_infer,
            .ty_self_implicit,
            .pat_wild,
            .pat_rest,
            .pat_never,
            .stmt_empty,
            .lit,
            .expr_infer,
            .expr_row,
            .from_source,
            .invalid,
            => {},
            .expr_text => {
                try @import("interpolation.zig").expand(w.c, w.owner, w.at);
                w.at = w.c.output(w.at) orelse return;
                try w.visit(w.at.node);
            },
            .expr_builtin => |x| if (try @import("builtin.zig").expression(w.c, w.at, x)) |operand| {
                w.at = operand;
                try w.visit(operand.node);
            },
            .root,
            .attr,
            .doc,
            .clause,
            .condition,
            .visibility,
            .item_use,
            .item_mod,
            .item_extern_crate,
            .item_foreign_mod,
            .item_macro_rules,
            .item_macro,
            .item_reuse,
            .item_global_asm,
            .use_tree,
            .data_unit,
            .data_tuple,
            .data_record,
            .lazy_body,
            => try w.c.fault(w.at, .gap, @tagName(node)),
        }
    }
};

test "rust.names a name of the item around, and a label outside a closure, are refused as such" {
    const front = @import("crate.zig");
    const Str = []const u8;
    const fixture = struct {
        fn read(_: A, source: Str) anyerror!Str {
            return source;
        }
    };
    inline for ([_]struct { Str, d.Code }{
        .{ "fn f<T>() { fn g(x: T) {} }", .outer_parameter },
        .{ "fn f<const N: usize>() { static X: usize = N; }", .outer_parameter },
        .{ "fn f<'a>() { fn g(x: &'a u8) {} }", .outer_parameter },
        .{ "struct S; impl S { fn f() { fn g(x: Self) {} } }", .outer_parameter },
        .{ "trait R<T> { fn f() { struct Q(T); } }", .outer_parameter },
        .{ "fn f<T>() { fn g() { T } }", .unresolved_path },
        .{ "fn f() { fn g(x: T) {} }", .unresolved_path },
        .{ "fn f() { 'a: loop { || { break 'a }; } }", .outer_label },
        .{ "fn f() { 'a: loop {} break 'a; }", .unresolved_path },
        .{ "fn f(x: u8) { fn g() { x; } }", .outer_local },
        .{ "fn f() { let x = 1; { struct S; impl S { fn g() { || x; } } } }", .outer_local },
        .{ "fn f() { { let x = 1; } fn g() { x; } }", .unresolved_path },
        .{ "fn f() { fn g() { x; } let x = 1; }", .unresolved_path },
        .{ "fn f() { fn g() { |x: u8| 1; x; } }", .unresolved_path },
        .{ "fn f() { let x = 1; enum E { A = x } }", .constant_local },
        .{ "fn f() { let x = 1; const Y: u8 = x; }", .constant_local },
        .{ "fn f(x: usize) { [0; x]; }", .constant_local },
        .{ "fn f(x: usize) { const { x }; }", .constant_local },
        .{ "struct T(u8); fn f() { let T = 1; }", .shadowed },
        .{ "struct U; fn f() { let ref U = 1; }", .shadowed },
        .{ "const C: u8 = 1; fn f() { let mut C = 1; }", .shadowed },
        .{ "static X: u8 = 1; fn f(X: u8) {}", .shadowed },
        .{ "enum E { A(u8), B } use E::*; fn f() { let A = 1; }", .shadowed },
        .{ "fn f<const N: usize>() { let mut N = 1; }", .shadowed },
        .{ "fn f<T, T>() {}", .duplicate },
        .{ "mod a { pub mod b {} } use a::b::{self, self};", .duplicate },
        .{ "mod a { pub mod b {} } use a::b::{self}; use a::b;", .duplicate },
        .{ "fn f<'a, 'a>() {}", .duplicate },
        .{ "struct S<T, const T: usize>;", .duplicate },
        .{ "trait R<T> { fn f<T>(); }", .duplicate },
        .{ "trait R<T> { type X<T>; }", .duplicate },
        .{ "struct S<T>(T); impl<T> S<T> { fn f<const T: u8>() {} }", .duplicate },
        .{ "macro_rules! m { ($t:ident) => { fn f<T, $t>() {} } } m!(T);", .duplicate },
        .{ "type F = for<'a, 'a> fn(&'a u8);", .duplicate },
        .{ "fn f(a: u8, a: u8) {}", .duplicate },
        .{ "fn f((a, b): (u8, u8), b: u8) {}", .duplicate },
        .{ "fn f() { |a: u8, a: u8| a; }", .duplicate },
        .{ "fn f(v: (u8, u8)) { let (a, a) = v; }", .duplicate },
        .{ "fn f(v: u8) { match v { x @ x => {} } }", .duplicate },
        .{ "fn f(v: (u8, u8)) { match v { (x, x) | (x, _) => {} } }", .duplicate },
        .{ "fn f(v: (u8, u8)) { match v { (x, _) | (x, x) => {} } }", .duplicate },
        .{ "fn f(v: (u8, u8)) { for (x, x) in v {} }", .duplicate },
        .{
            "mod a { pub fn f() {} } mod m { use crate::a::f; use crate::a::f as g; use crate::a::*; use crate::{a::f}; }",
            .duplicate,
        },
        .{ "mod m {} use self::m;", .duplicate },
        .{ "struct S<'static>(u8);", .lifetime_name },
        .{ "fn f<'_>() {}", .lifetime_name },
        .{ "type F = for<'_> fn();", .lifetime_name },
        .{ "struct S<'a, const N: &'a u8>;", .dependent_parameter },
        .{ "fn f<'a, const N: &'a u8>(x: &'a u8) {}", .dependent_parameter },
        .{ "struct S<const A: usize, const N: [u8; A]>;", .dependent_parameter },
        .{ "struct S<T>(T); impl<T> S<T> { fn m<const N: T>() {} }", .dependent_parameter },
        .{ "mod m { pub use E::V; pub enum E<T> { V, W(T) } } fn f() { m::<u8>::V; }", .module_arguments },
        .{ "mod m { pub trait T { fn g() {} } impl T for u8 {} } fn f() { <u8 as m<u8>::T>::g() }", .module_arguments },
        .{ "mod m { pub struct S; } fn f(x: self::<u8>::m::S) {}", .module_arguments },
        .{ "mod m { pub trait T {} } fn f<X: m<u8>::T>() {}", .module_arguments },
        .{ "mod m { pub const C: u8 = 1; } fn f(x: u8) { match x { m::<u8>::C => {}, _ => {} } }", .module_arguments },
        .{ "trait T {} pub impl T for u8 {}", .needless_visibility },
        .{ "struct S; pub impl S { pub fn f() {} }", .needless_visibility },
        .{ "pub extern \"C\" { pub fn f(); }", .needless_visibility },
        .{ "trait T { pub fn f(); }", .needless_visibility },
        .{ "trait T { fn f(); } impl T for u8 { pub(crate) fn f() {} }", .needless_visibility },
        .{ "enum E { pub V }", .needless_visibility },
        .{ "enum E { V { pub a: u8 } }", .needless_visibility },
        .{ "macro_rules! m { ($v:vis) => { enum E { $v V } } } m!(pub);", .needless_visibility },
        .{ "extern \"C\" { fn f((a, b): (u8, u8)); }", .parameter_pattern },
        .{ "extern \"C\" { fn f(mut a: u8); }", .parameter_pattern },
        .{ "trait T { fn f((a, b): (u8, u8)); }", .parameter_pattern },
        .{ "trait T { fn f(ref a: u8); }", .parameter_pattern },
        .{ "trait T { fn f(mut self); }", .parameter_pattern },
        .{ "type F = fn(&a: &u8);", .parameter_pattern },
        .{ "fn f(x: u8) { match x { 0...3 => {} _ => {} } }", .dotted_range },
        .{ "enum E {} pub(in crate::E) struct S;", .no_module },
        .{ "mod m {} pub(in crate::m) struct S;", .unrelated_module },
        .{ "pub(in crate::none) struct S;", .unresolved_path },
    }) |case| {
        errdefer std.debug.print("{s}\n", .{case[0]});
        var arena = std.heap.ArenaAllocator.init(testing.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        const syms = try a.create(front.Symbols);
        try syms.init(a);
        defer syms.deinit();
        const c = try front.build(a, .{
            .symbols = syms,
            .id = @fromBackingInt(0),
            .name = "sample",
            .file = case[0],
            .read = fixture.read,
            .edition = .rust2021,
        });
        try testing.expectEqual(1, c.faults().len);
        try testing.expectEqual(case[1], c.faults()[0].code);
    }
}

test "rust.names macros written in a loop use its label, given blocks end statements, and an import does not see itself" {
    const front = @import("crate.zig");
    const Str = []const u8;
    const fixture = struct {
        fn read(_: A, source: Str) anyerror!Str {
            return source;
        }
    };
    const sum = comptime blk: {
        var text: [700][4]u8 = undefined;
        @memset(&text, " + 1".*);
        const done = text;
        break :blk @as(*const [2800]u8, @ptrCast(&done));
    };
    const deep = "mod a { pub mod a { pub mod a { pub fn q() {} } pub fn r() {} } pub fn s() {} } ";
    const lives = " struct S<'a>(&'a u8); trait N<Y>{} trait R{fn g<'c>(); type X<'c>;}";
    for ([_]struct { Str, usize }{
        // Names a `macro` writes into its caller's block: its own to see, and not shared by two calls.
        .{
            "macro weak($n:ident) { static WORD: () = (); use inner::part; let $n = (&WORD, part); } mod inner { pub static part: () = (); } fn f() { weak!(a); weak!(b); (a, b); }",
            0,
        },
        .{ "macro weak() { static WORD: () = (); } fn f() { weak!(); &WORD; }", 1 },
        .{ "macro weak($n:ident) { static $n: () = (); } fn f() { weak!(WORD); &WORD; }", 0 },
        .{ "macro weak() { { static WORD: () = (); { fn g() {} &WORD; } } } fn f() { weak!(); weak!(); }", 0 },
        .{ "macro_rules! m { ($t:ident) => { fn f(a: u8, $t: u8) {} } } m!(a);", 0 },
        .{ "macro m($t:ident) { fn f<T, $t>(a: T, b: $t) {} } m!(T);", 0 },
        .{ "trait R { fn f(a: u8, a: u8); } type F = fn(a: u8, a: u8);", 0 },
        .{
            "static X: u8 = 1; struct T(u8); trait R { fn f(X: u8, T: T); } type F = fn(X: u8, T: T) -> T; extern \"C\" { fn g(X: u8, T: T); }",
            0,
        },
        .{ "static X: u8 = 1; fn f() { |X: u8| 1; }", 1 },
        .{
            "struct T(u8); const K: u8 = 1; static Z: u8 = 1; type F = fn(T: T, K: u8, Z: u8); trait R { fn f(T: T, K: u8, Z: u8); } extern \"C\" { fn g(T: u8, K: u8, Z: u8); }",
            0,
        },
        .{ "fn f<T>(a: u8) { fn g<T>(a: u8) {} let a = a; let a = |a: u8| a; }", 0 },
        .{
            "fn f(v: (u8, (u8, u8))) { match v { (x, (1, y) | (y, 1)) | (y, (x, _) | (_, x)) => {} (x, _) => {} } }",
            0,
        },
        .{ "fn f(v: u8) { match v { x if { let x = 1; true } => {} x => { let x = x; } } }", 0 },
        .{ "mod a { pub fn f() {} pub mod f {} } use a::f; use a::f as g; use a::*;", 0 },
        .{ "fn f() { 'a: loop { macro_rules! next { () => { continue 'a } } next!(); } }", 0 },
        .{ "fn f() { 'a: loop { macro_rules! next { () => { break 'a } } { next!() } } }", 0 },
        .{ "trait T {} fn f<'a, U, const N: usize>(x: &'a U) -> impl T + use<'a, U, N> {}", 0 },
        // `macro_rules!` keeps labels apart, and not lifetimes: rustc accepts this.
        .{
            "macro_rules! i { ($t:ty) => { &'x $t } } macro_rules! o { ($l:lifetime $($t:tt)*) => { for<$l> fn(&$l u8) -> $($t)* } } macro_rules! b { ($t:ty) => { o!('x i!($t)) } } type A = b!(u8);",
            0,
        },
        .{ "macro_rules! i { () => { fn g(x: &'a u8) {} } } struct S<'a>(&'a u8); impl<'a> S<'a> { i!(); }", 0 },
        // A lifetime does not take the name of one in scope. An item inside a body sees none of those around it.
        .{ "impl<'a> S<'a>{fn f<'a>(){}}" ++ lives, 1 },
        .{ "impl<'a> S<'a>{fn f<'a>()->impl N<u8>{}}" ++ lives, 1 },
        .{ "impl<'a> S<'a>{fn f<'b>(){}}" ++ lives, 0 },
        .{ "trait P<'a>{type X<'a>;}" ++ lives, 1 },
        .{ "trait P<'a>{type X<'b>; fn f(&'a self);}" ++ lives, 0 },
        .{ "impl<'a> S<'a>{fn f(x:for<'a> fn(&'a u8)){}}" ++ lives, 1 },
        .{ "fn f<'a>(x:&'a u8,y:for<'a> fn(&'a u8)){}" ++ lives, 1 },
        .{ "fn f<'a>(x:&'a u8,y:for<'b> fn(&'b u8)){}" ++ lives, 0 },
        .{ "type C=for<'a> fn(for<'a> fn(&'a u8));" ++ lives, 1 },
        .{ "type C=for<'a> fn(fn(&'a u8),for<'b> fn(&'b u8))->for<'b> fn(&'b u8);" ++ lives, 0 },
        .{ "fn f<'a,T>(x:&'a T) where for<'a> &'a T:N<u8>{}" ++ lives, 1 },
        .{ "fn f<'a,T:for<'a> N<&'a u8>>(x:&'a T){}" ++ lives, 1 },
        .{ "fn f<'b,T:for<'a> N<&'a u8>,U:for<'a> N<&'a u8>>(x:&'b T){}" ++ lives, 0 },
        .{ "impl<'a> S<'a>{fn f(){fn g<'a>(x:&'a u8){} struct Z<'a>(&'a u8); impl<'a> Z<'a>{}}}" ++ lives, 0 },
        // Not a label from the call, and not through a closure.
        .{ "macro_rules! next { () => { continue 'a } } fn f() { 'a: loop { next!(); } }", 1 },
        .{ "fn f() { 'a: loop { macro_rules! next { () => { break 'a } } || next!(); } }", 1 },
        .{
            "trait A { type E; fn a() -> Self::E; } macro_rules! e { ($t:ty, $r:ty) => { fn f() -> <$t as $r>::E { <$t as $r>::a() } } } struct R; e!(R, crate::A);",
            0,
        },
        .{
            "mod m { pub trait A { fn a(); } } macro_rules! e { ($r:ty) => { fn f() { <R as $r::A>::a() } } } struct R; e!(m);",
            2,
        },
        .{
            "macro_rules! e { () => { struct X; } } macro_rules! h { ($e:expr) => { $e; let _ = X; } } fn f() { h!(e!()); }",
            0,
        },
        .{ "macro_rules! e { () => { struct X; } } macro_rules! h { () => { e!() } } fn f() { h!{} let _ = 1; }", 0 },
        .{ "macro_rules! e { () => { struct X; } } fn f() { e!() }", 1 },
        .{ "macro_rules! e { () => {} } fn f() { e!() }", 1 },
        .{ "macro_rules! e { () => { { 1 } == 1 } } fn f() -> bool { e!() }", 0 },
        .{ "fn g() {} macro_rules! e { () => { g(); } } fn f() { e!() }", 0 },
        .{ "fn g() {} macro_rules! e { () => { g(); g(); } } fn f() { e!() }", 1 },
        // `$crate` in a matcher takes a `$crate`, and a written `crate` takes only that word.
        .{
            "macro_rules! s { (@p $crate::A) => { $crate::A }; ($($t:tt)*) => { s!(@p $crate::A) }; } struct A; fn f() { s![]; }",
            0,
        },
        .{
            "macro_rules! s { (crate) => { 1 }; ($c:tt) => { nope }; } macro_rules! v { () => { s!($crate) }; } fn f() { v!(); }",
            1,
        },
        .{
            "macro_rules! s { (crate) => { 1 }; ($c:tt) => { nope }; } macro_rules! v { () => { s!(crate) }; } fn f() { v!(); }",
            0,
        },
        .{
            "macro_rules! s { ($crate::$x:ident) => { 1 }; ($($t:tt)*) => { nope }; } macro_rules! v { () => { s!($crate::A) }; } fn f() { v!(); }",
            0,
        },
        .{ "macro_rules! s { ($crate::$x:ident) => { 1 }; ($($t:tt)*) => { nope }; } fn f() { s!(crate::A); }", 1 },
        // A path from a call keeps the caller's names, in its arguments too.
        .{
            "mod p { pub struct P<T, U>(T, U); impl<T, U> P<T, U> { pub fn parse(_: u8) -> u8 { 1 } } pub fn go<F>(_: F, x: u8) -> u8 { x } } macro_rules! T { [,] => { $crate::p::P<u8, u8> } } macro_rules! pm { ($t:ident as $y:ty) => { 1 }; ($t:ident with $q:path) => { match $crate::p::go($q, $t) { x => x } }; } use p::P; struct M; fn f(attr: u8) { let a = pm!(attr with P<M, T![,]>::parse); a; }",
            0,
        },
        .{
            "struct A<T> { x: T } macro_rules! m { ($p:path, $f:ident) => { fn a<T>($p { .. }: A<T>) {} fn b<T>(v: A<T>) { let $p { $f: _, .. } = v; } fn c<T>(v: A<T>) { match v { $p { .. } => {} } } } } m!(A<T>, x);",
            0,
        },
        .{
            "struct P<T>(T); impl<T> P<T> { const N: usize = 1; } macro_rules! n { ($q:path, $r:path) => { [0; $q] == [0; $r] } } fn f() { n!(P<<u8 as I>::T>::N, P<[u8; (1 < 2) as usize]>::N); } trait I { type T; }",
            0,
        },
        .{ "#[macro_use(x)] macro_rules! a { () => {} } a!();", 0 },
        .{ "#[macro_use(x)] mod a {}", 1 },
        .{ "const N: usize = 0" ++ sum ++ " + nope;", 1 },
        // `?` around a name that repeats more than once writes each.
        .{ "macro_rules! q { ($($x:ident)*) => { fn f() { $($x();)? } }; } fn a() {} q!(a a);", 0 },
        // A captured statement needs no `;`, and is no item.
        .{
            "macro_rules! d { ($c:stmt) => { d!($c => 1); }; ($c:stmt => $r:expr) => { $c let _z = $r; }; } fn f(mut x: u8) { d! { x += 1 } }",
            0,
        },
        .{ "macro_rules! two { ($s:stmt, $t:stmt) => { $s; $t } } fn f(v: u8) { two!(let a = v, a + 1); }", 0 },
        .{ "macro_rules! m { ($s:stmt) => { $s } } m!(fn a() {});", 2 },
        // An import does not see itself: its path starts at what the name means without it.
        .{ deep ++ "fn f() { use a::a; a::r(); a::a::q(); }", 0 },
        .{ deep ++ "mod m { pub use super::a::a; pub use a::r; pub fn g() { r() } }", 0 },
        .{ deep ++ "fn f() { use a::a::{a, r}; r(); a::q(); }", 2 },
        .{ deep ++ "fn f() { use a::*; s(); }", 1 },
        .{ "mod a { pub fn a() {} } fn f() { use a::a; a(); }", 0 },
        .{ "mod m { use self::x as x; }", 1 },
        .{ "mod m { pub use nope; }", 1 },
        // A macro that a macro wrote holds names of the outer call and of the outer macro.
        .{
            "macro_rules! mm { ($b:ident) => { macro_rules! wb { () => { b } } } } fn f() { let b = 1; mm!{b} wb!(); }",
            1,
        },
        .{
            "macro_rules! mm { ($b:ident) => { let c = 2; macro_rules! wb { () => { $b + c } } } } fn f() -> i32 { let b = 1; mm!{b} wb!() }",
            0,
        },
        .{
            "macro_rules! mm { ($b:ident) => { macro_rules! wb { () => { $b + c } } } } fn f() -> i32 { let b = 1; let c = 2; mm!{b} wb!() }",
            1,
        },
        .{
            "macro_rules! mm { ($b:ident) => { macro_rules! wb { () => { $b } } } } fn f() -> i32 { mm!{b} let b = 1; wb!() }",
            1,
        },
        .{
            "macro_rules! mm { ($b:ident) => { macro_rules! wb { () => { { let $b = 1; let b = 2; $b } } } } } fn f() -> i32 { mm!{b} wb!() }",
            0,
        },
        .{
            "macro_rules! mm { ($b:ident) => { macro_rules! wb { () => { let $b = 1; } } } } fn f() -> i32 { mm!{b} wb!(); b }",
            1,
        },
        .{
            "macro_rules! step { ($e:expr, $n:ident) => { $e $n += 1; } } fn f() { let mut n = 0; step!({ n = 2; }, n); step!(if true {}, n); step!(match n { _ => {} }, n); }",
            0,
        },
    }) |case| {
        errdefer std.debug.print("{s}\n", .{case[0]});
        var arena = std.heap.ArenaAllocator.init(testing.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        const syms = try a.create(front.Symbols);
        try syms.init(a);
        defer syms.deinit();
        const c = try front.build(a, .{
            .symbols = syms,
            .id = @fromBackingInt(0),
            .name = "sample",
            .file = case[0],
            .read = fixture.read,
            .edition = .rust2021,
        });
        errdefer for (c.faults()) |f| std.debug.print("{t} {s}\n", .{ f.code, f.text });
        try testing.expectEqual(case[1], c.faults().len);
    }
}

test "rust.names 2027 condition bindings, trait modes and result sources" {
    const front = @import("crate.zig");
    const Str = []const u8;
    const fixture = struct {
        fn read(_: A, source: Str) anyerror!Str {
            return source;
        }
    };
    const Case = struct { source: Str, edition: ids.Edition = .blaze2027, fault: ?d.Code = null, missing: ?Str = null };
    const run = "fn run(code test: fn() -> bool) -> bool { test() } ";
    for ([_]Case{
        .{ .source = "fn f(x: usize is 0..64) {}", .fault = .syntax },
        .{ .source = "fn f(x: usize is 0..64) {}", .edition = .blaze },
        .{ .source = "fn f<usize>(x: usize is 0..64) {}" },
        .{ .source = "fn f(x: 0..64) {}" },
        .{ .source = run ++ "fn f() { run(return true); }", .fault = .syntax },
        .{ .source = run ++ "fn f() { loop { run(break); } }", .fault = .syntax },
        .{ .source = run ++ "fn f(v: bool) { run(v?); }", .fault = .syntax },
        .{ .source = run ++ "fn f() { run((|| return true)()); }" },
        .{
            .source = "type S(u8) fn f(x: S) { if x is S(n) && n > 0 && n < 9 { n; } while x is S(m) && m > 0 { m; } match x { _ if x is S(k) && k > 0 => k, _ => 0 }; }",
        },
        .{ .source = "fn f(x: u8) { let b = x is n; n; }", .fault = .unresolved_path, .missing = "n" },
        .{ .source = "fn f(x: u8) { if x is n {} else { n; } }", .fault = .unresolved_path, .missing = "n" },
        .{ .source = "fn f(x: u8) { if x is n || true { n; } }", .fault = .unresolved_path, .missing = "n" },
        .{ .source = "fn f(x: u8) { while x is n {} n; }", .fault = .unresolved_path, .missing = "n" },
        .{
            .source = "fn f(x: u8) { match x { _ if x is n => n, _ => n }; }",
            .fault = .unresolved_path,
            .missing = "n",
        },
        .{
            .source = "trait T { fn f(mut self, mut x: u8, move y: u8); fn g(a: str) -> &str from a; fn h(self) -> &str from self.text; }",
        },
        .{ .source = "trait T { fn f(move mut x: u8); }", .fault = .parameter_pattern },
        .{
            .source = "static BAD: u8 = 0; fn f(a: str) -> &str from BAD.field { &a }",
            .fault = .unresolved_path,
            .missing = "BAD",
        },
        .{ .source = "trait T { fn f(mut x: u8); }", .edition = .rust2024, .fault = .parameter_pattern },
        .{ .source = "trait T { fn f(mut x: u8); }", .edition = .blaze, .fault = .parameter_pattern },
        .{ .source = "fn f(is: u8, from: u8) { if let n = is { n + from; } }", .edition = .rust2024 },
        .{ .source = "fn f(is: u8, from: u8) { if let n = is { n + from; } }", .edition = .blaze },
    }) |case| {
        var arena = std.heap.ArenaAllocator.init(testing.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        const syms = try a.create(front.Symbols);
        try syms.init(a);
        defer syms.deinit();
        const c = try front.build(a, .{
            .symbols = syms,
            .id = @fromBackingInt(0),
            .name = "sample",
            .file = case.source,
            .read = fixture.read,
            .edition = case.edition,
        });
        try testing.expectEqual(@as(usize, @intFromBool(case.fault != null)), c.faults().len);
        if (case.fault) |code| try testing.expectEqual(code, c.faults()[0].code);
        if (case.missing) |name| {
            const fault = c.faults()[0];
            try testing.expectEqualStrings(name, c.text(c.symbol(fault.place, fault.token)));
        }
    }
}
